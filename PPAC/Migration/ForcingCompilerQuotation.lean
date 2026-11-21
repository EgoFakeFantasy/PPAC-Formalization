import PPAC.Migration.ForcingAtomicCode
import PPAC.Migration.ForcingAtomicDenseTemplate
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingCodeTotal
import PPAC.Migration.ForcingExistChildTerms
import PPAC.Migration.NativeProofQuotation
import PPAC.Migration.ProjectCompilerQuotation
import PPAC.Migration.Internal.IndexImageQuotation

namespace PPAC.Migration.ForcingCompilerQuotation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)
open Source SourceAlgebra SourceLogic OmegaSyntax
open PPAC.Migration.Internal
open HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local implicit_reducible] SetTheory.signature
set_option autoImplicit false

private theorem identity_index {m n : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w a r : Fin m) (j : Fin n) (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral n a))
    (hm : Source.Derives Γ (SyntaxIndexMapSyntax.indexMap w r a a))
    (hd : Source.Derives Γ (SyntaxRenameTermIdentity.diagonal r)) :
    Source.Derives Γ (SchemaIndexQuotation.value j.val j.val r) := by
  apply Source.Derives.allI
  apply Source.Derives.allI
  apply Source.Derives.impI
  let i := (Fin.last m).castSucc
  let k := Fin.last (m+1)
  let B := (SyntaxNumeralSyntax.numeral j.val i).conj (SyntaxNumeralSyntax.numeral j.val k)
  let Δ := Context.add B (raisedContext 2 Γ)
  have facts : Source.Derives Δ B := .hyp (Or.inl rfl)
  have hZ' := HornBinderRules.zf_body 2 hZ B
  have scope := of_eq (SyntaxNumeralSyntax.numeral_rename n a (old 2))
    (HornBinderRules.under_body 2 ha B)
  have mem := SyntaxNumeralMembers.index_member hZ' n j (old 2 a) i scope (.conjL facts)
  have map := of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ (old 2))
    (HornBinderRules.under_body 2 hm B)
  have diag := of_eq (SyntaxRenameTermIdentity.diagonal_rename r (old 2))
    (HornBinderRules.under_body 2 hd B)
  have edge := SyntaxIdentityUnique.diagonal_edge (old 2 w) (old 2 a) (old 2 r) i map diag mem
  exact GraphPointwiseSyntax.edge_subst_output _ i i k
    (SyntaxNumerals.unique hZ' j.val i k (.conjL facts) (.conjR facts)) edge

private theorem identity_free_images {n d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w a f S : Fin m) (hw : Source.Derives Γ (omega w))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral n f))
    (ids : Source.Derives Γ (ForcingAtomicCode.identityImages w a f S)) :
    Source.Derives Γ (TermImageQuotationSyntax.images
      (NativeSubstitutionImages.images (fo_bound_context n)
        (@VariableSubstitution.freeId ℒ (fo_bound_context d) (fo_bound_context n))) w S) := by
  let σ := @VariableSubstitution.freeId ℒ (fo_bound_context d) (fo_bound_context n)
  let values := NativeSubstitutionImages.images (fo_bound_context n) σ
  have len : values.length = n := by simp only [values, NativeSubstitutionImages.images_length,
    fo_bound_context, List.length_replicate]
  have shape (j : Fin values.length) : PureSyntaxQuotation.termTree (values.get j) =
      .node (SyntaxVariableSyntax.tag false)
        [YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.leaf j.val] := by
    let i : Fin n := j.cast len
    let v := fo_bound_variable i
    have index : v.index = j.val :=
      ProjectNativeRenaming.variable_index (fun _ : Fin 1 => i) (fo_bound_variable (0 : Fin 1))
    have key : NativeSubstitutionImages.entryIndex σ v = j := Fin.ext index
    have entry := NativeSubstitutionImages.get_image σ v
    rw [key] at entry
    rw [entry]
    simp only [σ, VariableSubstitution.freeId, PureSyntaxQuotation.termTree, SyntaxVariableSyntax.tag, index]
    rfl
  let out := TermImageQuotationSyntax.images values w S
  refine NativeProofQuotation.eliminate_objects hZ 1 (fun r v =>
    (SyntaxIdentityMapSyntax.identityCode (r w) (r f) (v 0)).conj
      (IndexTermImageCodeSyntax.converted false (r w) (v 0) (r S) (r f) (r a) (r f))) ids out ?_
  intro l Δ r code hZ₁ carry data
  have hw₁ := of_eq (omega_rename _ r) (carry hw)
  apply of_eq (TermImageQuotationSyntax.images_rename values w S r).symm
  refine NativeProofQuotation.eliminate_objects hZ₁ 1 (fun s v =>
    (SyntaxMapCodeSyntax.encoded (s (r w)) (v 0) (s (r f)) (s (r f)) (s (code 0))).conj
      (SyntaxRenameTermIdentity.diagonal (v 0))) (.conjL data)
    (TermImageQuotationSyntax.images values (r w) (r S)) ?_
  intro l₁ Δ₁ s graph hZ₂ move graphData
  apply of_eq (TermImageQuotationSyntax.images_rename values (r w) (r S) s).symm
  have hf₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s)
    (move (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf)))
  have converted := of_eq (IndexTermImageCodeSyntax.converted_rename false _ _ _ _ _ _ s) (move (.conjR data))
  exact IndexImageQuotation.converted_images hZ₂ values false Fin.val shape (s (r w)) (s (code 0))
    (s (r S)) (s (r f)) (s (r a)) (s (r f)) (graph 0)
    (of_eq (omega_rename _ s) (move hw₁)) (of_eq (congrArg (fun k => SyntaxNumeralSyntax.numeral k (s (r f))) len.symm) hf₂)
    converted (.conjL graphData) (fun j =>
      identity_index hZ₂ (s (r w)) (s (r f)) (graph 0) (j.cast len) hf₂
        (.conjR (.conjL graphData)) (.conjR graphData))

private def boundPair {d f : Nat} (x y : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context f) SetSort.set) :
    NativeSubstitutionSyntax.Mapping (fo_bound_context 2) (fo_bound_context d) (fo_bound_context f) :=
  fun {sort} i => match sort, i with
  | .set, .here => y
  | .set, .there .here => x
  | .set, .there (.there i) => nomatch i

def atom {k d : Nat} (equality : Bool) (R : Source.Formula (k+2))
    (x y : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) SetSort.set) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  (ForcingAtomicCode.template equality R).substituteMapped (boundPair x y) VariableSubstitution.freeId

theorem atom_as_source {k d : Nat} (equality : Bool) (R : Source.Formula (k+2))
    (x y : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) SetSort.set) :
    atom equality R x y = Syntax.formula
      (Fin.lastCases y (Fin.lastCases x (fun i : Fin (k+2) => .fvar (fo_bound_variable i))))
      (ForcingAtomicCode.sourceTemplate equality R) := by
  rw [atom, ForcingAtomicCode.template_as_source, Syntax.substitute]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [ForcingAtomicCode.sourceRoles, Fin.lastCases_last, Term.substituteMapped, boundPair]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [ForcingAtomicCode.sourceRoles, Fin.lastCases_last, Fin.lastCases_castSucc,
        Term.substituteMapped, boundPair]
    · simp only [ForcingAtomicCode.sourceRoles, Fin.lastCases_castSucc, Term.substituteMapped,
        VariableSubstitution.freeId]

/-- Read the quoted atomic formula from the original compiler output. Both
term codes and the output remain the actual object witnesses. -/
theorem atom_of_compiled {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Source.Formula (k+2))
    (x y : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) SetSort.set)
    (w a X Y Q : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hx : Source.Derives Γ (PureQuotationSyntax.term x w X))
    (hy : Source.Derives Γ (PureQuotationSyntax.term y w Y))
    (run : Source.Derives Γ (ForcingAtomicCode.compiled equality R w a X Y Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (atom equality R x y) w Q) := by
  refine ForcingAtomicCode.eliminate_compiled hZ equality R w a X Y Q run _ ?_
  intro l Δ r v hZ' carry hTwo hf template forest ids result
  let σ : NativeSubstitutionSyntax.Mapping (fo_bound_context 2) (fo_bound_context d) (fo_bound_context (k+2)) := boundPair x y
  let τ := @VariableSubstitution.freeId ℒ (fo_bound_context d) (fo_bound_context (k+2))
  let bs := NativeSubstitutionImages.images (fo_bound_context 2) σ
  let fs := NativeSubstitutionImages.images (fo_bound_context (k+2)) τ
  have hω := of_eq (omega_rename _ r) (carry hw)
  have hx' := of_eq (PureQuotationSyntax.term_rename x w X r) (carry hx)
  have hy' := of_eq (PureQuotationSyntax.term_rename y w Y r) (carry hy)
  have bound : Source.Derives Δ (TermImageQuotationSyntax.images bs (r w) (v 3)) :=
    OriginalQuotationForestFields.forest_of_fields [PureSyntaxQuotation.termTree y, PureSyntaxQuotation.termTree x]
      (r w) (v 3) (Source.SetLanguage.args2 (r Y) (r X)) (.conjI hy' (.conjI hx' (.eqRefl (r w)))) forest
  have free : Source.Derives Δ (TermImageQuotationSyntax.images fs (r w) (v 4)) :=
    identity_free_images hZ' (r w) (r a) (v 1) (v 4) hω hf ids
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename _ a r) (carry ha)
  have termList := TermImageQuotationTyping.term_list hZ' bs (r w) (v 0) (r a) (v 1) (v 3) hω
    (by simpa [bs, NativeSubstitutionImages.images_length, fo_bound_context] using hTwo)
    (by simpa [fo_bound_context] using ha') (by simpa [fo_bound_context] using hf) bound
  have env : Source.Derives Δ (NativeSubstitutionSyntax.environment σ τ (r w) (v 0) (v 1) (r a) (v 1) (v 3) (v 4)) :=
    .conjI (.conjI bound free) (.conjI termList (ForcingAtomicCode.identityImages_typed _ _ _ _ ids))
  have iff := NativeFormulaQuotationCorrespondence.formula_iff hZ' (ForcingAtomicCode.template equality R) σ τ
    (r w) (v 3) (v 4) (v 0) (v 1) (r a) (v 1) (v 2) (r Q) hω
    (by simpa [fo_bound_context] using hTwo) (by simpa [fo_bound_context] using hf)
    (by simpa [fo_bound_context] using ha') (by simpa [fo_bound_context] using hf) env (.conjL template)
  exact of_eq (PureQuotationSyntax.formula_rename (atom equality R x y) w Q r).symm (.impE (.conjL iff) result)

/-- Read membership or equality from a run of the recursive forcing compiler. -/
theorem atom_of_recursion {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (x y : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) SetSort.set)
    (w z f j a A B C input symbol X Y Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hn : Source.Derives Γ (.mem input w))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (hx : Source.Derives Γ (PureQuotationSyntax.term x w X))
    (hy : Source.Derives Γ (PureQuotationSyntax.term y w Y))
    (fields : Source.Derives Γ (if equality then SyntaxAtomSyntax.equalAt w a z X Y input
      else SyntaxAtomSyntax.memberAt w a z symbol X Y input))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a input Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (atom equality R x y) w Q) := by
  apply atom_of_compiled hZ equality R x y w a X Y Q hw ha hx hy
  have shape : Source.Derives Γ (SyntaxAtomSyntax.atomic w a z input) := by
    cases equality
    · exact .disjR (.disjL (SyntaxAtomLogic.intro_member w a z symbol X Y input fields))
    · exact .disjR (.disjR (SyntaxAtomLogic.intro_equality w a z X Y input fields))
  have compiled := ForcingCodeUnary.atomic hZ R H w z f j a A B C input Q hw hn hA hB hC shape run
  cases equality
  · exact ForcingAtomCode.member_output hZ R w a z input symbol X Y Q hw fields compiled
  · exact ForcingAtomCode.equal_output hZ R w a z input X Y Q hw fields compiled

/-- Read the conjunction of the quotations of the two actual branch outputs. -/
theorem conjunction_of_recursion {k m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    {bound free : PureSyntaxQuotation.Ctx} (left right : PureSyntaxQuotation.Fm bound free)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a A B C input x y X Y Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (hn : Source.Derives Γ (.mem input w))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (fields : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 0 w x y input))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a input Q))
    (runLeft : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a x X))
    (runRight : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a y Y))
    (hx : Source.Derives Γ (PureQuotationSyntax.formula left w X))
    (hy : Source.Derives Γ (PureQuotationSyntax.formula right w Y)) :
    Source.Derives Γ (PureQuotationSyntax.formula (.conj left right) w Q) := by
  have row := ForcingCodeBinary.binary hZ 0 R H w z f j a A B C input Q x y X Y hw hn hA hB hC
    fields run runLeft runRight
  have head : Source.Derives Γ (SyntaxNodeSyntax.constructor 2 5 w (SyntaxAtomSyntax.two X Y) Q) := .conjL row
  exact OriginalQuotationNodeFields.tree_of_constructor 5
    [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right] w Q (SyntaxAtomSyntax.two X Y)
    (.conjI hx (.conjI hy (.eqRefl w))) head

private def boundOne {d f : Nat}
    (x : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context f) SetSort.set) :
    NativeSubstitutionSyntax.Mapping (fo_bound_context 1) (fo_bound_context d) (fo_bound_context f) :=
  fun {sort} i => match sort, i with
  | .set, .here => x
  | .set, .there i => nomatch i

def guard {k d : Nat} (order : Bool) (R : Source.Formula (k+2))
    (x : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) SetSort.set) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  (ForcingGuardCode.template order R).substituteMapped (boundOne x) VariableSubstitution.freeId

theorem guard_as_source {k d : Nat} (order : Bool) (R : Source.Formula (k+2))
    (x : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) SetSort.set) :
    guard order R x = Syntax.formula
      (Fin.lastCases x (fun i : Fin (k+2) => .fvar (fo_bound_variable i)))
      (ForcingGuardCode.sourceTemplate order R) := by
  rw [guard, ForcingGuardCode.template_source, Syntax.substitute]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, Term.substituteMapped, boundOne]
  · simp only [Fin.lastCases_castSucc, Term.substituteMapped, VariableSubstitution.freeId]

theorem guard_of_compiled {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (order : Bool) (R : Source.Formula (k+2))
    (x : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) SetSort.set)
    (w A f X Q : Fin m) (hw : Source.Derives Γ (omega w))
    (hA : Source.Derives Γ (SyntaxNumeralSyntax.numeral d A))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hx : Source.Derives Γ (PureQuotationSyntax.term x w X))
    (run : Source.Derives Γ (ForcingGuardCode.compiled order R w A f X Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (guard order R x) w Q) := by
  let out := PureQuotationSyntax.formula (guard order R x) w Q
  refine NativeProofQuotation.eliminate_objects hZ 4
    (fun r v => ForcingGuardCode.matrix order R (r w) (r A) (r f) (r X) (r Q) v) run out ?_
  intro l Δ r v hZ' carry fields
  let σ : NativeSubstitutionSyntax.Mapping (fo_bound_context 1) (fo_bound_context d) (fo_bound_context (k+2)) := boundOne x
  let τ := @VariableSubstitution.freeId ℒ (fo_bound_context d) (fo_bound_context (k+2))
  let bs := NativeSubstitutionImages.images (fo_bound_context 1) σ
  let fs := NativeSubstitutionImages.images (fo_bound_context (k+2)) τ
  have hω := of_eq (omega_rename _ r) (carry hw)
  have hA' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hA)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry hf)
  have hx' := of_eq (PureQuotationSyntax.term_rename x w X r) (carry hx)
  have tail := Derives.conjR (.conjR (.conjR fields))
  have bound : Source.Derives Δ (TermImageQuotationSyntax.images bs (r w) (v 2)) :=
    OriginalQuotationForestFields.forest_of_fields [PureSyntaxQuotation.termTree x] (r w) (v 2)
      (fun _ => r X) (.conjI hx' (.eqRefl (r w))) (.conjL (.conjR (.conjR fields)))
  have free : Source.Derives Δ (TermImageQuotationSyntax.images fs (r w) (v 3)) :=
    identity_free_images hZ' (r w) (r A) (r f) (v 3) hω hf' (.conjL (.conjR tail))
  have env : Source.Derives Δ (NativeSubstitutionSyntax.environment σ τ (r w) (v 0) (r f) (r A) (r f) (v 2) (v 3)) :=
    .conjI (.conjI bound free) (.conjI (.conjL tail)
      (ForcingAtomicCode.identityImages_typed _ _ _ _ (.conjL (.conjR tail))))
  have iff := NativeFormulaQuotationCorrespondence.formula_iff hZ' (ForcingGuardCode.template order R) σ τ
    (r w) (v 2) (v 3) (v 0) (r f) (r A) (r f) (v 1) (r Q) hω
    (by simpa [fo_bound_context] using Derives.conjL fields) (by simpa [fo_bound_context] using hf')
    (by simpa [fo_bound_context] using hA') (by simpa [fo_bound_context] using hf') env
    (.conjL (.conjL (.conjR fields)))
  exact of_eq (PureQuotationSyntax.formula_rename (guard order R x) w Q r).symm
    (.impE (.conjL iff) (.conjR (.conjR tail)))

private theorem imp_quote {m : Nat} {Γ : Source.Context m} {b f : PureSyntaxQuotation.Ctx}
    {left right : PureSyntaxQuotation.Fm b f} {w L R Q : Fin m}
    (atLeft : Source.Derives Γ (PureQuotationSyntax.formula left w L))
    (atRight : Source.Derives Γ (PureQuotationSyntax.formula right w R))
    (row : Source.Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two L R) Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (.imp left right) w Q) :=
  OriginalQuotationNodeFields.tree_of_constructor 7
    [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right] w Q (SyntaxAtomSyntax.two L R)
    (.conjI atLeft (.conjI atRight (.eqRefl w))) row

def negative {b f : PureSyntaxQuotation.Ctx}
    (member order child : PureSyntaxQuotation.Fm (SetSort.set :: b) f) : PureSyntaxQuotation.Fm b f :=
  .forallE SetSort.set (.imp member (.imp order (.imp child .falsum)))

private theorem negative_shell_quote {m : Nat} {Γ : Source.Context m} {b free : PureSyntaxQuotation.Ctx}
    (member order child : PureSyntaxQuotation.Fm (SetSort.set :: b) free)
    (w a A f M O C Q : Fin m) (v : Fin 4 → Fin m)
    (hM : Source.Derives Γ (PureQuotationSyntax.formula member w M))
    (hO : Source.Derives Γ (PureQuotationSyntax.formula order w O))
    (hC : Source.Derives Γ (PureQuotationSyntax.formula child w C))
    (row : Source.Derives Γ (ForcingNegCode.shellData w a A f M O C Q v)) :
    Source.Derives Γ (PureQuotationSyntax.formula (negative member order child) w Q) := by
  have bottom : Source.Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm (SetSort.set :: b) free) w (v 0)) :=
    OriginalQuotationNodeFields.tree_of_constructor 0 [] w (v 0) Fin.elim0 (.eqRefl w) (.conjL (.conjL row))
  have tail := imp_quote hC bottom (.conjL (.conjL (.conjR row)))
  have withOrder := imp_quote hO tail (.conjL (.conjL (.conjR (.conjR row))))
  have withMember := imp_quote hM withOrder (.conjL (.conjL (.conjR (.conjR (.conjR row)))))
  exact OriginalQuotationNodeFields.tree_of_constructor 9
    [PureSyntaxQuotation.formulaTree (.imp member (.imp order (.imp child .falsum)))] w Q (fun _ => v 3)
    (.conjI withMember (.eqRefl w)) (.conjL (.conjR (.conjR (.conjR (.conjR row)))))

private theorem quote_image_list {m : Nat} {Γ : Source.Context m} {bound free : PureSyntaxQuotation.Ctx}
    (hZ : ZFContext.Evidence Γ) (terms : List (PureSyntaxQuotation.Tm bound free))
    (w g a A f L : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral terms.length a))
    (encoded : Source.Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a A f L))
    (read : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ (j : Fin terms.length) (i q : Fin l), Source.Derives Δ (SyntaxNumeralSyntax.numeral j.val i) →
      Source.Derives Δ ((GraphSyntax.edge (r g) i q).iff (PureQuotationSyntax.term (terms.get j) (r w) q))) :
    Source.Derives Γ (TermImageQuotationSyntax.images terms w L) := by
  have typed := SyntaxMixedImageCodeFields.term_list w g a A f L encoded
  refine TermImageReading.images_of_readings hZ terms w a L hw ha (.conjR (.conjL (.conjR (.conjR typed)))) ?_
  apply TermImageReadingSyntax.intro_rows
  intro j
  apply Source.Derives.allI
  apply Source.Derives.allI
  apply Source.Derives.impI
  let i := (Fin.last m).castSucc
  let q := Fin.last (m+1)
  let P := SyntaxNumeralSyntax.numeral j.val i
  let Δ := Source.Context.add P (raisedContext 2 Γ)
  let r := old (m := m) 2
  have carry {F : Source.Formula m} (hF : Source.Derives Γ F) : Source.Derives Δ (F.rename r) :=
    HornBinderRules.under_body 2 hF P
  have hZ' := HornBinderRules.zf_body 2 hZ P
  have index : Source.Derives Δ P := .hyp (Or.inl rfl)
  have he := of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a A f L r) (carry encoded)
  have member := SyntaxNumeralMembers.index_member hZ' terms.length j (r a) i
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ a r) (carry ha)) index
  have field := SyntaxMixedImageCodeFields.edges (r w) (r g) (r a) (r A) (r f) (r L) i q he
  have quote := read r hZ' (fun hF => carry hF) j i q index
  apply Source.Derives.conjI
  · apply Source.Derives.impI
    exact .impE (add (.conjL quote) _)
      (.impE (add (.conjR field) _) (.conjI (add member _) (.hyp (Or.inl rfl))))
  · apply Source.Derives.impI
    exact .conjR (.impE (add (.conjL field) _) (.impE (add (.conjR quote) _) (.hyp (Or.inl rfl))))

private theorem native_index {n : Nat} (i : Fin n) : (fo_bound_variable i).index = i.val :=
  ProjectNativeRenaming.variable_index (fun _ : Fin 1 => i) (fo_bound_variable (0 : Fin 1))

private theorem image_at {n : Nat} {b f : PureSyntaxQuotation.Ctx}
    (σ : NativeSubstitutionSyntax.Mapping (fo_bound_context n) b f)
    (j : Fin (NativeSubstitutionImages.images (fo_bound_context n) σ).length) :
    (NativeSubstitutionImages.images (fo_bound_context n) σ).get j =
      σ (fo_bound_variable (j.cast (by simp only [NativeSubstitutionImages.images_length,
        fo_bound_context, List.length_replicate]))) := by
  let i : Fin n := j.cast (by simp only [NativeSubstitutionImages.images_length,
    fo_bound_context, List.length_replicate])
  have key : NativeSubstitutionImages.entryIndex σ (fo_bound_variable i) = j := Fin.ext (native_index i)
  have read := NativeSubstitutionImages.get_image σ (fo_bound_variable i)
  rw [key] at read
  exact read

theorem numeral_successor {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (k : Nat) (i q : Fin m) (hi : Source.Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hq : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) q)) : Source.Derives Γ (successor q i) := by
  let P := (SyntaxNumeralSyntax.numeral k (Fin.last m)).conj (successor q.castSucc (Fin.last m))
  let Δ := Source.Context.add P (Source.Context.image Source.Formula.raise Γ)
  apply SyntaxNumeralSyntax.eliminate_succ k q _ hq
  have hP : Source.Derives Δ P := .hyp (Or.inl rfl)
  have old := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ Fin.castSucc) (under hi P)
  have eq := SyntaxNumerals.unique (ZFContext.under hZ P) k (Fin.last m) i.castSucc (.conjL hP) old
  exact of_eq (successor_rename q i Fin.castSucc).symm
    (GodelUnpairArithmetic.successor_base_subst _ _ _ eq (.conjR hP))

private def liftBounds (d f : Nat) :
    NativeSubstitutionSyntax.Mapping (fo_bound_context d) (fo_bound_context (d+1)) (fo_bound_context f) :=
  fun {_} i => .bvar (.there i)

private def selectCondition (d k : Nat) :
    NativeSubstitutionSyntax.Mapping (fo_bound_context (k+2)) (fo_bound_context (d+1)) (fo_bound_context (k+2)) :=
  fun {sort} i => match sort with
  | .set => if i.index = k+1 then .bvar .here else .fvar i

def rebind {k d : Nat} (input : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2)) :=
  input.substituteMapped (liftBounds d (k+2)) (selectCondition d k)

private theorem quote_shifted_images {m d f : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w a A F b L : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (shifted : Source.Derives Γ (SyntaxVariableTableSyntax.shifted true w a A b F))
    (encoding : Source.Derives Γ (SyntaxMixedImageCodeSyntax.encoded w F a A b L)) :
    Source.Derives Γ (TermImageQuotationSyntax.images
      (NativeSubstitutionImages.images (fo_bound_context d) (liftBounds d f)) w L) := by
  let terms := NativeSubstitutionImages.images (fo_bound_context d) (liftBounds d f)
  have len : terms.length = d := by simp only [terms, NativeSubstitutionImages.images_length,
    fo_bound_context, List.length_replicate]
  refine quote_image_list hZ terms w F a A b L hw
    (of_eq (congrArg (fun k => SyntaxNumeralSyntax.numeral k a) len.symm) ha) encoding ?_
  intro l Δ r hZ' carry j i q hi
  let want := (GraphSyntax.edge (r F) i q).iff (PureQuotationSyntax.term (terms.get j) (r w) q)
  have hw' := of_eq (omega_rename _ r) (carry hw)
  refine NativeProofQuotation.eliminate_objects hZ' 1
    (fun s u => (Source.Formula.mem (u 0) (s (r w))).conj (SyntaxNumeralSyntax.numeral (j.val+1) (u 0)))
    (SyntaxNumerals.exists_numeral hZ' (j.val+1) (r w) hw') want ?_
  intro l' Δ' s u hZ'' move next
  have hw'' := of_eq (omega_rename _ s) (move hw')
  have hi' := of_eq (SyntaxNumeralSyntax.numeral_rename _ i s) (move hi)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ (s ∘ r))
    (of_eq (rename_comp _ r s) (move (carry ha)))
  have sh := of_eq (SyntaxVariableTableSyntax.shifted_rename true w a A b F (s ∘ r))
    (of_eq (rename_comp _ r s) (move (carry shifted)))
  have mem := SyntaxNumeralMembers.index_member hZ'' d (j.cast len) (s (r a)) (s i) ha' hi'
  have succ := numeral_successor hZ'' j.val (s i) (u 0) hi' (.conjR next)
  have edge := SyntaxVariableTableFields.shifted_at hZ'' true (s (r w)) (s (r a)) (s (r A)) (s (r b))
    (s (r F)) (s i) (u 0) (s q) sh mem succ
  have quote := OriginalQuotationVariableFields.variable_iff hZ'' true (j.val+1)
    (s (r w)) (u 0) (s q) hw'' (.conjR next)
  have shape : PureSyntaxQuotation.termTree (terms.get j) =
      .node (SyntaxVariableSyntax.tag true) [YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.leaf (j.val+1)] := by
    rw [show terms.get j = _ from image_at (liftBounds d f) j]
    simp only [liftBounds, PureSyntaxQuotation.termTree, Variable.index, native_index, SyntaxVariableSyntax.tag]
    rfl
  have quoted : Source.Derives Δ' ((PureQuotationSyntax.term (terms.get j) (s (r w)) (s q)).iff
      (SyntaxVariableSyntax.code true (s (r w)) (u 0) (s q))) := by
    simpa only [PureQuotationSyntax.term, shape] using quote
  have out := SyntaxTypeLocalTransfer.iff_trans edge (.conjI (.conjR quoted) (.conjL quoted))
  exact of_eq (by simp only [want, Source.Formula.iff, Source.Formula.rename, GraphSyntax.edge_rename,
    PureQuotationSyntax.term_rename]) out

private theorem term_eq_iff {m : Nat} {Γ : Source.Context m} {bound free : PureSyntaxQuotation.Ctx}
    (hZ : ZFContext.Evidence Γ) (t : PureSyntaxQuotation.Tm bound free SetSort.set) (w p q : Fin m)
    (hw : Source.Derives Γ (omega w)) (hp : Source.Derives Γ (PureQuotationSyntax.term t w p)) :
    Source.Derives Γ ((Source.Formula.equal q p).iff (PureQuotationSyntax.term t w q)) := by
  apply Source.Derives.conjI
  · apply Source.Derives.impI
    exact OriginalQuotationValue.tree_output_subst (PureSyntaxQuotation.termTree t) w p q
      (eq_symm (.hyp (Or.inl rfl))) (add hp _)
  · apply Source.Derives.impI
    exact PureQuotationSyntax.term_unique (ZFContext.add hZ _) t w q p (add hw _) (.hyp (Or.inl rfl)) (add hp _)

private theorem quote_selected_images {m d k : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (w j t f A g L : Fin m)
    (hw : Source.Derives Γ (omega w)) (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (head : Source.Derives Γ (PureQuotationSyntax.term (.bvar .here :
      PureSyntaxQuotation.Tm (fo_bound_context (d+1)) (fo_bound_context (k+2)) SetSort.set) w t))
    (map : Source.Derives Γ (ForcingConditionRebind.mapped w j t f A g))
    (encoding : Source.Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g f A f L)) :
    Source.Derives Γ (TermImageQuotationSyntax.images
      (NativeSubstitutionImages.images (fo_bound_context (k+2)) (selectCondition d k)) w L) := by
  let ts := NativeSubstitutionImages.images (fo_bound_context (k+2)) (selectCondition d k)
  have len : ts.length = k+2 := by simp only [ts, NativeSubstitutionImages.images_length,
    fo_bound_context, List.length_replicate]
  refine quote_image_list hZ ts w g f A f L hw
    (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n f) len.symm) hf) encoding ?_
  intro l Δ r hZ' carry index i q hi
  have hw' := of_eq (omega_rename _ r) (carry hw)
  have hj' := of_eq (SyntaxNumeralSyntax.numeral_rename _ j r) (carry hj)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename _ f r) (carry hf)
  have map' := of_eq (ForcingConditionRebind.mapped_rename w j t f A g r) (carry map)
  have law : Source.Derives Δ ((GraphSyntax.edge (r g) i q).iff
      ((Source.Formula.mem i (r f)).conj (ForcingConditionRebind.value (r w) (r j) (r t) i q))) := by
    simpa only [ForcingConditionRebind.law, Source.Formula.instantiate, Source.Formula.rename,
      Source.Formula.iff, GraphSyntax.edge_rename, ForcingConditionRebind.value_rename,
      Source.Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using
      Source.Derives.allE q (Source.Derives.allE i (.conjR map'))
  have mem := SyntaxNumeralMembers.index_member hZ' (k+2) (index.cast len) (r f) i hf' hi
  have out : Source.Derives Δ ((ForcingConditionRebind.value (r w) (r j) (r t) i q).iff
      (PureQuotationSyntax.term (ts.get index) (r w) q)) := by
    rw [show ts.get index = _ from image_at (selectCondition d k) index]
    by_cases same : index.val = k+1
    · simp only [selectCondition, native_index, Fin.val_cast, same, ↓reduceIte]
      have hi' := of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n i) same) hi
      have eq := SyntaxNumerals.unique hZ' (k+1) i (r j) hi' hj'
      have hHead := of_eq (PureQuotationSyntax.term_rename _ w t r) (carry head)
      have hTerm := term_eq_iff hZ' _ (r w) (r t) q hw' hHead
      apply Source.Derives.conjI
      · apply Source.Derives.impI
        apply Source.Derives.disjE (.hyp (Or.inl rfl))
        · exact .impE (add (add (.conjL hTerm) _) _) (.conjR (.hyp (Or.inl rfl)))
        · exact .botE (.impE (.conjL (.hyp (Or.inl rfl))) (add (add eq _) _))
      · apply Source.Derives.impI
        exact .disjL (.conjI (add eq _) (.impE (add (.conjR hTerm) _) (.hyp (Or.inl rfl))))
    · simp only [selectCondition, native_index, Fin.val_cast, same, ↓reduceIte]
      have diff := SyntaxNumerals.different hZ' index.val (k+1) same i (r j) hi hj'
      have v := OriginalQuotationVariableFields.variable_iff hZ' false index.val (r w) i q hw' hi
      have qTerm : Source.Derives Δ ((PureQuotationSyntax.term (bound := fo_bound_context (d+1))
          (.fvar (fo_bound_variable (index.cast len))) (r w) q).iff (SyntaxVariableSyntax.code false (r w) i q)) :=
        of_eq (by simp only [PureQuotationSyntax.term, PureSyntaxQuotation.termTree, native_index,
          Fin.val_cast, SyntaxVariableSyntax.tag]; rfl) v
      apply Source.Derives.conjI
      · apply Source.Derives.impI
        apply Source.Derives.disjE (.hyp (Or.inl rfl))
        · exact .botE (.impE (add (add diff _) _) (.conjL (.hyp (Or.inl rfl))))
        · exact .impE (add (add (.conjR qTerm) _) _) (.conjR (.hyp (Or.inl rfl)))
      · apply Source.Derives.impI
        exact .disjR (.conjI (add diff _) (.impE (add (.conjL qTerm) _) (.hyp (Or.inl rfl))))
  apply Source.Derives.conjI
  · apply Source.Derives.impI
    exact .impE (add (.conjL out) _) (.conjR (.impE (add (.conjL law) _) (.hyp (Or.inl rfl))))
  · apply Source.Derives.impI
    exact .impE (add (.conjR law) _)
      (.conjI (add mem _) (.impE (add (.conjR out) _) (.hyp (Or.inl rfl))))

private def headTerm {b f : PureSyntaxQuotation.Ctx} : PureSyntaxQuotation.Tm (SetSort.set :: b) f SetSort.set :=
  .bvar .here

private theorem head_quote {m : Nat} {Γ : Source.Context m} {b free : PureSyntaxQuotation.Ctx}
    (w A f z t : Fin m) (head : Source.Derives Γ (SyntaxMixedImageHead.head w A f z t)) :
    Source.Derives Γ (PureQuotationSyntax.term (headTerm (b := b) (f := free)) w t) :=
  OriginalQuotationVariableFields.tree_of_variable true 0 w z t (.conjL head) (.conjL (.conjR head))

/-- The actual condition rebinding sends the selected free slot to the new
bound condition and shifts each older bound variable exactly once. -/
theorem rebind_of_compiled {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (input : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (w a f A j N Q : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (SyntaxNumeralSyntax.numeral (d+1) A))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hN : Source.Derives Γ (PureQuotationSyntax.formula input w N))
    (run : Source.Derives Γ (ForcingConditionRebind.compiled w a f A j N Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (rebind input) w Q) := by
  let out := PureQuotationSyntax.formula (rebind input) w Q
  refine NativeProofQuotation.eliminate_objects hZ 6
    (fun r v => ForcingConditionRebind.data (r w) (r a) (r f) (r A) (r j) (r N) (r Q) v) run out ?_
  intro l Δ r v hZ' carry fields
  let σ : NativeSubstitutionSyntax.Mapping (fo_bound_context d) (fo_bound_context (d+1)) (fo_bound_context (k+2)) :=
    liftBounds d (k+2)
  let τ : NativeSubstitutionSyntax.Mapping (fo_bound_context (k+2)) (fo_bound_context (d+1)) (fo_bound_context (k+2)) :=
    selectCondition d k
  have hω := of_eq (omega_rename _ r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename _ a r) (carry ha)
  have hA' := of_eq (SyntaxNumeralSyntax.numeral_rename _ A r) (carry hA)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename _ f r) (carry hf)
  have hj' := of_eq (SyntaxNumeralSyntax.numeral_rename _ j r) (carry hj)
  have quoteN := of_eq (PureQuotationSyntax.formula_rename input w N r) (carry hN)
  have bs : Source.Derives Δ (TermImageQuotationSyntax.images (NativeSubstitutionImages.images (fo_bound_context d) σ) (r w) (v 3)) :=
    quote_shifted_images hZ' (r w) (r a) (r A) (v 2) (r f) (v 3) hω ha'
      (.conjL (.conjL (.conjR fields))) (.conjR (.conjL (.conjR fields)))
  have fs : Source.Derives Δ (TermImageQuotationSyntax.images (NativeSubstitutionImages.images (fo_bound_context (k+2)) τ) (r w) (v 5)) :=
    quote_selected_images hZ' (r w) (r j) (v 1) (r f) (r A) (v 4) (v 5) hω hj' hf'
      (head_quote _ _ _ _ _ (.conjL fields)) (.conjL (.conjL (.conjR (.conjR fields))))
      (.conjR (.conjL (.conjR (.conjR fields))))
  have typed := SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _
    (.conjR (.conjR (.conjR fields)))
  have env : Source.Derives Δ (NativeSubstitutionSyntax.environment σ τ (r w) (r a) (r f) (r A) (r f) (v 3) (v 5)) :=
    .conjI (.conjI bs fs) (.conjL typed)
  have iff := NativeFormulaQuotationCorrespondence.formula_iff hZ' input σ τ
    (r w) (v 3) (v 5) (r a) (r f) (r A) (r f) (r N) (r Q) hω
    (by simpa [fo_bound_context] using ha') (by simpa [fo_bound_context] using hf')
    (by simpa [fo_bound_context] using hA') (by simpa [fo_bound_context] using hf') env quoteN
  exact of_eq (PureQuotationSyntax.formula_rename (rebind input) w Q r).symm
    (.impE (.conjL iff) (.conjR (.conjR (.conjR fields))))

def negativeOutput {k d : Nat} (R : Source.Formula (k+2))
    (input : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  negative (guard (d := d+1) false R headTerm) (guard (d := d+1) true R headTerm) (rebind input)

theorem negative_of_compiled {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (input : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (w a A f j N Q : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (successor A a))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hN : Source.Derives Γ (PureQuotationSyntax.formula input w N))
    (run : Source.Derives Γ (ForcingNegCode.compiled R w a A f j N Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (negativeOutput R input) w Q) := by
  let out := PureQuotationSyntax.formula (negativeOutput R input) w Q
  refine NativeProofQuotation.eliminate_objects hZ 5
    (fun r v => ForcingNegCode.data R (r w) (r a) (r A) (r f) (r j) (r N) (r Q) v) (.conjR run) out ?_
  intro l Δ r v hZ' carry data
  let t := v 1
  let M := v 3
  let O := v 4
  let C := v 2
  have hω := of_eq (omega_rename _ r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename _ a r) (carry ha)
  have hA' := SyntaxNumeralSyntax.intro_succ d (r A) (r a) ha'
    (of_eq (successor_rename _ _ r) (carry hA))
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename _ f r) (carry hf)
  have hj' := of_eq (SyntaxNumeralSyntax.numeral_rename _ j r) (carry (.conjL run))
  have head := head_quote (b := fo_bound_context d) (free := fo_bound_context (k+2)) (r w) (r A) (r f) (v 0) t
    (.conjL data)
  have quoteC := rebind_of_compiled hZ' input (r w) (r a) (r f) (r A) (r j) (r N) C
    hω ha' hA' hf' hj' (of_eq (PureQuotationSyntax.formula_rename input w N r) (carry hN))
    (.conjL (.conjR data))
  have quoteM := guard_of_compiled (d := d+1) hZ' false R headTerm (r w) (r A) (r f) t M hω hA' hf' head
    (.conjL (.conjR (.conjR data)))
  have quoteO := guard_of_compiled (d := d+1) hZ' true R headTerm (r w) (r A) (r f) t O hω hA' hf' head
    (.conjL (.conjR (.conjR (.conjR data))))
  apply of_eq (PureQuotationSyntax.formula_rename (negativeOutput R input) w Q r).symm
  refine NativeProofQuotation.eliminate_objects hZ' 4
    (fun s u => ForcingNegCode.shellData (s (r w)) (s (r a)) (s (r A)) (s (r f)) (s M) (s O) (s C) (s (r Q)) u)
    (.conjR (.conjR (.conjR (.conjR data)))) (PureQuotationSyntax.formula (negativeOutput R input) (r w) (r Q)) ?_
  intro l' Δ' s fields _ move shell
  apply of_eq (PureQuotationSyntax.formula_rename (negativeOutput R input) (r w) (r Q) s).symm
  exact negative_shell_quote (guard (d := d+1) false R headTerm) (guard (d := d+1) true R headTerm) (rebind input)
    (s (r w)) (s (r a)) (s (r A)) (s (r f)) (s M) (s O) (s C) (s (r Q)) fields
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move quoteM))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move quoteO))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move quoteC)) shell

/-- Follow the original negation row from the recursive compiler to its
literal guarded universal output. -/
theorem negative_of_recursion {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (child : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (w z f j a A B C n Q x N : Fin m)
    (hw : Source.Derives Γ (omega w)) (hn : Source.Derives Γ (.mem n w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (row : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 4 w x n))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q))
    (childRun : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a x N))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula child w N)) :
    Source.Derives Γ (PureQuotationSyntax.formula (negativeOutput R child) w Q) :=
  negative_of_compiled hZ R child w a A f j N Q hw ha hA hf quote
    (ForcingCodeUnary.unary hZ 0 R H w z f j a A B C n Q x N hw hn hA hB hC row run childRun)


private theorem conj_quote {m : Nat} {Γ : Source.Context m} {b f : PureSyntaxQuotation.Ctx}
    {left right : PureSyntaxQuotation.Fm b f} {w L R Q : Fin m}
    (atLeft : Source.Derives Γ (PureQuotationSyntax.formula left w L))
    (atRight : Source.Derives Γ (PureQuotationSyntax.formula right w R))
    (row : Source.Derives Γ (SyntaxNodeSyntax.constructor 2 5 w (SyntaxAtomSyntax.two L R) Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (.conj left right) w Q) :=
  OriginalQuotationNodeFields.tree_of_constructor 5
    [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right] w Q (SyntaxAtomSyntax.two L R)
    (.conjI atLeft (.conjI atRight (.eqRefl w))) row

def implicationOutput {k d : Nat} (R : Source.Formula (k+2))
    (left right : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  negativeOutput R (.conj left (negativeOutput R right))

def disjunctionOutput {k d : Nat} (R : Source.Formula (k+2))
    (left right : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  negativeOutput R (.conj (negativeOutput R left) (negativeOutput R right))

private theorem implication_of_compiled {k d m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2))
    (left right : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (w a A f j N M Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (successor A a)) (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hx : Source.Derives Γ (PureQuotationSyntax.formula left w N))
    (hy : Source.Derives Γ (PureQuotationSyntax.formula right w M))
    (row : Source.Derives Γ (ForcingLogicalCode.binary 2 R w a A f j N M Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (implicationOutput R left right) w Q) := by
  let out := PureQuotationSyntax.formula (implicationOutput R left right) w Q
  refine NativeProofQuotation.eliminate_objects hZ 2
    (fun r v => (ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) (r M) (v 0)).conj
      ((FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (r N) (v 0)) (v 1) (r a) (r f)).conj
        (ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) (v 1) (r Q)))) row out ?_
  intro l Δ r v hZ' carry step
  have hw' := of_eq (omega_rename _ r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha)
  have hA' := of_eq (successor_rename A a r) (carry hA)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
  have rightNeg := negative_of_compiled hZ' R right (r w) (r a) (r A) (r f) (r j) (r M) (v 0)
    hw' ha' hA' hf' (of_eq (PureQuotationSyntax.formula_rename right w M r) (carry hy)) (.conjL step)
  have both := conj_quote (of_eq (PureQuotationSyntax.formula_rename left w N r) (carry hx))
    rightNeg (.conjL (.conjL (.conjR step)))
  apply of_eq (PureQuotationSyntax.formula_rename (implicationOutput R left right) w Q r).symm
  exact negative_of_compiled hZ' R (.conj left (negativeOutput R right)) (r w) (r a) (r A) (r f) (r j) (v 1) (r Q)
    hw' ha' hA' hf' both (.conjR (.conjR step))

private theorem disjunction_of_compiled {k d m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2))
    (left right : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (w a A f j N M Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (successor A a)) (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hx : Source.Derives Γ (PureQuotationSyntax.formula left w N))
    (hy : Source.Derives Γ (PureQuotationSyntax.formula right w M))
    (row : Source.Derives Γ (ForcingLogicalCode.binary 1 R w a A f j N M Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (disjunctionOutput R left right) w Q) := by
  let out := PureQuotationSyntax.formula (disjunctionOutput R left right) w Q
  refine NativeProofQuotation.eliminate_objects hZ 3
    (fun r v => (ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) (r N) (v 0)).conj
      ((ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) (r M) (v 1)).conj
        ((FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (v 0) (v 1)) (v 2) (r a) (r f)).conj
          (ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) (v 2) (r Q))))) row out ?_
  intro l Δ r v hZ' carry step
  have hw' := of_eq (omega_rename _ r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha)
  have hA' := of_eq (successor_rename A a r) (carry hA)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
  have leftNeg := negative_of_compiled hZ' R left (r w) (r a) (r A) (r f) (r j) (r N) (v 0)
    hw' ha' hA' hf' (of_eq (PureQuotationSyntax.formula_rename left w N r) (carry hx)) (.conjL step)
  have rightNeg := negative_of_compiled hZ' R right (r w) (r a) (r A) (r f) (r j) (r M) (v 1)
    hw' ha' hA' hf' (of_eq (PureQuotationSyntax.formula_rename right w M r) (carry hy)) (.conjL (.conjR step))
  have both := conj_quote leftNeg rightNeg (.conjL (.conjL (.conjR (.conjR step))))
  apply of_eq (PureQuotationSyntax.formula_rename (disjunctionOutput R left right) w Q r).symm
  exact negative_of_compiled hZ' R (.conj (negativeOutput R left) (negativeOutput R right)) (r w) (r a) (r A)
    (r f) (r j) (v 2) (r Q) hw' ha' hA' hf' both (.conjR (.conjR (.conjR step)))

def binaryOutput {k d : Nat} (kind : Fin 4) (R : Source.Formula (k+2))
    (left right : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  Fin.cases (.conj left right)
    (Fin.cases (disjunctionOutput R left right)
      (Fin.cases (implicationOutput R left right)
        (fun _ => .conj (implicationOutput R left right) (implicationOutput R right left)))) kind

private theorem binary_of_compiled {k d m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (R : Source.Formula (k+2))
    (left right : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (w a A f j N M Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (successor A a)) (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hx : Source.Derives Γ (PureQuotationSyntax.formula left w N))
    (hy : Source.Derives Γ (PureQuotationSyntax.formula right w M))
    (row : Source.Derives Γ (ForcingLogicalCode.binary kind R w a A f j N M Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (binaryOutput kind R left right) w Q) := by
  rcases kind with ⟨i, hi⟩
  have alternatives : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl
  · exact conj_quote hx hy (.conjL row)
  · exact disjunction_of_compiled hZ R left right w a A f j N M Q hw ha hA hf hx hy row
  · exact implication_of_compiled hZ R left right w a A f j N M Q hw ha hA hf hx hy row
  · let out := PureQuotationSyntax.formula (.conj (implicationOutput R left right) (implicationOutput R right left)) w Q
    refine NativeProofQuotation.eliminate_objects hZ 2
      (fun r v => (ForcingLogicalCode.binary 2 R (r w) (r a) (r A) (r f) (r j) (r N) (r M) (v 0)).conj
        ((ForcingLogicalCode.binary 2 R (r w) (r a) (r A) (r f) (r j) (r M) (r N) (v 1)).conj
          (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (v 0) (v 1)) (r Q) (r a) (r f)))) row out ?_
    intro l Δ r v hZ' carry step
    have hw' := of_eq (omega_rename _ r) (carry hw)
    have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha)
    have hA' := of_eq (successor_rename A a r) (carry hA)
    have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
    have hx' := of_eq (PureQuotationSyntax.formula_rename left w N r) (carry hx)
    have hy' := of_eq (PureQuotationSyntax.formula_rename right w M r) (carry hy)
    have forward := implication_of_compiled hZ' R left right (r w) (r a) (r A) (r f) (r j) (r N) (r M)
      (v 0) hw' ha' hA' hf' hx' hy' (.conjL step)
    have backward := implication_of_compiled hZ' R right left (r w) (r a) (r A) (r f) (r j) (r M) (r N)
      (v 1) hw' ha' hA' hf' hy' hx' (.conjL (.conjR step))
    exact of_eq (PureQuotationSyntax.formula_rename _ w Q r).symm
      (conj_quote forward backward (.conjL (.conjR (.conjR step))))

/-- Read the literal compiled output of a binary source node. -/
theorem binary_of_recursion {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (kind : Fin 4) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (left right : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (w z f j a A B C n Q x y N M : Fin m)
    (hw : Source.Derives Γ (omega w)) (hn : Source.Derives Γ (.mem n w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a)) (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (fields : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q))
    (runLeft : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a x N))
    (runRight : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a y M))
    (hx : Source.Derives Γ (PureQuotationSyntax.formula left w N))
    (hy : Source.Derives Γ (PureQuotationSyntax.formula right w M)) :
    Source.Derives Γ (PureQuotationSyntax.formula (binaryOutput kind R left right) w Q) :=
  binary_of_compiled hZ kind R left right w a A f j N M Q hw ha hA hf hx hy
    (ForcingCodeBinary.binary hZ kind R H w z f j a A B C n Q x y N M hw hn hA hB hC fields run runLeft runRight)


def innerOrder {k d : Nat} (R : Source.Formula (k+2)) :
    PureSyntaxQuotation.Fm (fo_bound_context (d+2)) (fo_bound_context (k+2)) :=
  rebind (guard (d := d+1) true (ForcingExistGuardsCode.reverseOrder R) headTerm)

private theorem inner_order_of_compiled {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (w A B f j Q : Fin m)
    (hw : Source.Derives Γ (omega w))
    (hA : Source.Derives Γ (SyntaxNumeralSyntax.numeral (d+1) A))
    (hB : Source.Derives Γ (SyntaxNumeralSyntax.numeral (d+2) B))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (row : Source.Derives Γ (ForcingExistGuardsCode.compiled R w A B f j Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (innerOrder (d := d) R) w Q) := by
  let out := PureQuotationSyntax.formula (innerOrder (d := d) R) w Q
  refine NativeProofQuotation.eliminate_objects hZ 3
    (fun r v => (SyntaxMixedImageHead.head (r w) (r A) (r f) (v 0) (v 1)).conj
      ((ForcingGuardCode.compiled true (ForcingExistGuardsCode.reverseOrder R) (r w) (r A) (r f) (v 1) (v 2)).conj
        (ForcingConditionRebind.compiled (r w) (r A) (r f) (r B) (r j) (v 2) (r Q)))) (.conjR row) out ?_
  intro l Δ r v hZ' carry step
  have hw' := of_eq (omega_rename _ r) (carry hw)
  have hA' := of_eq (SyntaxNumeralSyntax.numeral_rename (d+1) A r) (carry hA)
  have hB' := of_eq (SyntaxNumeralSyntax.numeral_rename (d+2) B r) (carry hB)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
  have hj' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+1) j r) (carry (.conjL row))
  have head := head_quote (b := fo_bound_context d) (free := fo_bound_context (k+2))
    (r w) (r A) (r f) (v 0) (v 1) (.conjL step)
  have reversed := guard_of_compiled (d := d+1) hZ' true (ForcingExistGuardsCode.reverseOrder R) headTerm
    (r w) (r A) (r f) (v 1) (v 2) hw' hA' hf' head (.conjL (.conjR step))
  apply of_eq (PureQuotationSyntax.formula_rename (innerOrder (d := d) R) w Q r).symm
  exact rebind_of_compiled hZ' _ (r w) (r A) (r f) (r B) (r j) (v 2) (r Q)
    hw' hA' hB' hf' hj' reversed (.conjR (.conjR step))

private theorem exists_quote {m : Nat} {Γ : Source.Context m} {b f : PureSyntaxQuotation.Ctx}
    {child : PureSyntaxQuotation.Fm (SetSort.set :: b) f} {w X Q : Fin m}
    (hX : Source.Derives Γ (PureQuotationSyntax.formula child w X))
    (row : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 w X Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (.existsE SetSort.set child) w Q) :=
  OriginalQuotationNodeFields.tree_of_constructor 10 [PureSyntaxQuotation.formulaTree child]
    w Q (fun _ => X) (.conjI hX (.eqRefl w)) row

def existentialOutput {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (child : PureSyntaxQuotation.Fm (fo_bound_context (d+3)) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  .forallE SetSort.set
    (.imp (guard (d := d+1) false R headTerm)
      (.imp (guard (d := d+1) true R headTerm)
        (.existsE SetSort.set
          (.conj (guard (d := d+2) false R headTerm)
            (.conj (innerOrder (d := d) R)
              (.existsE SetSort.set
                (.conj (guard (d := d+3) true (ForcingExistGuardsCode.domainOrder H) headTerm) child)))))))

private theorem existential_shell_quote {m : Nat} {Γ : Source.Context m}
    {b f : PureSyntaxQuotation.Ctx}
    {qM qO : PureSyntaxQuotation.Fm (SetSort.set :: b) f}
    {rM rO : PureSyntaxQuotation.Fm (SetSort.set :: SetSort.set :: b) f}
    {dom child : PureSyntaxQuotation.Fm (SetSort.set :: SetSort.set :: SetSort.set :: b) f}
    (w a A B C fCode qMem qOrder rMem rOrder D N Q : Fin m) (v : Fin 7 → Fin m)
    (hqM : Source.Derives Γ (PureQuotationSyntax.formula qM w qMem))
    (hqO : Source.Derives Γ (PureQuotationSyntax.formula qO w qOrder))
    (hrM : Source.Derives Γ (PureQuotationSyntax.formula rM w rMem))
    (hrO : Source.Derives Γ (PureQuotationSyntax.formula rO w rOrder))
    (hD : Source.Derives Γ (PureQuotationSyntax.formula dom w D))
    (hN : Source.Derives Γ (PureQuotationSyntax.formula child w N))
    (row : Source.Derives Γ (ForcingExistCode.shellData w a A B C fCode qMem qOrder rMem rOrder D N Q v)) :
    Source.Derives Γ (PureQuotationSyntax.formula
      (.forallE SetSort.set (.imp qM (.imp qO
        (.existsE SetSort.set (.conj rM (.conj rO (.existsE SetSort.set (.conj dom child)))))))) w Q) := by
  have name := conj_quote hD hN (.conjL (.conjL row))
  have afterName := Source.Derives.conjR row
  have someName := exists_quote name (.conjL (.conjL afterName))
  have afterSomeName := Source.Derives.conjR afterName
  have ordered := conj_quote hrO someName (.conjL (.conjL afterSomeName))
  have afterOrder := Source.Derives.conjR afterSomeName
  have condition := conj_quote hrM ordered (.conjL (.conjL afterOrder))
  have afterCondition := Source.Derives.conjR afterOrder
  have someCondition := exists_quote condition (.conjL (.conjL afterCondition))
  have afterSomeCondition := Source.Derives.conjR afterCondition
  have orderGuard := imp_quote hqO someCondition (.conjL (.conjL afterSomeCondition))
  have afterOrderGuard := Source.Derives.conjR afterSomeCondition
  have outer := imp_quote hqM orderGuard (.conjL (.conjL afterOrderGuard))
  exact OriginalQuotationNodeFields.tree_of_constructor 9 [PureSyntaxQuotation.formulaTree _] w Q
    (fun _ => v 6) (.conjI outer (.eqRefl w)) (.conjL (.conjR afterOrderGuard))

/-- The existential compiler's literal output, given the quotation of its
child after the actual lift and condition rebind. -/
theorem existential_of_compiled {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (child : PureSyntaxQuotation.Fm (fo_bound_context (d+3)) (fo_bound_context (k+2)))
    (w a A B C f j N Q : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (row : Source.Derives Γ (ForcingExistCode.compiled R H w a A B C f j N Q))
    (readChild : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ X : Fin l, Source.Derives Δ (ForcingExistChildCode.compiled (r w) (r a) (r A) (r B) (r C)
        (r f) (r j) (r N) X) → Source.Derives Δ (PureQuotationSyntax.formula child (r w) X)) :
    Source.Derives Γ (PureQuotationSyntax.formula (existentialOutput R H child) w Q) := by
  let out := PureQuotationSyntax.formula (existentialOutput R H child) w Q
  refine NativeProofQuotation.eliminate_objects hZ 8
    (fun r v => ForcingExistCode.data R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q) v)
    (.conjR row) out ?_
  intro l Δ r v hZ' carry step
  have hw' := of_eq (omega_rename _ r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha)
  have hA' := SyntaxNumeralSyntax.intro_succ d (r A) (r a) ha'
    (of_eq (successor_rename A a r) (carry hA))
  have hB' := SyntaxNumeralSyntax.intro_succ (d+1) (r B) (r A) hA'
    (of_eq (successor_rename B A r) (carry hB))
  have hC' := SyntaxNumeralSyntax.intro_succ (d+2) (r C) (r B) hB'
    (of_eq (successor_rename C B r) (carry hC))
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
  have head := Source.Derives.conjL step
  have headA := head_quote (b := fo_bound_context d) (free := fo_bound_context (k+2))
    (r w) (r C) (r f) (v 0) (v 1) head
  have headB := head_quote (b := fo_bound_context (d+1)) (free := fo_bound_context (k+2))
    (r w) (r C) (r f) (v 0) (v 1) head
  have headC := head_quote (b := fo_bound_context (d+2)) (free := fo_bound_context (k+2))
    (r w) (r C) (r f) (v 0) (v 1) head
  have guards := Source.Derives.conjR step
  have qMem := guard_of_compiled (d := d+1) hZ' false R headTerm (r w) (r A) (r f) (v 1) (v 2) hw' hA' hf' headA (.conjL guards)
  have afterMember := Source.Derives.conjR guards
  have qOrder := guard_of_compiled (d := d+1) hZ' true R headTerm (r w) (r A) (r f) (v 1) (v 3) hw' hA' hf' headA (.conjL afterMember)
  have afterOrder := Source.Derives.conjR afterMember
  have rMem := guard_of_compiled (d := d+2) hZ' false R headTerm (r w) (r B) (r f) (v 1) (v 4) hw' hB' hf' headB (.conjL afterOrder)
  have afterInnerMember := Source.Derives.conjR afterOrder
  have rOrder := inner_order_of_compiled hZ' R (r w) (r A) (r B) (r f) (r j) (v 5) hw' hA' hB' hf' (.conjL afterInnerMember)
  have afterInnerOrder := Source.Derives.conjR afterInnerMember
  have dom := guard_of_compiled (d := d+3) hZ' true (ForcingExistGuardsCode.domainOrder H) headTerm
    (r w) (r C) (r f) (v 1) (v 6) hw' hC' hf' headC (.conjL afterInnerOrder)
  have afterDom := Source.Derives.conjR afterInnerOrder
  have hChild := readChild r hZ' (fun hF => carry hF) (v 7) (.conjL afterDom)
  apply of_eq (PureQuotationSyntax.formula_rename (existentialOutput R H child) w Q r).symm
  refine NativeProofQuotation.eliminate_objects hZ' 7
    (fun s u => ForcingExistCode.shellData (s (r w)) (s (r a)) (s (r A)) (s (r B)) (s (r C)) (s (r f))
      (s (v 2)) (s (v 3)) (s (v 4)) (s (v 5)) (s (v 6)) (s (v 7)) (s (r Q)) u)
    (.conjR afterDom) (PureQuotationSyntax.formula (existentialOutput R H child) (r w) (r Q)) ?_
  intro l' Δ' s u _ move shell
  apply of_eq (PureQuotationSyntax.formula_rename (existentialOutput R H child) (r w) (r Q) s).symm
  exact existential_shell_quote (s (r w)) (s (r a)) (s (r A)) (s (r B)) (s (r C)) (s (r f))
    (s (v 2)) (s (v 3)) (s (v 4)) (s (v 5)) (s (v 6)) (s (v 7)) (s (r Q)) u
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move qMem))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move qOrder))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move rMem))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move rOrder))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move dom))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move hChild)) shell


private def existentialBound (d k : Nat) :
    NativeSubstitutionSyntax.Mapping (fo_bound_context (d+1)) (fo_bound_context (d+3)) (fo_bound_context (k+2)) :=
  fun {_} i => match i with
  | .here => .bvar .here
  | .there i => .bvar (.there (.there (.there i)))

private def existentialFree (d k : Nat) :
    NativeSubstitutionSyntax.Mapping (fo_bound_context (k+2)) (fo_bound_context (d+3)) (fo_bound_context (k+2)) :=
  fun {sort} i => match sort with
  | .set => if i.index = k+1 then .bvar (.there .here) else .fvar i

def existentialChild {k d : Nat}
    (input : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context (d+3)) (fo_bound_context (k+2)) :=
  input.substituteMapped (existentialBound d k) (existentialFree d k)

private theorem existential_bound_zero {d k : Nat}
    (i : Variable (fo_bound_context (d+1)) SetSort.set) (hi : i.index = 0) :
    existentialBound d k i = (.bvar .here : PureSyntaxQuotation.Tm (fo_bound_context (d+3)) (fo_bound_context (k+2))) := by
  change Variable (SetSort.set :: fo_bound_context d) .set at i
  cases i with
  | here => rfl
  | there i => simp [Variable.index] at hi

private theorem existential_bound_positive {d k : Nat}
    (i : Variable (fo_bound_context (d+1)) SetSort.set) (hi : i.index ≠ 0) :
    PureSyntaxQuotation.termTree (existentialBound d k i) =
      .node 0 [PureSyntaxQuotation.Original.leaf (i.index+2)] := by
  change Variable (SetSort.set :: fo_bound_context d) .set at i
  cases i with
  | here => exact (hi rfl).elim
  | there i => rfl

private theorem with_numeral {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (n : Nat) (w : Fin m)
    (hw : Source.Derives Γ (omega w)) (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ i : Fin l, Source.Derives Δ (SyntaxNumeralSyntax.numeral n i) → Source.Derives Δ (out.rename r)) :
    Source.Derives Γ out :=
  NativeProofQuotation.eliminate_objects hZ 1
    (fun r v => (Source.Formula.mem (v 0) (r w)).conj (SyntaxNumeralSyntax.numeral n (v 0)))
    (SyntaxNumerals.exists_numeral hZ n w hw) out
    (fun r v hZ' carry row => use r hZ' (fun hF => carry hF) (v 0) (.conjR row))

private theorem child_edge_iff {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (bound : Bool)
    (w a A B C f j N Q i q : Fin m) (v : Fin 12 → Fin m) (result : Source.Formula m)
    (hw : Source.Derives Γ (omega w)) (hi : Source.Derives Γ (.mem i w))
    (hd : Source.Derives Γ (ForcingExistChildCode.data w a A B C f j N Q v))
    (read : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ x : Fin l, Source.Derives Δ (SyntaxVariableSyntax.code bound (r w) (r i) x) →
        Source.Derives Δ ((SyntaxCodedMixedTermSyntax.substituted (r w) (r (v 10)) (r (v 11))
          (r A) (r f) (r C) (r f) x (r q)).iff (result.rename r))) :
    Source.Derives Γ ((GraphSyntax.edge (SyntaxIndexMapSyntax.selectMap bound (v 8) (v 9)) i q).iff result) := by
  let out := (GraphSyntax.edge (SyntaxIndexMapSyntax.selectMap bound (v 8) (v 9)) i q).iff result
  refine NativeProofQuotation.eliminate_objects hZ 1
    (fun r u => (Source.Formula.mem (u 0) (r w)).conj (SyntaxVariableSyntax.code bound (r w) (r i) (u 0)))
    (SyntaxVariables.exists_code hZ bound w i hw hi) out ?_
  intro l Δ r u hZ' carry row
  have atGraph := ForcingExistChildTerms.at_graph hZ' bound (r w) (r a) (r A) (r B) (r C) (r f)
    (r j) (r N) (r Q) (u 0) (r q) (r i) (fun k => r (v k))
    (of_eq (omega_rename w r) (carry hw))
    (of_eq (ForcingExistChildCode.data_rename w a A B C f j N Q v r) (carry hd)) (.conjR row)
  have quote := read r hZ' (fun hF => carry hF) (u 0) (.conjR row)
  simpa only [out, Source.Formula.rename, Source.Formula.iff, GraphSyntax.edge_rename, SyntaxIndexMapSyntax.selectMap_map]
    using SyntaxTypeLocalTransfer.iff_trans (.conjI (.conjR atGraph) (.conjL atGraph)) quote

private theorem variable_index_subst {m : Nat} {Γ : Source.Context m} (bound : Bool)
    (w i j n : Fin m) (same : Source.Derives Γ (.equal i j))
    (row : Source.Derives Γ (SyntaxVariableSyntax.code bound w i n)) :
    Source.Derives Γ (SyntaxVariableSyntax.code bound w j n) := by
  let P := SyntaxVariableSyntax.code bound w.castSucc (Fin.last m) n.castSucc
  have atIndex (t : Fin m) : P.instantiate t = SyntaxVariableSyntax.code bound w t n := by
    simp only [P, Source.Formula.instantiate, SyntaxVariableSyntax.code_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (atIndex j) (.eqSubst P same (of_eq (atIndex i).symm row))


open scoped PPAC.Migration.ExistingConstructible

private theorem old_bound_point {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (s : Nat) (w a A C f j i x q : Fin m) (v : Fin 12 → Fin m)
    (hw : Source.Derives Γ (omega w))
    (atSource : Source.Derives Γ (.mem i A))
    (priorIn : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ p : Fin l, Source.Derives Δ (SyntaxNumeralSyntax.numeral s p) → Source.Derives Δ (.mem p (r a)))
    (hi : Source.Derives Γ (SyntaxNumeralSyntax.numeral s.succ i))
    (hx : Source.Derives Γ (SyntaxVariableSyntax.code true w i x))
    (laws : Source.Derives Γ (ForcingExistChildTerms.laws w a A C f j v)) :
    Source.Derives Γ ((SyntaxCodedMixedTermSyntax.substituted w (v 10) (v 11) A f C f x q).iff
      (OriginalTreeQuotationSyntax.tree (.node 0 [PureSyntaxQuotation.Original.leaf (s+3)]) w q)) := by
  let value (u : Nat) {l : Nat} (r : Fin m → Fin l) :=
    (SyntaxCodedMixedTermSyntax.substituted (r w) (r (v 10)) (r (v 11)) (r A) (r f) (r C) (r f) (r x) (r q)).iff
      (OriginalTreeQuotationSyntax.tree (.node 0 [PureSyntaxQuotation.Original.leaf u]) (r w) (r q))
  refine with_numeral hZ s w hw (value (s+3) id) ?_
  intro l Δ r hZ₁ carry p hp
  simp only [value, id_eq, Source.Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename,
    OriginalTreeQuotationSyntax.tree_rename]
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  have hpMem := priorIn r hZ₁ (fun hF => carry hF) p hp
  refine with_numeral hZ₁ (s+2) (r w) hw₁ (value (s+3) r) ?_
  intro l₂ Δ₂ r₂ hZ₂ carry₂ k hk
  simp only [value, Source.Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename,
    OriginalTreeQuotationSyntax.tree_rename]
  have hw₂ := of_eq (omega_rename (r w) r₂) (carry₂ hw₁)
  refine with_numeral hZ₂ (s+3) (r₂ (r w)) hw₂ (value (s+3) (r₂ ∘ r)) ?_
  intro l₃ Δ₃ r₃ hZ₃ carry₃ e he
  simp only [value, Function.comp_def, Source.Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename,
    OriginalTreeQuotationSyntax.tree_rename]
  let t := r₃ ∘ r₂ ∘ r
  have move {F : Source.Formula m} (hF : Source.Derives Γ F) : Source.Derives Δ₃ (F.rename t) :=
    of_eq (by simp only [t, SourceAlgebra.rename_comp, Function.comp_def]) (carry₃ (carry₂ (carry hF)))
  have omega₃ := of_eq (omega_rename w t) (move hw)
  have laws₃ := of_eq (ForcingExistChildTerms.laws_rename w a A C f j v t) (move laws)
  have hp₃ := of_eq (SyntaxNumeralSyntax.numeral_rename s (r₂ p) r₃)
    (carry₃ (of_eq (SyntaxNumeralSyntax.numeral_rename s p r₂) (carry₂ hp)))
  have hk₃ := of_eq (SyntaxNumeralSyntax.numeral_rename (s+2) k r₃) (carry₃ hk)
  have hi₃ := of_eq (SyntaxNumeralSyntax.numeral_rename s.succ i t) (move hi)
  have hx₃ := of_eq (SyntaxVariableSyntax.code_rename true w i x t) (move hx)
  have hEdge₁ := numeral_successor hZ₃ s (r₃ (r₂ p)) (t i) hp₃ hi₃
  have hEdge₂ := numeral_successor hZ₃ (s+1) (t i) (r₃ k) hi₃ hk₃
  have hEdge₃ := numeral_successor hZ₃ (s+2) (r₃ k) e hk₃ he
  have row := ForcingExistChildTerms.at_laws (t w) (t a) (t A) (t C) (t f) (t j) (fun z => t (v z))
    ![t x, t q, t i, r₃ (r₂ p), r₃ k, e, t i, t i] laws₃
  have out := Source.Derives.impE (.conjR (.conjR (.conjR row)))
    (.conjI (carry₃ (carry₂ hpMem)) (.conjI (move atSource)
      (.conjI hEdge₁ (.conjI hEdge₂ (.conjI hEdge₃ hx₃)))))
  have quote := OriginalQuotationVariableFields.variable_iff hZ₃ true (s+3) (t w) e (t q) omega₃ he
  exact SyntaxTypeLocalTransfer.iff_trans out (.conjI (.conjR quote) (.conjL quote))

private theorem selected_free_point {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (w a A C f j x q : Fin m) (v : Fin 12 → Fin m)
    (hw : Source.Derives Γ (omega w))
    (atSource : Source.Derives Γ (.mem j f))
    (hx : Source.Derives Γ (SyntaxVariableSyntax.code false w j x))
    (laws : Source.Derives Γ (ForcingExistChildTerms.laws w a A C f j v)) :
    Source.Derives Γ ((SyntaxCodedMixedTermSyntax.substituted w (v 10) (v 11) A f C f x q).iff
      (OriginalTreeQuotationSyntax.tree (.node 0 [PureSyntaxQuotation.Original.leaf 1]) w q)) := by
  let value {l : Nat} (r : Fin m → Fin l) :=
    (SyntaxCodedMixedTermSyntax.substituted (r w) (r (v 10)) (r (v 11)) (r A) (r f) (r C) (r f) (r x) (r q)).iff
      (OriginalTreeQuotationSyntax.tree (.node 0 [PureSyntaxQuotation.Original.leaf 1]) (r w) (r q))
  refine with_numeral hZ 0 w hw (value id) ?_
  intro l Δ r hZ₁ carry z hz
  simp only [value, id_eq, Source.Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename,
    OriginalTreeQuotationSyntax.tree_rename]
  have hw₁ := of_eq (omega_rename w r) (carry hw)
  refine with_numeral hZ₁ 1 (r w) hw₁ (value r) ?_
  intro l₂ Δ₂ r₂ hZ₂ carry₂ u hu
  simp only [value, Source.Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename,
    OriginalTreeQuotationSyntax.tree_rename]
  let s := r₂ ∘ r
  have move {F : Source.Formula m} (hF : Source.Derives Γ F) : Source.Derives Δ₂ (F.rename s) :=
    of_eq (by simp only [s, SourceAlgebra.rename_comp, Function.comp_def]) (carry₂ (carry hF))
  have hw₂ := of_eq (omega_rename w s) (move hw)
  have laws₂ := of_eq (ForcingExistChildTerms.laws_rename w a A C f j v s) (move laws)
  have hz₂ := of_eq (SyntaxNumeralSyntax.numeral_rename 0 z r₂) (carry₂ hz)
  have hx₂ := of_eq (SyntaxVariableSyntax.code_rename false w j x s) (move hx)
  have successorOne := numeral_successor hZ₂ 0 (r₂ z) u hz₂ hu
  have row := ForcingExistChildTerms.at_laws (s w) (s a) (s A) (s C) (s f) (s j) (fun z => s (v z))
    ![s x, s q, s j, s j, s j, s j, r₂ z, u] laws₂
  have out := Source.Derives.impE (.conjL (.conjR row)) (.conjI (move atSource) (.conjI hx₂ (.conjI hz₂ successorOne)))
  have quote := OriginalQuotationVariableFields.variable_iff hZ₂ true 1 (s w) u (s q) hw₂ hu
  exact SyntaxTypeLocalTransfer.iff_trans out (.conjI (.conjR quote) (.conjL quote))


private theorem existential_bound_images {m d k : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (w a A B C f j N Q : Fin m) (v : Fin 12 → Fin m)
    (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (SyntaxNumeralSyntax.numeral (d+1) A))
    (row : Source.Derives Γ (ForcingExistChildCode.data w a A B C f j N Q v))
    (enc : Source.Derives Γ (SyntaxMixedImageCodeSyntax.encoded w (v 8) A C f (v 10))) :
    Source.Derives Γ (TermImageQuotationSyntax.images
      (NativeSubstitutionImages.images (fo_bound_context (d+1)) (existentialBound d k)) w (v 10)) := by
  let ts := NativeSubstitutionImages.images (fo_bound_context (d+1)) (existentialBound d k)
  have len : ts.length = d+1 := by
    simp only [ts, NativeSubstitutionImages.images_length, fo_bound_context, List.length_replicate]
  refine quote_image_list hZ ts w (v 8) A C f (v 10) hw
    (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n A) len.symm) hA) enc ?_
  intro l Δ r hZ' carry index i q hi
  have hw' := of_eq (omega_rename w r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha)
  have hA' := of_eq (SyntaxNumeralSyntax.numeral_rename (d+1) A r) (carry hA)
  have step := of_eq (ForcingExistChildCode.data_rename w a A B C f j N Q v r) (carry row)
  have laws := ForcingExistChildTerms.from_data hZ' (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q)
    (fun u => r (v u)) hw' step
  let entry := fo_bound_variable (index.cast len)
  have ix : entry.index = index.val := native_index (index.cast len)
  rw [show ts.get index = existentialBound d k entry from image_at (existentialBound d k) index]
  have hm := SyntaxNumerals.range hZ' index.val (r w) i hw' hi
  have scopeMem := SyntaxNumeralMembers.index_member hZ' (d+1) (index.cast len) (r A) i hA' hi
  refine child_edge_iff hZ' true (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q) i q
    (fun u => r (v u)) (PureQuotationSyntax.term (existentialBound d k entry) (r w) q) hw' hm step ?_
  intro l₂ Δ₂ s hZ₂ move x hx
  let t := s ∘ r
  have hw₂ := of_eq (omega_rename (r w) s) (move hw')
  have laws₂ := of_eq (ForcingExistChildTerms.laws_rename _ _ _ _ _ _ _ s) (move laws)
  have hi₂ := of_eq (SyntaxNumeralSyntax.numeral_rename index.val i s) (move hi)
  rw [PureQuotationSyntax.term_rename]
  by_cases zero : index.val = 0
  · rw [existential_bound_zero entry (ix.trans zero)]
    have hZero := of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (s i)) zero) hi₂
    have point := ForcingExistChildTerms.at_laws (t w) (t a) (t A) (t C) (t f) (t j) (fun u => t (v u))
      ![x, s q, s i, s i, s i, s i, s i, s i] laws₂
    have value := Source.Derives.impE (.conjL point) (.conjI hZero hx)
    have head := head_quote (b := fo_bound_context (d+2)) (free := fo_bound_context (k+2))
      (t w) (t C) (t f) (t (v 0)) (t (v 1))
      (of_eq (SyntaxMixedImageHead.head_rename _ _ _ _ _ s) (move (.conjL step)))
    exact SyntaxTypeLocalTransfer.iff_trans value (term_eq_iff hZ₂ _ (t w) (t (v 1)) (s q) hw₂ head)
  · let p := index.val - 1
    have sp : p+1 = index.val := by omega
    have tree := existential_bound_positive (k := k) entry (fun h => zero (ix.symm.trans h))
    simp only [PureQuotationSyntax.term, tree, ix, ← sp]
    refine old_bound_point hZ₂ p (t w) (t a) (t A) (t C) (t f) (t j) (s i) x (s q) (fun u => t (v u))
      hw₂ (move scopeMem) ?_ (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (s i)) sp.symm) hi₂)
      hx laws₂
    intro l₃ Δ₃ u hZ₃ pass pred hp
    have hSmall : p < d := by
      have bnd := (index.cast len).isLt
      change index.val < d+1 at bnd
      omega
    have hScope := of_eq (SyntaxNumeralSyntax.numeral_rename d (t a) u)
      (pass (of_eq (SyntaxNumeralSyntax.numeral_rename d (r a) s) (move ha')))
    exact SyntaxNumeralMembers.index_member hZ₃ d ⟨p, hSmall⟩ (u (t a)) pred hScope hp

private theorem existential_free_images {m d k : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (w a A B C f j N Q : Fin m) (v : Fin 12 → Fin m)
    (hw : Source.Derives Γ (omega w))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (row : Source.Derives Γ (ForcingExistChildCode.data w a A B C f j N Q v))
    (enc : Source.Derives Γ (SyntaxMixedImageCodeSyntax.encoded w (v 9) f C f (v 11))) :
    Source.Derives Γ (TermImageQuotationSyntax.images
      (NativeSubstitutionImages.images (fo_bound_context (k+2)) (existentialFree d k)) w (v 11)) := by
  let ts := NativeSubstitutionImages.images (fo_bound_context (k+2)) (existentialFree d k)
  have len : ts.length = k+2 := by
    simp only [ts, NativeSubstitutionImages.images_length, fo_bound_context, List.length_replicate]
  refine quote_image_list hZ ts w (v 9) f C f (v 11) hw
    (of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n f) len.symm) hf) enc ?_
  intro l Δ r hZ' carry index i q hi
  have hw' := of_eq (omega_rename w r) (carry hw)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
  have hj' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+1) j r) (carry hj)
  have step := of_eq (ForcingExistChildCode.data_rename w a A B C f j N Q v r) (carry row)
  have laws := ForcingExistChildTerms.from_data hZ' (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q)
    (fun u => r (v u)) hw' step
  rw [show ts.get index = _ from image_at (existentialFree d k) index]
  have hm := SyntaxNumerals.range hZ' index.val (r w) i hw' hi
  have scopeMem := SyntaxNumeralMembers.index_member hZ' (k+2) (index.cast len) (r f) i hf' hi
  refine child_edge_iff hZ' false (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q) i q
    (fun u => r (v u)) (PureQuotationSyntax.term (existentialFree d k (fo_bound_variable (index.cast len))) (r w) q)
    hw' hm step ?_
  intro l₂ Δ₂ s hZ₂ move x hx
  let t := s ∘ r
  have hw₂ := of_eq (omega_rename (r w) s) (move hw')
  have hf₂ := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) (r f) s) (move hf')
  have hj₂ := of_eq (SyntaxNumeralSyntax.numeral_rename (k+1) (r j) s) (move hj')
  have hi₂ := of_eq (SyntaxNumeralSyntax.numeral_rename index.val i s) (move hi)
  have laws₂ := of_eq (ForcingExistChildTerms.laws_rename _ _ _ _ _ _ _ s) (move laws)
  rw [PureQuotationSyntax.term_rename]
  by_cases same : index.val = k+1
  · simp only [existentialFree, native_index, Fin.val_cast, same, ↓reduceIte]
    have hiSel := of_eq (congrArg (fun n => SyntaxNumeralSyntax.numeral n (s i)) same) hi₂
    have eq := SyntaxNumerals.unique hZ₂ (k+1) (s i) (t j) hiSel hj₂
    have hxSel := variable_index_subst false (t w) (s i) (t j) x eq hx
    have jMem := SyntaxNumeralMembers.index_member hZ₂ (k+2) (Fin.last (k+1)) (t f) (t j) hf₂ hj₂
    exact selected_free_point hZ₂ (t w) (t a) (t A) (t C) (t f) (t j) x (s q)
      (fun u => t (v u)) hw₂ jMem hxSel laws₂
  · simp only [existentialFree, native_index, Fin.val_cast, same, ↓reduceIte]
    have diff := SyntaxNumerals.different hZ₂ index.val (k+1) same (s i) (t j) hi₂ hj₂
    have point := ForcingExistChildTerms.at_laws (t w) (t a) (t A) (t C) (t f) (t j) (fun u => t (v u))
      ![x, s q, s i, s i, s i, s i, s i, s i] laws₂
    have value := Source.Derives.impE (.conjL (.conjR (.conjR point))) (.conjI (move scopeMem) (.conjI hx diff))
    have quote := OriginalQuotationVariableFields.variable_iff hZ₂ false index.val (t w) (s i) (s q) hw₂ hi₂
    exact of_eq (by simp only [PureQuotationSyntax.term, PureSyntaxQuotation.termTree, native_index,
      Fin.val_cast, SyntaxVariableSyntax.tag]; rfl) (SyntaxTypeLocalTransfer.iff_trans value (.conjI (.conjR quote) (.conjL quote)))

theorem existential_child_of_compiled {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (child : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2)))
    (w a A B C f j N Q : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula child w N))
    (row : Source.Derives Γ (ForcingExistChildCode.compiled w a A B C f j N Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (existentialChild child) w Q) := by
  let out := PureQuotationSyntax.formula (existentialChild child) w Q
  refine NativeProofQuotation.eliminate_objects hZ 12
    (fun r v => ForcingExistChildCode.data (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q) v) row out ?_
  intro l Δ r v hZ' carry step
  have hw' := of_eq (omega_rename _ r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha)
  have hA' := SyntaxNumeralSyntax.intro_succ d (r A) (r a) ha' (of_eq (successor_rename A a r) (carry hA))
  have hB' := SyntaxNumeralSyntax.intro_succ (d+1) (r B) (r A) hA' (of_eq (successor_rename B A r) (carry hB))
  have hC' := SyntaxNumeralSyntax.intro_succ (d+2) (r C) (r B) hB' (of_eq (successor_rename C B r) (carry hC))
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
  have hj' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+1) j r) (carry hj)
  have rowTables := Source.Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR step)))))))
  have atBound := existential_bound_images (k := k) hZ' (r w) (r a) (r A) (r B) (r C) (r f)
    (r j) (r N) (r Q) v hw' ha' hA' step (.conjL rowTables)
  have atFree := existential_free_images (d := d) hZ' (r w) (r a) (r A) (r B) (r C) (r f)
    (r j) (r N) (r Q) v hw' hf' hj' step (.conjL (.conjR rowTables))
  have mapped := Source.Derives.conjL (.conjR (.conjR rowTables))
  have legal := SyntaxMixedFormulaJudgment.legal (r w) (v 10) (v 11) (r A) (r f) (r C) (r f) (r N) (r Q) mapped
  have iff := NativeFormulaQuotationCorrespondence.formula_iff hZ' child (existentialBound d k) (existentialFree d k)
    (r w) (v 10) (v 11) (r A) (r f) (r C) (r f) (r N) (r Q) hw'
    (by simpa [fo_bound_context] using hA') (by simpa [fo_bound_context] using hf')
    (by simpa [fo_bound_context] using hC') (by simpa [fo_bound_context] using hf')
    (.conjI (.conjI atBound atFree) (.conjL legal))
    (of_eq (PureQuotationSyntax.formula_rename child w N r) (carry quote))
  exact of_eq (PureQuotationSyntax.formula_rename (existentialChild child) w Q r).symm (.impE (.conjL iff) mapped)


private theorem existential_from_child {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (child : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2)))
    (w a A B C f j N Q : Fin m) (hw : Source.Derives Γ (omega w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula child w N))
    (row : Source.Derives Γ (ForcingExistCode.compiled R H w a A B C f j N Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (existentialOutput R H (existentialChild child)) w Q) := by
  refine existential_of_compiled hZ R H (existentialChild child) w a A B C f j N Q hw ha hA hB hC hf row ?_
  intro l Δ r hZ' carry X atChild
  exact existential_child_of_compiled hZ' child (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) X
    (of_eq (omega_rename _ r) (carry hw))
    (of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha))
    (of_eq (successor_rename A a r) (carry hA))
    (of_eq (successor_rename B A r) (carry hB))
    (of_eq (successor_rename C B r) (carry hC))
    (of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename (k+1) j r) (carry (.conjL row)))
    (of_eq (PureQuotationSyntax.formula_rename child w N r) (carry quote)) atChild

/-- Interpret the actual existential recursion row, including the exact
replacement of the old selected condition and the new name in its child. -/
theorem existential_of_recursion {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (child : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2)))
    (w z f j a A B C n Q x N : Fin m) (hw : Source.Derives Γ (omega w))
    (hn : Source.Derives Γ (.mem n w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (fields : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 10 w x n))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q))
    (childRun : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j A x N))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula child w N)) :
    Source.Derives Γ (PureQuotationSyntax.formula (existentialOutput R H (existentialChild child)) w Q) := by
  have row : Source.Derives Γ (ForcingExistCode.compiled R H w a A B C f j N Q) :=
    ForcingCodeUnary.unary hZ 2 R H w z f j a A B C n Q x N hw hn hA hB hC fields run childRun
  exact existential_from_child hZ R H child w a A B C f j N Q hw ha hf hA hB hC quote row


def universalOutput {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (child : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2))) :
    PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
  negativeOutput R (existentialOutput R H (existentialChild (negativeOutput R child)))

/-- The original universal branch uses negation, existence, and negation
at the scopes recorded by the compiler. -/
theorem universal_of_recursion {k d m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (child : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2)))
    (w z f j a A B C n Q x N : Fin m) (hw : Source.Derives Γ (omega w))
    (hn : Source.Derives Γ (.mem n w))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hA : Source.Derives Γ (successor A a)) (hB : Source.Derives Γ (successor B A))
    (hC : Source.Derives Γ (successor C B))
    (fields : Source.Derives Γ (SyntaxLogicalSyntax.singleCode 9 w x n))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n Q))
    (childRun : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j A x N))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula child w N)) :
    Source.Derives Γ (PureQuotationSyntax.formula (universalOutput R H child) w Q) := by
  have row : Source.Derives Γ (ForcingLogicalCode.universal R H w a A B C f j N Q) :=
    ForcingCodeUnary.unary hZ 1 R H w z f j a A B C n Q x N hw hn hA hB hC fields run childRun
  let out := PureQuotationSyntax.formula (universalOutput R H child) w Q
  refine NativeProofQuotation.eliminate_objects hZ 2
    (fun r v => (ForcingNegCode.compiled R (r w) (r A) (r B) (r f) (r j) (r N) (v 0)).conj
      ((ForcingExistCode.compiled R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) (v 0) (v 1)).conj
        (ForcingNegCode.compiled R (r w) (r a) (r A) (r f) (r j) (v 1) (r Q)))) row out ?_
  intro l Δ r v hZ' carry step
  have hw' := of_eq (omega_rename w r) (carry hw)
  have ha' := of_eq (SyntaxNumeralSyntax.numeral_rename d a r) (carry ha)
  have hf' := of_eq (SyntaxNumeralSyntax.numeral_rename (k+2) f r) (carry hf)
  have hA' := of_eq (successor_rename A a r) (carry hA)
  have hB' := of_eq (successor_rename B A r) (carry hB)
  have hC' := of_eq (successor_rename C B r) (carry hC)
  have scopeA := SyntaxNumeralSyntax.intro_succ d (r A) (r a) ha' hA'
  have inner := negative_of_compiled hZ' R child (r w) (r A) (r B) (r f) (r j) (r N) (v 0)
    hw' scopeA hB' hf' (of_eq (PureQuotationSyntax.formula_rename child w N r) (carry quote)) (.conjL step)
  have middle := existential_from_child hZ' R H (negativeOutput R child) (r w) (r a) (r A) (r B) (r C) (r f)
    (r j) (v 0) (v 1) hw' ha' hf' hA' hB' hC' inner (.conjL (.conjR step))
  apply of_eq (PureQuotationSyntax.formula_rename (universalOutput R H child) w Q r).symm
  exact negative_of_compiled hZ' R _ (r w) (r a) (r A) (r f) (r j) (v 1) (r Q)
    hw' ha' hA' hf' middle (.conjR (.conjR step))


def sourceOutput {k n d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (v : Fin n → Variable (fo_bound_context d) SetSort.set) :
    Source.Formula n → PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))
  | .bot => .falsum
  | .mem x y => atom false R (.bvar (v x)) (.bvar (v y))
  | .equal x y => atom true R (.bvar (v x)) (.bvar (v y))
  | .conj x y => (sourceOutput R H v x).conj (sourceOutput R H v y)
  | .imp x y => implicationOutput R (sourceOutput R H v x) (sourceOutput R H v y)
  | .disj x y => disjunctionOutput R (sourceOutput R H v x) (sourceOutput R H v y)
  | .all x => universalOutput R H (sourceOutput R H (Translation.lift v) x)
  | .ex x => existentialOutput R H (existentialChild (sourceOutput R H (Translation.lift v) x))

private structure FixedFrame (k d : Nat) {m : Nat} (Γ : Source.Context m) where
  w : Fin m
  z : Fin m
  f : Fin m
  j : Fin m
  a : Fin m
  zf : ZFContext.Evidence Γ
  omega : Source.Derives Γ (omega w)
  zero : Source.Derives Γ (empty z)
  width : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f)
  selected : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j)
  scope : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a)

private def FixedFrame.map {k d m l : Nat} {Γ : Source.Context m} {Δ : Source.Context l}
    (p : FixedFrame k d Γ) (r : Fin m → Fin l) (hZ : ZFContext.Evidence Δ)
    (carry : ∀ {G}, Source.Derives Γ G → Source.Derives Δ (G.rename r)) :
    FixedFrame k d Δ where
  w := r p.w
  z := r p.z
  f := r p.f
  j := r p.j
  a := r p.a
  zf := hZ
  omega := of_eq (omega_rename p.w r) (carry p.omega)
  zero := of_eq (empty_rename p.z r) (carry p.zero)
  width := of_eq (SyntaxNumeralSyntax.numeral_rename _ p.f r) (carry p.width)
  selected := of_eq (SyntaxNumeralSyntax.numeral_rename _ p.j r) (carry p.selected)
  scope := of_eq (SyntaxNumeralSyntax.numeral_rename _ p.a r) (carry p.scope)

private def FixedFrame.next {k d m : Nat} {Γ : Source.Context m} (p : FixedFrame k d Γ) (A : Fin m)
    (hA : Source.Derives Γ (successor A p.a)) : FixedFrame k (d+1) Γ where
  w := p.w
  z := p.z
  f := p.f
  j := p.j
  a := A
  zf := p.zf
  omega := p.omega
  zero := p.zero
  width := p.width
  selected := p.selected
  scope := SyntaxNumeralSyntax.intro_succ d A p.a p.scope hA

private theorem with_fixed_scopes {k d m : Nat} {Γ : Source.Context m} (p : FixedFrame k d Γ)
    (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {G}, Source.Derives Γ G → Source.Derives Δ (G.rename r)) →
      ∀ A B C : Fin l, Source.Derives Δ (successor A (r p.a)) →
      Source.Derives Δ (successor B A) → Source.Derives Δ (successor C B) →
      Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  refine with_numeral p.zf (d+1) p.w p.omega out ?_
  intro l Δ r hZ carry A hA
  let p₁ := p.map r hZ (fun h => carry h)
  refine with_numeral hZ (d+2) p₁.w p₁.omega (out.rename r) ?_
  intro l₂ Δ₂ s hZ₂ move B hB
  let p₂ := p₁.map s hZ₂ (fun h => move h)
  refine with_numeral hZ₂ (d+3) p₂.w p₂.omega ((out.rename r).rename s) ?_
  intro l₃ Δ₃ t hZ₃ pass C hC
  let p₃ := p₂.map t hZ₃ (fun h => pass h)
  have A₃ := of_eq (SyntaxNumeralSyntax.numeral_rename (d+1) (s A) t)
    (pass (of_eq (SyntaxNumeralSyntax.numeral_rename (d+1) A s) (move hA)))
  have B₃ := of_eq (SyntaxNumeralSyntax.numeral_rename (d+2) B t) (pass hB)
  have sA := numeral_successor hZ₃ d p₃.a (t (s A)) p₃.scope A₃
  have sB := numeral_successor hZ₃ (d+1) (t (s A)) (t B) A₃ B₃
  have sC := numeral_successor hZ₃ (d+2) (t B) C B₃ hC
  let u := t ∘ s ∘ r
  have carryAll {G : Source.Formula m} (h : Source.Derives Γ G) : Source.Derives Δ₃ (G.rename u) :=
    of_eq (by simp only [u, SourceAlgebra.rename_comp, Function.comp_def]) (pass (move (carry h)))
  exact of_eq (by simp only [u, SourceAlgebra.rename_comp, Function.comp_def])
    (use u hZ₃ (fun h => carryAll h) (t (s A)) (t B) C sA sB sC)

private theorem with_tree {m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (tree : PureSyntaxQuotation.Original.Tree) (w : Fin m)
    (hw : Source.Derives Γ (omega w)) (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ i : Fin l, Source.Derives Δ (OriginalTreeQuotationSyntax.tree tree (r w) i) →
        Source.Derives Δ (out.rename r)) : Source.Derives Γ out :=
  ProjectCompilerQuotation.eliminate_quotations hZ 1 (fun _ => tree) w hw out
    (fun r v hZ' carry quote => use r hZ' (fun h => carry h) (v 0) (quote 0))

private theorem with_fields {m : Nat} {Γ : Source.Context m} (hZ : ZFContext.Evidence Γ)
    (trees : List PureSyntaxQuotation.Original.Tree) (w : Fin m) (hw : Source.Derives Γ (omega w))
    (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ fields : Fin trees.length → Fin l,
        Source.Derives Δ (OriginalQuotationFieldSyntax.fields trees (r w) fields) → Source.Derives Δ (out.rename r)) :
    Source.Derives Γ out :=
  ProjectCompilerQuotation.eliminate_quotations hZ trees.length trees.get w hw out
    (fun r fields hZ' carry quote => use r hZ' (fun h => carry h) fields
      (OriginalQuotationFieldSyntax.intro_fields trees (r w) fields quote))

private theorem with_child_run {k d m : Nat} {Γ : Source.Context m}
    (p : FixedFrame k d Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (φ : PureSyntaxQuotation.Fm (fo_bound_context d) []) (x : Fin m)
    (quote : Source.Derives Γ (PureQuotationSyntax.formula φ p.w x)) (out : Source.Formula m)
    (use : ∀ {l : Nat} {Δ : Source.Context l} (r : Fin m → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
      ∀ X : Fin l, Source.Derives Δ (ForcingCodeRecursion.compiled R H (r p.w) (r p.z) (r p.f) (r p.j) (r p.a) (r x) X) →
        Source.Derives Δ (out.rename r)) : Source.Derives Γ out := by
  have typed := PureQuotationFormulaTyping.formula_type p.zf φ p.w p.a p.z x p.omega
    (by simpa only [fo_bound_context, List.length_replicate] using p.scope) p.zero quote
  exact NativeProofQuotation.eliminate_objects p.zf 1
    (fun r v => ForcingCodeRecursion.compiled R H (r p.w) (r p.z) (r p.f) (r p.j) (r p.a) (r x) (v 0))
    (ForcingCodeTotal.total p.zf R H p.w p.z p.f p.j p.a x p.omega p.zero p.width p.selected typed) out
    (fun r v hZ' carry row => use r hZ' (fun h => carry h) (v 0) row)


private def FixedRead {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (input : PureSyntaxQuotation.Fm (fo_bound_context d) [])
    (output : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))) : Prop :=
  ∀ {m : Nat} {Γ : Source.Context m} (p : FixedFrame k d Γ) (n Q : Fin m),
    Source.Derives Γ (PureQuotationSyntax.formula input p.w n) →
    Source.Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.a n Q) →
    Source.Derives Γ (PureQuotationSyntax.formula output p.w Q)

private theorem read_atom {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (equality : Bool) (x y : Variable (fo_bound_context d) SetSort.set) :
    FixedRead R H
      (if equality then .equal (.bvar x) (.bvar y) else .rel RelationSymbol.membership (.cons (.bvar x) (.cons (.bvar y) .nil)))
      (atom equality R (.bvar x) (.bvar y)) := by
  intro m Γ p n Q quote run
  let left : PureSyntaxQuotation.Tm (fo_bound_context d) [] := .bvar x
  let right : PureSyntaxQuotation.Tm (fo_bound_context d) [] := .bvar y
  let trees := [PureSyntaxQuotation.termTree left, PureSyntaxQuotation.termTree right]
  let out := PureQuotationSyntax.formula (atom equality R (.bvar x) (.bvar y)) p.w Q
  refine with_fixed_scopes p out ?_
  intro l Δ r hZ carry A B C hA hB hC
  let p₁ := p.map r hZ (fun h => carry h)
  refine with_fields hZ trees p₁.w p₁.omega (out.rename r) ?_
  intro l₂ Δ₂ s hZ₂ move fields hFields
  let p₂ := p₁.map s hZ₂ (fun h => move h)
  let u := s ∘ r
  have all {G : Source.Formula m} (h : Source.Derives Γ G) : Source.Derives Δ₂ (G.rename u) :=
    of_eq (SourceAlgebra.rename_comp G r s) (move (carry h))
  have q := of_eq (PureQuotationSyntax.formula_rename _ p.w n u) (all quote)
  have hRun := of_eq (ForcingCodeRecursion.compiled_rename R H p.w p.z p.f p.j p.a n Q u) (all run)
  have ha₂ := of_eq (successor_rename A (r p.a) s) (move hA)
  have hb₂ := of_eq (successor_rename B A s) (move hB)
  have hc₂ := of_eq (successor_rename C B s) (move hC)
  have bound : Source.Derives Δ₂ (SyntaxNumeralSyntax.numeral (fo_bound_context d).length p₂.a) := by
    simpa only [fo_bound_context, List.length_replicate] using p₂.scope
  have lx : Source.Derives Δ₂ (PureQuotationSyntax.term left p₂.w (fields 0)) := .conjL hFields
  have ly : Source.Derives Δ₂ (PureQuotationSyntax.term right p₂.w (fields 1)) := .conjL (.conjR hFields)
  have tx := PureQuotationTermTyping.term_type hZ₂ left p₂.w p₂.a p₂.z (fields 0) p₂.omega bound p₂.zero lx
  have ty := PureQuotationTermTyping.term_type hZ₂ right p₂.w p₂.a p₂.z (fields 1) p₂.omega bound p₂.zero ly
  apply of_eq (SourceAlgebra.rename_comp out r s).symm
  apply of_eq (PureQuotationSyntax.formula_rename _ p.w Q u).symm
  cases equality
  · let order := atom false R (.bvar x : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2))) (.bvar y)
    refine with_tree hZ₂ (PureSyntaxQuotation.Original.leaf 0) p₂.w p₂.omega
      (PureQuotationSyntax.formula order p₂.w (u Q)) ?_
    intro l₃ Δ₃ t hZ₃ pass symbol hs
    let p₃ := p₂.map t hZ₃ (fun h => pass h)
    have hs' : Source.Derives Δ₃ (SyntaxAtomSyntax.zeroScalar p₃.w symbol) :=
      OriginalQuotationNodeFields.tree_to_constructor hZ₃ 0 [] p₃.w symbol Fin.elim0 p₃.omega (.eqRefl p₃.w) hs
    have q₃ := of_eq (PureQuotationSyntax.formula_rename _ p₂.w (u n) t) (pass q)
    have left₃ := of_eq (PureQuotationSyntax.term_rename left p₂.w (fields 0) t) (pass lx)
    have right₃ := of_eq (PureQuotationSyntax.term_rename right p₂.w (fields 1) t) (pass ly)
    let args := SyntaxAtomSyntax.three symbol (t (fields 0)) (t (fields 1))
    have quotedFields : Source.Derives Δ₃ (OriginalQuotationFieldSyntax.fields
        (PureSyntaxQuotation.Original.leaf 0 :: trees) p₃.w args) :=
      .conjI hs (.conjI left₃ (.conjI right₃ (.eqRefl p₃.w)))
    have code := OriginalQuotationNodeFields.tree_to_constructor hZ₃ 2
      (PureSyntaxQuotation.Original.leaf 0 :: trees) p₃.w (t (u n)) args p₃.omega quotedFields q₃
    have typedX := of_eq (SyntaxTermSyntax.term_rename p₂.w p₂.a p₂.z (fields 0) t) (pass tx)
    have typedY := of_eq (SyntaxTermSyntax.term_rename p₂.w p₂.a p₂.z (fields 1) t) (pass ty)
    have hn := OriginalTreeQuotationProperties.tree_range hZ₃ _ p₃.w (t (u n)) p₃.omega q₃
    apply of_eq (PureQuotationSyntax.formula_rename order p₂.w (u Q) t).symm
    exact atom_of_recursion hZ₃ false R H (.bvar x) (.bvar y) p₃.w p₃.z p₃.f p₃.j p₃.a
      (t (s A)) (t (s B)) (t (s C)) (t (u n)) symbol (t (fields 0)) (t (fields 1)) (t (u Q))
      p₃.omega p₃.scope hn (of_eq (successor_rename _ _ t) (pass ha₂))
      (of_eq (successor_rename _ _ t) (pass hb₂)) (of_eq (successor_rename _ _ t) (pass hc₂))
      left₃ right₃
      (.conjI (.conjI hs' (.conjI typedX typedY)) code)
      (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ t) (pass hRun))
  · have code := OriginalQuotationNodeFields.tree_to_constructor hZ₂ 3 trees p₂.w (u n)
      fields p₂.omega hFields q
    have hn := OriginalTreeQuotationProperties.tree_range hZ₂ _ p₂.w (u n) p₂.omega q
    exact atom_of_recursion hZ₂ true R H (.bvar x) (.bvar y) p₂.w p₂.z p₂.f p₂.j p₂.a
      (s A) (s B) (s C) (u n) p₂.z (fields 0) (fields 1) (u Q)
      p₂.omega p₂.scope hn ha₂ hb₂ hc₂ lx ly (.conjI (.conjI tx ty) code) hRun

private theorem read_binary {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (kind : Fin 4) (left right : PureSyntaxQuotation.Fm (fo_bound_context d) [])
    (L M : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (readL : FixedRead R H left L) (readM : FixedRead R H right M) :
    ∀ {m : Nat} {Γ : Source.Context m} (p : FixedFrame k d Γ) (n Q : Fin m),
      Source.Derives Γ (OriginalTreeQuotationSyntax.tree
        (.node (SyntaxLogicalSyntax.binaryTag kind) [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right]) p.w n) →
      Source.Derives Γ (ForcingCodeRecursion.compiled R H p.w p.z p.f p.j p.a n Q) →
      Source.Derives Γ (PureQuotationSyntax.formula (binaryOutput kind R L M) p.w Q) := by
  intro m Γ p n Q quote run
  let out := PureQuotationSyntax.formula (binaryOutput kind R L M) p.w Q
  let trees := [PureSyntaxQuotation.formulaTree left, PureSyntaxQuotation.formulaTree right]
  refine with_fixed_scopes p out ?_
  intro l Δ r hZ carry A B C hA hB hC
  let p₁ := p.map r hZ (fun h => carry h)
  refine with_fields hZ trees p₁.w p₁.omega (out.rename r) ?_
  intro l₂ Δ₂ s hZ₂ move fields hFields
  let p₂ := p₁.map s hZ₂ (fun h => move h)
  let u := s ∘ r
  have all {F : Source.Formula m} (h : Source.Derives Γ F) : Source.Derives Δ₂ (F.rename u) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (carry h))
  have atLeft : Source.Derives Δ₂ (PureQuotationSyntax.formula left p₂.w (fields 0)) := .conjL hFields
  have atRight : Source.Derives Δ₂ (PureQuotationSyntax.formula right p₂.w (fields 1)) := .conjL (.conjR hFields)
  refine with_child_run p₂ R H left (fields 0) atLeft ((out.rename r).rename s) ?_
  intro l₃ Δ₃ t hZ₃ pass X leftRun
  let p₃ := p₂.map t hZ₃ (fun h => pass h)
  have right₃ := of_eq (PureQuotationSyntax.formula_rename right p₂.w (fields 1) t) (pass atRight)
  refine with_child_run p₃ R H right (t (fields 1)) right₃ (((out.rename r).rename s).rename t) ?_
  intro l₄ Δ₄ e hZ₄ lift Y rightRun
  let p₄ := p₃.map e hZ₄ (fun h => lift h)
  let v := e ∘ t
  let g := v ∘ u
  have all₄ {F : Source.Formula m} (h : Source.Derives Γ F) : Source.Derives Δ₄ (F.rename g) :=
    of_eq (by simp only [g, v, SourceAlgebra.rename_comp, Function.comp_def]) (lift (pass (all h)))
  have fields₄ : Source.Derives Δ₄ (OriginalQuotationFieldSyntax.fields trees p₄.w (fun i => v (fields i))) :=
    of_eq (by simp only [OriginalQuotationFieldSyntax.fields_rename]; rfl)
      (lift (pass hFields))
  have root := of_eq (OriginalTreeQuotationSyntax.tree_rename _ p.w n g) (all₄ quote)
  have code := OriginalQuotationNodeFields.tree_to_constructor hZ₄ (SyntaxLogicalSyntax.binaryTag kind) trees p₄.w (g n)
    (fun i => v (fields i)) p₄.omega fields₄ root
  have pairMap : (fun i => v (fields i)) = SyntaxAtomSyntax.two (v (fields 0)) (v (fields 1)) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun h => Fin.elim0 h) j
  have row : Source.Derives Δ₄ (SyntaxLogicalSyntax.binaryCode kind p₄.w (v (fields 0)) (v (fields 1)) (g n)) := by
    rw [SyntaxLogicalSyntax.binaryCode, ← pairMap]
    exact code
  have parent := OriginalTreeQuotationProperties.tree_range hZ₄ _ p₄.w (g n) p₄.omega root
  have hx := of_eq (PureQuotationSyntax.formula_rename left p₃.w (t (fields 0)) e)
    (lift (of_eq (PureQuotationSyntax.formula_rename left p₂.w (fields 0) t) (pass atLeft)))
  have hy := of_eq (PureQuotationSyntax.formula_rename right p₃.w (t (fields 1)) e) (lift right₃)
  have leftRun₄ := of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ e) (lift leftRun)
  have sx : Source.Derives Δ₄ (successor (v (s A)) p₄.a) :=
    of_eq (by simp only [successor_rename]; rfl) (lift (pass (move hA)))
  have sy : Source.Derives Δ₄ (successor (v (s B)) (v (s A))) :=
    of_eq (by simp only [successor_rename]; rfl) (lift (pass (move hB)))
  have sz : Source.Derives Δ₄ (successor (v (s C)) (v (s B))) :=
    of_eq (by simp only [successor_rename]; rfl) (lift (pass (move hC)))
  exact of_eq (by simp only [out, PureQuotationSyntax.formula_rename]; rfl)
    (binary_of_recursion hZ₄ kind R H L M p₄.w p₄.z p₄.f p₄.j p₄.a (v (s A)) (v (s B)) (v (s C))
      (g n) (g Q) (v (fields 0)) (v (fields 1)) (e X) Y p₄.omega parent p₄.scope p₄.width sx sy sz row
      (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ g) (all₄ run))
      leftRun₄ rightRun (readL p₄ _ _ hx leftRun₄) (readM p₄ _ _ hy rightRun))


private theorem read_quantifier {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (universal : Bool) (body : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) [])
    (forced : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2)))
    (readBody : FixedRead R H body forced) :
    FixedRead R H (if universal then .forallE .set body else .existsE .set body)
      (if universal then universalOutput R H forced else existentialOutput R H (existentialChild forced)) := by
  intro m Γ p n Q quote run
  let output := if universal then universalOutput R H forced else existentialOutput R H (existentialChild forced)
  let out := PureQuotationSyntax.formula output p.w Q
  refine with_fixed_scopes p out ?_
  intro l Δ r hZ carry A B C hA hB hC
  let p₁ := p.map r hZ (fun h => carry h)
  refine with_tree hZ (PureSyntaxQuotation.formulaTree body) p₁.w p₁.omega (out.rename r) ?_
  intro l₂ Δ₂ s hZ₂ move x atBody
  let p₂ := p₁.map s hZ₂ (fun h => move h)
  let u := s ∘ r
  have A₂ := of_eq (successor_rename A (r p.a) s) (move hA)
  let child := p₂.next (s A) A₂
  refine with_child_run child R H body x atBody ((out.rename r).rename s) ?_
  intro l₃ Δ₃ t hZ₃ pass X childRun
  let p₃ := p₂.map t hZ₃ (fun h => pass h)
  let child₃ := child.map t hZ₃ (fun h => pass h)
  let g := t ∘ u
  have all {F : Source.Formula m} (h : Source.Derives Γ F) : Source.Derives Δ₃ (F.rename g) :=
    of_eq (by simp only [g, u, SourceAlgebra.rename_comp, Function.comp_def]) (pass (move (carry h)))
  have root := of_eq (PureQuotationSyntax.formula_rename _ p.w n g) (all quote)
  have hn := OriginalTreeQuotationProperties.tree_range hZ₃ _ p₃.w (g n) p₃.omega root
  have b := of_eq (PureQuotationSyntax.formula_rename body p₂.w x t) (pass atBody)
  have hBody := readBody child₃ (t x) X b childRun
  have hRun := of_eq (ForcingCodeRecursion.compiled_rename R H p.w p.z p.f p.j p.a n Q g) (all run)
  have A₃ := of_eq (successor_rename (s A) p₂.a t) (pass A₂)
  have B₃ := of_eq (successor_rename (s B) (s A) t)
    (pass (of_eq (successor_rename B A s) (move hB)))
  have C₃ := of_eq (successor_rename (s C) (s B) t)
    (pass (of_eq (successor_rename C B s) (move hC)))
  have same : (((out.rename r).rename s).rename t) = PureQuotationSyntax.formula output p₃.w (g Q) := by
    simp only [out, PureQuotationSyntax.formula_rename]
    rfl
  apply of_eq same.symm
  cases universal
  · have row := OriginalQuotationNodeFields.tree_to_constructor hZ₃ 10 [PureSyntaxQuotation.formulaTree body]
      p₃.w (g n) (fun _ => t x) p₃.omega (.conjI b (.eqRefl p₃.w)) root
    exact existential_of_recursion hZ₃ R H forced p₃.w p₃.z p₃.f p₃.j p₃.a
      (t (s A)) (t (s B)) (t (s C)) (g n) (g Q) (t x) X p₃.omega hn p₃.scope
      p₃.width A₃ B₃ C₃ row hRun childRun hBody
  · have row := OriginalQuotationNodeFields.tree_to_constructor hZ₃ 9 [PureSyntaxQuotation.formulaTree body]
      p₃.w (g n) (fun _ => t x) p₃.omega (.conjI b (.eqRefl p₃.w)) root
    exact universal_of_recursion hZ₃ R H forced p₃.w p₃.z p₃.f p₃.j p₃.a
      (t (s A)) (t (s B)) (t (s C)) (g n) (g Q) (t x) X p₃.omega hn p₃.scope
      p₃.width A₃ B₃ C₃ row hRun childRun hBody

private theorem read_constant {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (truth : Bool) : FixedRead (d := d) R H
      (if truth then .truth else .falsum) (if truth then .truth else .falsum) := by
  intro m Γ p n Q quote run
  let input : PureSyntaxQuotation.Fm (fo_bound_context d) [] := if truth then .truth else .falsum
  let output : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)) :=
    if truth then .truth else .falsum
  have inputTree : PureSyntaxQuotation.formulaTree input =
      .node (SyntaxAtomSyntax.nullaryTag truth) [] := by cases truth <;> rfl
  have outputTree : PureSyntaxQuotation.formulaTree output =
      PureSyntaxQuotation.formulaTree input := by cases truth <;> rfl
  refine with_fixed_scopes p (PureQuotationSyntax.formula output p.w Q) ?_
  intro l Δ r hZ carry A B C hA hB hC
  let p₁ := p.map r hZ (fun h => carry h)
  have q := of_eq (PureQuotationSyntax.formula_rename input p.w n r) (carry quote)
  have tn := PureQuotationFormulaTyping.formula_type hZ input p₁.w p₁.a p₁.z (r n) p₁.omega
    (by simpa only [fo_bound_context, List.length_replicate] using p₁.scope) p₁.zero q
  have row := OriginalQuotationNodeFields.tree_to_constructor hZ (SyntaxAtomSyntax.nullaryTag truth) []
    p₁.w (r n) Fin.elim0 p₁.omega (.eqRefl p₁.w)
    (of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree p₁.w (r n)) inputTree) q)
  have same := ForcingCodeUnary.nullary hZ truth R H p₁.w p₁.z p₁.f p₁.j p₁.a A B C (r n) (r Q)
    p₁.omega tn hA hB hC row
    (of_eq (ForcingCodeRecursion.compiled_rename R H p.w p.z p.f p.j p.a n Q r) (carry run))
  exact of_eq (PureQuotationSyntax.formula_rename output p.w Q r).symm
    (OriginalQuotationValue.tree_output_subst (PureSyntaxQuotation.formulaTree output) p₁.w (r n) (r Q)
      (eq_symm same) (of_eq (congrArg (fun tree => OriginalTreeQuotationSyntax.tree tree p₁.w (r n))
        outputTree.symm) q))

private theorem read_negation {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (body : PureSyntaxQuotation.Fm (fo_bound_context d) [])
    (compiled : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2)))
    (readBody : FixedRead R H body compiled) : FixedRead R H (.neg body) (negativeOutput R compiled) := by
  intro m Γ p n Q quote run
  let out := PureQuotationSyntax.formula (negativeOutput R compiled) p.w Q
  refine with_fixed_scopes p out ?_
  intro l Δ r hZ carry A B C hA hB hC
  let p₁ := p.map r hZ (fun h => carry h)
  refine with_tree hZ (PureSyntaxQuotation.formulaTree body) p₁.w p₁.omega (out.rename r) ?_
  intro l₂ Δ₂ s hZ₂ move x atBody
  let p₂ := p₁.map s hZ₂ (fun h => move h)
  refine with_child_run p₂ R H body x atBody ((out.rename r).rename s) ?_
  intro l₃ Δ₃ t hZ₃ pass X childRun
  let p₃ := p₂.map t hZ₃ (fun h => pass h)
  let g := t ∘ s ∘ r
  have all {F : Source.Formula m} (h : Source.Derives Γ F) : Source.Derives Δ₃ (F.rename g) :=
    of_eq (by simp only [g, SourceAlgebra.rename_comp, Function.comp_def]) (pass (move (carry h)))
  have root := of_eq (PureQuotationSyntax.formula_rename (.neg body) p.w n g) (all quote)
  have atBody₃ := of_eq (PureQuotationSyntax.formula_rename body p₂.w x t) (pass atBody)
  have row := OriginalQuotationNodeFields.tree_to_constructor hZ₃ 4 [PureSyntaxQuotation.formulaTree body]
    p₃.w (g n) (fun _ => t x) p₃.omega (.conjI atBody₃ (.eqRefl p₃.w)) root
  have hn := OriginalTreeQuotationProperties.tree_range hZ₃ _ p₃.w (g n) p₃.omega root
  have left := of_eq (successor_rename _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (pass (move hA)))
  have mid := of_eq (successor_rename _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (pass (move hB)))
  have right := of_eq (successor_rename _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (pass (move hC)))
  exact of_eq (by simp only [out, PureQuotationSyntax.formula_rename]; rfl)
    (negative_of_recursion hZ₃ R H compiled p₃.w p₃.z p₃.f p₃.j p₃.a (t (s A)) (t (s B)) (t (s C))
      (g n) (g Q) (t x) X p₃.omega hn p₃.scope p₃.width left mid right row
      (of_eq (ForcingCodeRecursion.compiled_rename R H _ _ _ _ _ _ _ g) (all run))
      childRun (readBody p₃ _ _ atBody₃ childRun))

private theorem read_source {k n : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (φ : Source.Formula n) :
    ∀ {d : Nat} (v : Fin n → Variable (fo_bound_context d) SetSort.set),
      FixedRead R H (Syntax.formula (fun i => .bvar (v i)) φ) (sourceOutput R H v φ) := by
  induction φ with
  | bot => exact fun _ => read_constant R H false
  | mem x y => exact fun v => read_atom R H false (v x) (v y)
  | equal x y => exact fun v => read_atom R H true (v x) (v y)
  | imp x y ihL ihR =>
    intro d v
    exact read_binary R H 2 _ _ _ _ (ihL v) (ihR v)
  | conj x y ihL ihR =>
    intro d v
    exact read_binary R H 0 _ _ _ _ (ihL v) (ihR v)
  | disj x y ihL ihR =>
    intro d v
    exact read_binary R H 1 _ _ _ _ (ihL v) (ihR v)
  | all x ih =>
    intro d v
    rw [Syntax.formula, Syntax.lift_bvars, sourceOutput]
    exact read_quantifier (d := d) R H true _ _ (ih (d := d+1) (Translation.lift v))
  | ex x ih =>
    intro d v
    rw [Syntax.formula, Syntax.lift_bvars, sourceOutput]
    exact read_quantifier (d := d) R H false _ _ (ih (d := d+1) (Translation.lift v))

/-- Read the entire output of the original forcing execution on a quoted
source formula. The candidate code is the value in the actual execution. -/
theorem source_of_recursion {k d n m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (v : Fin n → Variable (fo_bound_context d) SetSort.set) (φ : Source.Formula n)
    (w z f j a N Q : Fin m) (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (ha : Source.Derives Γ (SyntaxNumeralSyntax.numeral d a))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula (Syntax.formula (free := []) (fun i => .bvar (v i)) φ) w N))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j a N Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (sourceOutput R H v φ) w Q) :=
  read_source R H φ v ⟨w, z, f, j, a, hZ, hw, hz, hf, hj, ha⟩ N Q quote run


/-- The fixed sentence readout starts at the actual empty bound and free scopes. -/
theorem sentence_of_recursion {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (φ : Source.Sentence) (w z f j N Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula (Translation.sentence φ) w N))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j z N Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (sourceOutput (d := 0) R H Fin.elim0 φ) w Q) :=
  source_of_recursion hZ R H Fin.elim0 φ w z f j z N Q hw hz hf hj hz
    (of_eq (congrArg (fun G => PureQuotationSyntax.formula G w N) (Syntax.old_formula Fin.elim0 φ)).symm quote) run

private def nativeVariable {d : Nat} {sort : SetSort}
    (t : PureSyntaxQuotation.Tm (fo_bound_context d) [] sort) : Variable (fo_bound_context d) SetSort.set := by
  cases sort
  match t with
  | .bvar i => exact i
  | .fvar i => exact nomatch i
  | .app symbol _ => exact nomatch symbol

private theorem nativeVariable_term {d : Nat} (t : PureSyntaxQuotation.Tm (fo_bound_context d) []) :
    (.bvar (nativeVariable t) : PureSyntaxQuotation.Tm (fo_bound_context d) []) = t :=
  match t with
  | .bvar _ => rfl
  | .fvar i => nomatch i
  | .app symbol _ => nomatch symbol

/-- The literal output at a native pure-member formula. In particular,
native truth, negation and biconditional keep their actual compiler cases. -/
def nativeOutput {k : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) :
    ∀ {d : Nat}, PureSyntaxQuotation.Fm (fo_bound_context d) [] →
      PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))
  | _, .falsum => .falsum
  | _, .truth => .truth
  | _, .rel .membership (.cons x (.cons y .nil)) => atom false R (.bvar (nativeVariable x)) (.bvar (nativeVariable y))
  | _, .equal x y => atom true R (.bvar (nativeVariable x)) (.bvar (nativeVariable y))
  | _, .conj x y => .conj (nativeOutput R H x) (nativeOutput R H y)
  | _, .disj x y => disjunctionOutput R (nativeOutput R H x) (nativeOutput R H y)
  | _, .imp x y => implicationOutput R (nativeOutput R H x) (nativeOutput R H y)
  | _, .iff x y => binaryOutput 3 R (nativeOutput R H x) (nativeOutput R H y)
  | _, .neg x => negativeOutput R (nativeOutput R H x)
  | _, .forallE .set x => universalOutput R H (nativeOutput R H x)
  | _, .existsE .set x => existentialOutput R H (existentialChild (nativeOutput R H x))
termination_by _ input => sizeOf input

private theorem read_native {k : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    {d : Nat} (input : PureSyntaxQuotation.Fm (fo_bound_context d) []) :
    FixedRead R H input (nativeOutput R H input) := by
  match input with
  | .falsum =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_constant R H false p n Q quote run
  | .truth =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_constant R H true p n Q quote run
  | .rel .membership (.cons x (.cons y .nil)) =>
    rw [nativeOutput]
    have shape : (.rel .membership (.cons (.bvar (nativeVariable x)) (.cons (.bvar (nativeVariable y)) .nil)) :
        PureSyntaxQuotation.Fm (fo_bound_context d) []) = .rel .membership (.cons x (.cons y .nil)) := by
      rw [nativeVariable_term x, nativeVariable_term y]
    rw [← shape]
    intro m Γ p n Q quote run
    exact read_atom R H false (nativeVariable x) (nativeVariable y) p n Q quote run
  | @FirstOrder.Formula.equal _ _ _ sort x y =>
    cases sort
    rw [nativeOutput]
    have shape : (.equal (.bvar (nativeVariable x)) (.bvar (nativeVariable y)) :
        PureSyntaxQuotation.Fm (fo_bound_context d) []) = .equal x y := by
      rw [nativeVariable_term x, nativeVariable_term y]
    rw [← shape]
    intro m Γ p n Q quote run
    exact read_atom R H true (nativeVariable x) (nativeVariable y) p n Q quote run
  | .conj x y =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_binary R H 0 x y _ _ (read_native R H x) (read_native R H y) p n Q quote run
  | .disj x y =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_binary R H 1 x y _ _ (read_native R H x) (read_native R H y) p n Q quote run
  | .imp x y =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_binary R H 2 x y _ _ (read_native R H x) (read_native R H y) p n Q quote run
  | .iff x y =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_binary R H 3 x y _ _ (read_native R H x) (read_native R H y) p n Q quote run
  | .neg x =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_negation R H x _ (read_native R H x) p n Q quote run
  | .forallE .set x =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_quantifier (d := d) R H true x _ (read_native R H (d := d+1) x) p n Q quote run
  | .existsE .set x =>
    rw [nativeOutput]
    intro m Γ p n Q quote run
    exact read_quantifier (d := d) R H false x _ (read_native R H (d := d+1) x) p n Q quote run
termination_by sizeOf input

/-- Read a closed native sentence at its actual original compiler output. -/
theorem native_sentence_of_recursion {k m : Nat} {Γ : Source.Context m}
    (hZ : ZFContext.Evidence Γ) (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (input : FirstOrder.Sentence ℒ) (w z f j N Q : Fin m)
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hf : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (quote : Source.Derives Γ (PureQuotationSyntax.formula input w N))
    (run : Source.Derives Γ (ForcingCodeRecursion.compiled R H w z f j z N Q)) :
    Source.Derives Γ (PureQuotationSyntax.formula (nativeOutput (d := 0) R H input) w Q) :=
  read_native R H (d := 0) input ⟨w, z, f, j, z, hZ, hw, hz, hf, hj, hz⟩ N Q quote run

section NativeOutputSemantics

private def SameInAllAssignments {b f : PureSyntaxQuotation.Ctx}
    (φ ψ : PureSyntaxQuotation.Fm b f) : Prop :=
  ∀ {M : FirstOrder.Structure.{0,0,0,0} ℒ} (env : FirstOrder.Env M b f),
    φ.satisfies env ↔ ψ.satisfies env

private theorem substitute_same {b f B F : PureSyntaxQuotation.Ctx}
    {φ ψ : PureSyntaxQuotation.Fm b f} (h : SameInAllAssignments φ ψ)
    (bs : NativeSubstitutionSyntax.Mapping b B F) (fs : NativeSubstitutionSyntax.Mapping f B F) :
    SameInAllAssignments (φ.substituteMapped bs fs) (ψ.substituteMapped bs fs) := by
  intro M env
  exact (FirstOrder.Formula.satisfies_substitute env (.map bs fs) φ).trans
    ((h (env.pullback (.map bs fs))).trans
      (FirstOrder.Formula.satisfies_substitute env (.map bs fs) ψ).symm)

private theorem negative_same {k d : Nat} (R : Source.Formula (k+2))
    {φ ψ : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))}
    (h : SameInAllAssignments φ ψ) :
    SameInAllAssignments (negativeOutput R φ) (negativeOutput R ψ) := by
  intro M env
  simp only [negativeOutput, negative, FirstOrder.Formula.satisfies]
  apply forall_congr'
  intro q
  exact imp_congr Iff.rfl (imp_congr Iff.rfl (imp_congr
    (substitute_same h _ _ (env.pushBound q)) Iff.rfl))

private theorem conjunction_same {b f : PureSyntaxQuotation.Ctx} {a b₁ c d : PureSyntaxQuotation.Fm b f}
    (ha : SameInAllAssignments a b₁) (hc : SameInAllAssignments c d) :
    SameInAllAssignments (.conj a c) (.conj b₁ d) :=
  fun env => and_congr (ha env) (hc env)

private theorem existential_same {k d : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    {φ ψ : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2))}
    (h : SameInAllAssignments φ ψ) :
    SameInAllAssignments (existentialOutput R H (existentialChild φ))
      (existentialOutput R H (existentialChild ψ)) := by
  intro M env
  simp only [existentialOutput, FirstOrder.Formula.satisfies]
  apply forall_congr'
  intro q
  refine imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr ?_))
  intro r
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr ?_))
  intro x
  exact and_congr Iff.rfl (substitute_same h _ _ (((env.pushBound q).pushBound r).pushBound x))

private theorem negative_bottom {k d : Nat} (R : Source.Formula (k+2))
    {M : FirstOrder.Structure.{0,0,0,0} ℒ} (env : FirstOrder.Env M (fo_bound_context d) (fo_bound_context (k+2))) :
    (negativeOutput R .falsum).satisfies env := by
  intro _ _ _ h
  exact h

private theorem native_normalization {k : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    {d : Nat} (input : PureSyntaxQuotation.Fm (fo_bound_context d) []) :
    SameInAllAssignments (nativeOutput R H input) (nativeOutput R H (Normalization.formula input)) := by
  match input with
  | .falsum => intro M env; rfl
  | .truth =>
    simp only [Normalization.formula, nativeOutput, implicationOutput]
    intro M env
    constructor
    · intro _ _ _ _ h
      exact h.1
    · exact fun _ => trivial
  | .rel .membership (.cons x (.cons y .nil)) =>
    intro M env; rfl
  | @FirstOrder.Formula.equal _ _ _ sort x y =>
    intro M env; rfl
  | .neg x =>
    simp only [Normalization.formula, nativeOutput, implicationOutput]
    apply negative_same R
    intro M env
    exact (native_normalization R H x env).trans
      ⟨fun h => ⟨h, negative_bottom R env⟩, fun h => h.1⟩
  | .conj x y =>
    simp only [Normalization.formula, nativeOutput]
    intro M env
    exact conjunction_same (native_normalization R H x) (native_normalization R H y) env
  | .disj x y =>
    simp only [Normalization.formula, nativeOutput, disjunctionOutput]
    intro M env
    exact negative_same R (conjunction_same (negative_same R (native_normalization R H x))
      (negative_same R (native_normalization R H y))) env
  | .imp x y =>
    simp only [Normalization.formula, nativeOutput, implicationOutput]
    intro M env
    exact negative_same R (conjunction_same (native_normalization R H x)
      (negative_same R (native_normalization R H y))) env
  | .iff x y =>
    simp only [Normalization.formula, nativeOutput]
    change SameInAllAssignments (.conj (implicationOutput R (nativeOutput R H x) (nativeOutput R H y))
      (implicationOutput R (nativeOutput R H y) (nativeOutput R H x))) _
    have hx : SameInAllAssignments (nativeOutput R H x) (nativeOutput R H (Normalization.formula x)) := by
      intro M env
      exact native_normalization R H x env
    have hy : SameInAllAssignments (nativeOutput R H y) (nativeOutput R H (Normalization.formula y)) := by
      intro M env
      exact native_normalization R H y env
    intro M env
    exact conjunction_same (negative_same R (conjunction_same hx (negative_same R hy)))
      (negative_same R (conjunction_same hy (negative_same R hx))) env
  | .forallE .set x =>
    simp only [Normalization.formula, nativeOutput, universalOutput]
    intro M env
    exact negative_same R (existential_same R H (negative_same R (native_normalization R H (d := d+1) x))) env
  | .existsE .set x =>
    simp only [Normalization.formula, nativeOutput]
    intro M env
    exact existential_same R H (native_normalization R H (d := d+1) x) env
termination_by sizeOf input

private theorem source_as_native {k n : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (phi : Source.Formula n) : ∀ {d : Nat} (v : Fin n → Variable (fo_bound_context d) SetSort.set),
    sourceOutput R H v phi = nativeOutput R H (Syntax.formula (free := []) (fun i => .bvar (v i)) phi) := by
  induction phi with
  | bot => intro d v; simp only [sourceOutput, Syntax.formula, nativeOutput]
  | mem x y => intro d v; simp only [sourceOutput, Syntax.formula, nativeOutput]; rfl
  | equal x y => intro d v; simp only [sourceOutput, Syntax.formula, nativeOutput]; rfl
  | conj x y hx hy | disj x y hx hy | imp x y hx hy =>
    intro d v
    simp only [sourceOutput, Syntax.formula, nativeOutput, ← hx v, ← hy v]
  | all x hx | ex x hx =>
    intro d v
    simp only [sourceOutput, Syntax.formula, Syntax.lift_bvars, nativeOutput, ← hx (d := d+1) (Translation.lift v)]

/-- The literal compiler output and the output on the reverse-translated sentence
agree in every model and at every assignment of the actual free slots. -/
theorem native_output_realizes_reverse {k : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (φ : FirstOrder.Sentence ℒ) {M : FirstOrder.Structure.{0,0,0,0} ℒ}
    (env : FirstOrder.Env M [] (fo_bound_context (k+2))) :
    (nativeOutput (d := 0) R H φ).satisfies env ↔ (sourceOutput (d := 0) R H Fin.elim0 (Reverse.sentence φ)).satisfies env := by
  rw [source_as_native]
  have h : Syntax.formula (fun i : Fin 0 => .bvar ((Fin.elim0 : Fin 0 → Variable [] SetSort.set) i))
      (Reverse.sentence φ) = Normalization.formula φ :=
    Reverse.native_roundtrip Reverse.empty Reverse.empty _ (fun i => nomatch i) (fun i => nomatch i) φ
  rw [h]
  exact native_normalization R H (d := 0) φ env

end NativeOutputSemantics

section SourceCorrespondence

open ForcingFormula (Basic basic)
open ReplacementPredicates (paramsUp)
open NativeSubstitutionSyntax (Mapping)

private def slots {k m : Nat} (ρ : Fin k → Fin m) (P p : Fin m) : Fin (k+2) → Fin m :=
  Fin.lastCases p (Fin.lastCases P ρ)

private theorem atom_after_substitution {k d m : Nat} {b f : PureSyntaxQuotation.Ctx}
    (equality : Bool) (R : Source.Formula (k+2))
    (x y : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)))
    (env : Fin m → PureSyntaxQuotation.Tm b f) (ρ : Fin k → Fin m) (P p X Y : Fin m)
    (bs : Mapping (fo_bound_context d) b f) (fs : Mapping (fo_bound_context (k+2)) b f)
    (hx : x.substituteMapped bs fs = env X) (hy : y.substituteMapped bs fs = env Y)
    (hf : ∀ i, fs (fo_bound_variable i) = env (slots ρ P p i)) :
    (atom equality R x y).substituteMapped bs fs =
      Syntax.formula env (ForcingAtomicRelations.forces equality R ρ P X Y p) := by
  let r : Fin (k+4) → Fin m := Fin.lastCases Y (Fin.lastCases X (slots ρ P p))
  let ts : Fin (k+4) → PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) :=
    Fin.lastCases y (Fin.lastCases x (fun j => .fvar (fo_bound_variable j)))
  rw [atom_as_source, Syntax.substitute]
  have assignment : (fun i => (ts i).substituteMapped bs fs) =
      (fun i => env (r i)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [r, ts, Fin.lastCases_last] using hy
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [r, ts, Fin.lastCases_last, Fin.lastCases_castSucc] using hx
      · simp only [r, ts, Fin.lastCases_castSucc, Term.substituteMapped, hf]
  rw [assignment, ← Syntax.rename]
  congr 1
  simp only [ForcingAtomicCode.sourceTemplate, ForcingAtomicDenseTemplate.forces_rename, r,
    slots, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem guard_after_substitution {k d m : Nat} {b f : PureSyntaxQuotation.Ctx}
    (order : Bool) (R : Source.Formula (k+2))
    (x : PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)))
    (env : Fin m → PureSyntaxQuotation.Tm b f) (ρ : Fin k → Fin m) (P p X : Fin m)
    (bs : Mapping (fo_bound_context d) b f) (fs : Mapping (fo_bound_context (k+2)) b f)
    (hx : x.substituteMapped bs fs = env X)
    (hf : ∀ i, fs (fo_bound_variable i) = env (slots ρ P p i)) :
    (guard order R x).substituteMapped bs fs =
      Syntax.formula env (if order then ReplacementPredicates.rel R ρ X p else Source.Formula.mem X P) := by
  let r : Fin (k+3) → Fin m := Fin.lastCases X (slots ρ P p)
  let ts : Fin (k+3) → PureSyntaxQuotation.Tm (fo_bound_context d) (fo_bound_context (k+2)) :=
    Fin.lastCases x (fun j => .fvar (fo_bound_variable j))
  rw [guard_as_source, Syntax.substitute]
  have assignment : (fun i => (ts i).substituteMapped bs fs) =
      (fun i => env (r i)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [r, ts, Fin.lastCases_last] using hx
    · simp only [r, ts, Fin.lastCases_castSucc, Term.substituteMapped, hf]
  rw [assignment, ← Syntax.rename]
  cases order <;> simp only [ForcingGuardCode.sourceTemplate, Bool.false_eq_true, ↓reduceIte, Source.Formula.rename,
    ReplacementPredicates.rel_rename, r, slots, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem weaken_slots {k m : Nat} {b f : PureSyntaxQuotation.Ctx}
    (env : Fin m → PureSyntaxQuotation.Tm b f) (ρ : Fin k → Fin m) (P p : Fin m)
    (fs : Mapping (fo_bound_context (k+2)) b f)
    (hf : ∀ i, fs (fo_bound_variable i) = env (slots ρ P p i)) (i : Fin (k+2)) :
    VariableSubstitution.weakenBound SetSort.set fs (fo_bound_variable i) =
      Syntax.lift env (slots (paramsUp ρ) P.castSucc p.castSucc i) := by
  have slot : slots (paramsUp ρ) P.castSucc p.castSucc i = (slots ρ P p i).castSucc := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [slots, Fin.lastCases_last]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp only [slots, Fin.lastCases_castSucc, Fin.lastCases_last]
  simp only [VariableSubstitution.weakenBound, hf, slot, Syntax.lift, Fin.lastCases_castSucc]

private def Matches {k d n : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (v : Fin n → Variable (fo_bound_context d) SetSort.set)
    (out : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))) (phi : Basic n) : Prop :=
  ∀ {m : Nat} {b f : PureSyntaxQuotation.Ctx} (env : Fin m → PureSyntaxQuotation.Tm b f)
    (ρ : Fin k → Fin m) (names : Fin n → Fin m) (P p : Fin m)
    (bs : Mapping (fo_bound_context d) b f) (fs : Mapping (fo_bound_context (k+2)) b f),
    (∀ i, bs (v i) = env (names i)) →
    (∀ i, fs (fo_bound_variable i) = env (slots ρ P p i)) →
    out.substituteMapped bs fs = Syntax.formula env (basic R H ρ names P p phi)

private theorem matches_atom {k d n : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (v : Fin n → Variable (fo_bound_context d) SetSort.set) (x y : Fin n) (equality : Bool) :
    Matches R H v (atom equality R (.bvar (v x)) (.bvar (v y))) (if equality then .equal x y else .mem x y) := by
  intro m b f env ρ names P p bs fs hb hf
  have h := atom_after_substitution equality R (.bvar (v x)) (.bvar (v y)) env ρ P p (names x) (names y)
    bs fs (hb x) (hb y) hf
  cases equality <;> exact h

private theorem matches_conj {k d n : Nat} {R : Source.Formula (k+2)} {H : Source.Formula (k+1)}
    {v : Fin n → Variable (fo_bound_context d) SetSort.set}
    {X Y : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))} {x y : Basic n}
    (left : Matches R H v X x) (right : Matches R H v Y y) : Matches R H v (.conj X Y) (.conj x y) := by
  intro m b f env ρ names P p bs fs hb hf
  change FirstOrder.Formula.conj (X.substituteMapped bs fs) (Y.substituteMapped bs fs) = _
  rw [left env ρ names P p bs fs hb hf, right env ρ names P p bs fs hb hf] <;> rfl


private theorem overwrite_slot {k m : Nat} {b f : PureSyntaxQuotation.Ctx}
    (env : Fin m → PureSyntaxQuotation.Tm b f) (ρ : Fin k → Fin m) (P old next : Fin m)
    (fs : Mapping (fo_bound_context (k+2)) b f)
    (hf : ∀ i, fs (fo_bound_variable i) = env (slots ρ P old i)) (i : Fin (k+2)) :
    (if i.val = k+1 then env next else fs (fo_bound_variable i)) = env (slots ρ P next i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.val_last, slots, Fin.lastCases_last, ↓reduceIte]
  · have ne : j.val ≠ k+1 := Nat.ne_of_lt j.isLt
    simp only [Fin.val_castSucc, ne, ↓reduceIte, hf, slots, Fin.lastCases_castSucc]

private theorem newest_value {m : Nat} {b f : PureSyntaxQuotation.Ctx}
    (env : Fin m → PureSyntaxQuotation.Tm b f) :
    Syntax.lift env (Fin.last m) = .bvar .here := by
  simp only [Syntax.lift, Fin.lastCases_last]

private theorem lifted_value {m : Nat} {b f : PureSyntaxQuotation.Ctx}
    (env : Fin m → PureSyntaxQuotation.Tm b f) (i : Fin m) :
    Syntax.lift env i.castSucc = (env i).weakenBound SetSort.set := by
  simp only [Syntax.lift, Fin.lastCases_castSucc]

private theorem rebind_terms {k d m : Nat} {b f : PureSyntaxQuotation.Ctx}
    (env : Fin m → PureSyntaxQuotation.Tm b f) (ρ : Fin k → Fin m) (P p : Fin m)
    (fs : Mapping (fo_bound_context (k+2)) b f)
    (ls : Mapping (fo_bound_context (d+1)) (SetSort.set :: b) f)
    (head : ls (Variable.here : Variable (fo_bound_context (d+1)) SetSort.set) = .bvar .here)
    (hf : ∀ i, fs (fo_bound_variable i) = env (slots ρ P p i)) (i : Fin (k+2)) :
    (selectCondition d k (fo_bound_variable i)).substituteMapped ls
      (VariableSubstitution.weakenBound SetSort.set fs) =
        Syntax.lift env (slots (paramsUp ρ) P.castSucc (Fin.last m) i) := by
  by_cases same : i.val = k+1
  · have h := overwrite_slot (Syntax.lift env) (paramsUp ρ) P.castSucc p.castSucc (Fin.last m)
      (VariableSubstitution.weakenBound SetSort.set fs) (weaken_slots env ρ P p fs hf) i
    simpa only [selectCondition, native_index, same, ↓reduceIte, Term.substituteMapped, head, newest_value] using h
  · have h := overwrite_slot (Syntax.lift env) (paramsUp ρ) P.castSucc p.castSucc (Fin.last m)
      (VariableSubstitution.weakenBound SetSort.set fs) (weaken_slots env ρ P p fs hf) i
    simpa only [selectCondition, native_index, same, ↓reduceIte, Term.substituteMapped] using h

private theorem matches_neg {k d n : Nat} {R : Source.Formula (k+2)} {H : Source.Formula (k+1)}
    {v : Fin n → Variable (fo_bound_context d) SetSort.set}
    {F : PureSyntaxQuotation.Fm (fo_bound_context d) (fo_bound_context (k+2))} {phi : Basic n}
    (h : Matches R H v F phi) : Matches R H v (negativeOutput R F) (.neg phi) := by
  intro m b f env ρ names P p bs fs hb hf
  let bs' : Mapping (SetSort.set :: fo_bound_context d) (SetSort.set :: b) f :=
    @VariableSubstitution.liftBound ℒ _ _ _ SetSort.set bs
  let fs' : Mapping (fo_bound_context (k+2)) (SetSort.set :: b) f :=
    fun {_} i => VariableSubstitution.weakenBound SetSort.set fs i
  have free := weaken_slots env ρ P p fs hf
  have head : (headTerm (b := fo_bound_context d) (f := fo_bound_context (k+2))).substituteMapped bs' fs' =
      Syntax.lift env (Fin.last m) := (newest_value env).symm
  have member := guard_after_substitution (d := d+1) false R headTerm (Syntax.lift env) (paramsUp ρ) P.castSucc p.castSucc
    (Fin.last m) bs' fs' head free
  have order := guard_after_substitution (d := d+1) true R headTerm (Syntax.lift env) (paramsUp ρ) P.castSucc p.castSucc
    (Fin.last m) bs' fs' head free
  have child : (rebind F).substituteMapped bs' fs' =
      Syntax.formula (Syntax.lift env) (basic R H (paramsUp ρ) (paramsUp names) P.castSucc (Fin.last m) phi) := by
    rw [rebind, FirstOrder.Formula.substituteMapped_comp]
    apply h (Syntax.lift env) (paramsUp ρ) (paramsUp names) P.castSucc (Fin.last m)
    · intro i
      simp only [liftBounds, Term.substituteMapped, bs', VariableSubstitution.liftBound, hb, paramsUp, lifted_value]
    · exact rebind_terms (d := d) env ρ P p fs bs' rfl hf
  simp only [negativeOutput, negative, FirstOrder.Formula.substituteMapped, basic, Syntax.formula, Source.Formula.neg]
  rw [member, order, child] <;> rfl


private theorem matches_exists {k d n : Nat} {R : Source.Formula (k+2)} {H : Source.Formula (k+1)}
    {v : Fin n → Variable (fo_bound_context d) SetSort.set}
    {F : PureSyntaxQuotation.Fm (fo_bound_context (d+1)) (fo_bound_context (k+2))} {phi : Basic (n+1)}
    (h : Matches R H (d := d+1) (Translation.lift v) F phi) :
    Matches R H v (existentialOutput R H (existentialChild F)) (.ex phi) := by
  intro m b f env ρ names P p bs fs hb hf
  let bs₁ : Mapping (SetSort.set :: fo_bound_context d) (SetSort.set :: b) f :=
    @VariableSubstitution.liftBound ℒ _ _ _ SetSort.set bs
  let bs₂ : Mapping (SetSort.set :: SetSort.set :: fo_bound_context d) (SetSort.set :: SetSort.set :: b) f :=
    @VariableSubstitution.liftBound ℒ _ _ _ SetSort.set bs₁
  let bs₃ : Mapping (SetSort.set :: SetSort.set :: SetSort.set :: fo_bound_context d)
      (SetSort.set :: SetSort.set :: SetSort.set :: b) f :=
    @VariableSubstitution.liftBound ℒ _ _ _ SetSort.set bs₂
  let fs₁ : Mapping (fo_bound_context (k+2)) (SetSort.set :: b) f :=
    fun {_} i => VariableSubstitution.weakenBound SetSort.set fs i
  let fs₂ : Mapping (fo_bound_context (k+2)) (SetSort.set :: SetSort.set :: b) f :=
    fun {_} i => VariableSubstitution.weakenBound SetSort.set fs₁ i
  let fs₃ : Mapping (fo_bound_context (k+2)) (SetSort.set :: SetSort.set :: SetSort.set :: b) f :=
    fun {_} i => VariableSubstitution.weakenBound SetSort.set fs₂ i
  let e₁ := Syntax.lift env
  let e₂ := Syntax.lift e₁
  let e₃ := Syntax.lift e₂
  let q := Fin.last m
  let r := Fin.last (m+1)
  let x := Fin.last (m+2)
  have f₁ := weaken_slots env ρ P p fs hf
  have f₂ := weaken_slots e₁ (paramsUp ρ) P.castSucc p.castSucc fs₁ f₁
  have f₃ := weaken_slots e₂ (paramsUp (paramsUp ρ)) P.castSucc.castSucc p.castSucc.castSucc fs₂ f₂
  have head₁ : (headTerm (b := fo_bound_context d) (f := fo_bound_context (k+2))).substituteMapped bs₁ fs₁ = e₁ q :=
    (newest_value env).symm
  have head₂ : (headTerm (b := fo_bound_context (d+1)) (f := fo_bound_context (k+2))).substituteMapped bs₂ fs₂ = e₂ r :=
    (newest_value e₁).symm
  have head₃ : (headTerm (b := fo_bound_context (d+2)) (f := fo_bound_context (k+2))).substituteMapped bs₃ fs₃ = e₃ x :=
    (newest_value e₂).symm
  have qMem := guard_after_substitution (d := d+1) false R headTerm e₁ (paramsUp ρ) P.castSucc p.castSucc q bs₁ fs₁ head₁ f₁
  have qOrder := guard_after_substitution (d := d+1) true R headTerm e₁ (paramsUp ρ) P.castSucc p.castSucc q bs₁ fs₁ head₁ f₁
  have rMem := guard_after_substitution (d := d+2) false R headTerm e₂ (paramsUp (paramsUp ρ))
    P.castSucc.castSucc p.castSucc.castSucc r bs₂ fs₂ head₂ f₂
  have rOrder : (innerOrder (d := d) R).substituteMapped bs₂ fs₂ =
      Syntax.formula e₂ (ReplacementPredicates.rel R (paramsUp (paramsUp ρ)) r q.castSucc) := by
    unfold innerOrder rebind
    rw [FirstOrder.Formula.substituteMapped_comp]
    let t : Mapping (fo_bound_context (d+1)) (SetSort.set :: SetSort.set :: b) f :=
      fun {_} i => (liftBounds (d+1) (k+2) i).substituteMapped bs₂ fs₂
    let u : Mapping (fo_bound_context (k+2)) (SetSort.set :: SetSort.set :: b) f :=
      fun {_} i => (selectCondition (d+1) k i).substituteMapped bs₂ fs₂
    have bound : (headTerm (b := fo_bound_context d) (f := fo_bound_context (k+2))).substituteMapped t u =
        e₂ q.castSucc := by
      simp only [e₂, q, lifted_value, e₁, newest_value]
      rfl
    have guardQuote := guard_after_substitution (d := d+1) true (ForcingExistGuardsCode.reverseOrder R) headTerm e₂
      (paramsUp (paramsUp ρ)) P.castSucc.castSucc r q.castSucc t u bound
      (rebind_terms (d := d+1) e₁ (paramsUp ρ) P.castSucc p.castSucc fs₁ bs₂ rfl f₁)
    exact guardQuote.trans (congrArg (Syntax.formula e₂)
      (ForcingExistGuardsCode.reverse_relation R (paramsUp (paramsUp ρ)) q.castSucc r))
  let up : Fin m → Fin (m+3) := fun i => i.castSucc.castSucc.castSucc
  have dom : (guard (d := d+3) true (ForcingExistGuardsCode.domainOrder H) headTerm).substituteMapped bs₃ fs₃ =
      Syntax.formula e₃ (MinimalPredicates.pred H (fun i => up (ρ i)) x) := by
    have quote := guard_after_substitution (d := d+3) true (ForcingExistGuardsCode.domainOrder H) headTerm e₃
      (fun i => up (ρ i)) (up P) (up p) x bs₃ fs₃ head₃ f₃
    exact quote.trans (congrArg (Syntax.formula e₃)
      (ForcingExistGuardsCode.domain_relation H (fun i => up (ρ i)) x (up p)))
  have child : (existentialChild F).substituteMapped bs₃ fs₃ =
      Syntax.formula e₃ (basic R H (fun i => up (ρ i))
        (Fin.lastCases x (fun i => up (names i))) (up P) r.castSucc phi) := by
    unfold existentialChild
    rw [FirstOrder.Formula.substituteMapped_comp]
    apply h e₃ (fun i => up (ρ i)) (Fin.lastCases x (fun i => up (names i))) (up P) r.castSucc
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Translation.lift, Fin.lastCases_last]
        change (.bvar .here : PureSyntaxQuotation.Tm (SetSort.set :: SetSort.set :: SetSort.set :: b) f) = e₃ x
        exact (newest_value e₂).symm
      · simp only [Translation.lift, Fin.lastCases_castSucc]
        change (((bs (v j)).weakenBound SetSort.set).weakenBound SetSort.set).weakenBound SetSort.set = e₃ (up (names j))
        simp only [hb, up, e₃, e₂, e₁, lifted_value]
    · intro i
      have hr : e₃ r.castSucc = .bvar (.there .here) := by
        simp only [e₃, e₂, r, lifted_value, newest_value, Term.weakenBound_bvar]
      have quote := overwrite_slot e₃ (fun i => up (ρ i)) (up P) (up p) r.castSucc fs₃ f₃ i
      by_cases same : i.val = k+1
      · simpa only [existentialFree, native_index, same, ↓reduceIte, Term.substituteMapped, bs₃, bs₂,
          VariableSubstitution.liftBound, Term.weakenBound_bvar, hr] using quote
      · simpa only [existentialFree, native_index, same, ↓reduceIte, Term.substituteMapped] using quote
  simp only [existentialOutput, FirstOrder.Formula.substituteMapped, basic, Syntax.formula]
  rw [qMem, qOrder, rMem, rOrder, dom, child] <;> rfl

private theorem source_matches {k n : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (phi : Source.Formula n) : ∀ {d : Nat} (v : Fin n → Variable (fo_bound_context d) SetSort.set),
    Matches R H v (sourceOutput R H v phi) (ForcingFormula.toBasic phi) := by
  induction phi with
  | bot =>
    intro d v m b f env ρ names P p bs fs hb hf
    rfl
  | mem x y => exact fun v => matches_atom R H v x y false
  | equal x y => exact fun v => matches_atom R H v x y true
  | conj a b ha hb =>
    intro d v
    exact matches_conj (ha v) (hb v)
  | imp a b ha hb =>
    intro d v
    exact matches_neg (matches_conj (ha v) (matches_neg (hb v)))
  | disj a b ha hb =>
    intro d v
    exact matches_neg (matches_conj (matches_neg (ha v)) (matches_neg (hb v)))
  | all a ha =>
    intro d v
    exact matches_neg (matches_exists (matches_neg (ha (d := d+1) (Translation.lift v))))
  | ex a ha =>
    intro d v
    exact matches_exists (ha (d := d+1) (Translation.lift v))

/-- Compare the two formulas at the actual free carrier and condition slots.
The source formula and the two interpretation predicates remain opaque. -/
theorem sentence_output_as_source {k : Nat} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (phi : Source.Sentence) :
    sourceOutput (d := 0) R H Fin.elim0 phi =
      Syntax.formula (fun i => .fvar (fo_bound_variable i))
        (ForcingFormula.formula R H (fun i => i.castSucc.castSucc) Fin.elim0
          (Fin.last k).castSucc (Fin.last (k+1)) phi) := by
  let v : Fin 0 → Variable (fo_bound_context 0) SetSort.set := Fin.elim0
  let env : Fin (k+2) → PureSyntaxQuotation.Tm [] (fo_bound_context (k+2)) := fun i => .fvar (fo_bound_variable i)
  have same : slots (fun i : Fin k => i.castSucc.castSucc) (Fin.last k).castSucc (Fin.last (k+1)) = id := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [slots, Fin.lastCases_last, id_eq]
    · refine Fin.lastCases ?_ (fun j => ?_) j <;>
        simp only [slots, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have proof := source_matches R H phi v env (fun i => i.castSucc.castSucc) Fin.elim0
    (Fin.last k).castSucc (Fin.last (k+1)) VariableSubstitution.boundId VariableSubstitution.freeId
    (fun i => Fin.elim0 i) (by intro i; simp only [same, id_eq, env, VariableSubstitution.freeId])
  simpa only [FirstOrder.Formula.substituteMapped_id, ForcingFormula.formula, env, v] using proof

end SourceCorrespondence

end PPAC.Migration.ForcingCompilerQuotation
