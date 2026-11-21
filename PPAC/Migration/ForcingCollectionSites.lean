import PPAC.Migration.ForcingCollectionAssignment
import PPAC.Migration.Internal.SyntaxRenameLogicalKnown
import PPAC.Migration.Internal.SyntaxMapLiftParameters

namespace PPAC.Migration.ForcingCollectionSites
open Internal Source SourceLogic SourceAlgebra OmegaSyntax HornBinderSyntax
open NativeProofQuotation (eliminate_objects)
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxRenameJudgmentSyntax (renamed renamed_rename)
open SyntaxLogicalSyntax (singleCode singleCode_rename)
set_option autoImplicit false
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- Recover both actual site maps and their action on the same native witness
matrix. The Separation site carries this action under its existential. -/
def fields {m : Nat} (w z count witness sep coll : Fin m) (gs : Fin 4 → Fin m) (v : Fin 7 → Fin m) : Formula m :=
  (SchemaIndexRenameSystem.system 2 w count z gs (v 0) (v 1) (v 2)).conj
    ((singleCode 10 w (v 3) sep).conj
      ((renamed w (v 1) (v 2) (gs 1) z (gs 3) z witness (v 3)).conj
        ((SchemaIndexRenameSystem.system 1 w count z gs (v 4) (v 5) (v 6)).conj
          (renamed w (v 5) (v 6) (gs 1) z (gs 2) z witness coll))))

theorem fields_rename {m l : Nat} (w z count witness sep coll : Fin m) (gs : Fin 4 → Fin m)
    (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (fields w z count witness sep coll gs v).rename r = fields (r w) (r z) (r count) (r witness) (r sep)
      (r coll) (r ∘ gs) (r ∘ v) := by
  simp only [fields, Formula.rename, SchemaIndexRenameSystem.system_rename, singleCode_rename,
    SyntaxRenameRecursiveSyntax.advanced_rename, renamed_rename, Function.comp_def]

def projections {m : Nat} (w z count witness sep coll : Fin m) (gs : Fin 4 → Fin m) : Formula m :=
  existsMany 7 (fields (old 7 w) (old 7 z) (old 7 count) (old 7 witness) (old 7 sep) (old 7 coll)
    (old 7 ∘ gs) (slot 7))

theorem projections_rename {m l : Nat} (w z count witness sep coll : Fin m) (gs : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (projections w z count witness sep coll gs).rename r =
      projections (r w) (r z) (r count) (r witness) (r sep) (r coll) (r ∘ gs) := by
  simp only [projections, existsMany_rename, fields_rename, Function.comp_def, lift_old, lift_slot]

private theorem at_native_site {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (site : Fin 3)
    (w z count raw native matrix : Fin m) (gs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w))
    (body : Derives Γ (ProjectCompilerCodeSyntax.compiled w raw (SchemaIndexSyntax.sourceScope site gs) native))
    (row : Derives Γ (SchemaAxiomCompilation.compiledMatrix site w count z raw matrix gs))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g B F : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SchemaIndexRenameSystem.system site (r w) (r count) (r z) (r ∘ gs) g B F) →
      Derives Δ (renamed (r w) B F (r (SchemaIndexSyntax.sourceScope site gs)) (r z)
        (r (SchemaIndexSyntax.targetScope site gs)) (r z) (r native) (r matrix)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine ForcingSchemaSeparation.with_source_matrix_at_site zf site w count z raw matrix gs hw row out ?_
  intro l Δ r other g B F zf₁ lift coded sys rename _
  have same := ProjectCompilerUnique.unique_outputs zf₁ _ _ _ other (r native)
    (of_eq (omega_rename _ r) (lift hw)) coded (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (lift body))
  exact use r g B F zf₁ lift sys (SyntaxRenameJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ same rename)


/-- Pull an actual second-site query back to the original witness relation. The
projected column keeps the correspondence with the full table of the V-equation. -/
theorem with_witness_query {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (direct : ForcingCollectionAssignment.DirectQuery) (w z count raw native second T S b Q : Fin m)
    (gs : Fin 4 → Fin m) (hw : Derives Γ (omega w))
    (compiled : Derives Γ (ProjectCompilerCodeSyntax.compiled w raw (gs 1) native))
    (row : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count z raw second gs))
    (actual : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w T S (gs 3) z z b second Q))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SchemaIndexSyntax.graph 2 (r w) (r count) (r ∘ gs) g) →
      ∀ col : ForcingSchemaSeparation.Column Δ (r w) (r (gs 1)) (r (gs 3)) (r z) (r b) g (r T),
      Derives Δ (SyntaxMixedFormulaJudgmentSyntax.substituted (r w) col.direct (r S) (r (gs 1))
        (r z) (r z) (r b) (r native) (r Q)) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine at_native_site zf 2 w z count raw native second gs hw compiled row out ?_
  intro l Δ r g B F zf₁ lift sys ren
  refine eliminate_objects zf₁ 1 (fun s v => (SyntaxMapCodeSyntax.encoded (s (r w)) (v 0)
    (s (r z)) (s (r z)) (s F)).conj (SyntaxRenameTermIdentity.diagonal (v 0)))
    (.conjL (.conjR sys)) (out.rename r) ?_
  intro k Ξ s f zf₂ up ident
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (up (lift p))
  have sy := of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ s) (up sys)
  have atQ := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (pass actual)
  have terms := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atQ))
  have bm := Derives.conjR (.conjL sy)
  apply of_eq (rename_comp out r s).symm
  refine ForcingSchemaSeparation.with_projected_column zf₂ (e w) (e (gs 1)) (e (gs 3)) (e z)
    (e b) (s g) (e T) (of_eq (omega_rename _ e) (pass hw)) (.conjR bm) terms (out.rename e) ?_
  intro j Ω t xs top assigned graph zf₃ move data
  let u := t ∘ e
  have keep {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P e t) (move (pass p))
  let col : ForcingSchemaSeparation.Column Ω (u w) (u (gs 1)) (u (gs 3)) (u z) (u b) (t (s g)) (u T) :=
    ⟨xs, top, assigned, graph, data⟩
  have orig := of_eq (renamed_rename _ _ _ _ _ _ _ _ _ (t ∘ s))
    (of_eq (rename_comp _ s t) (move (up ren)))
  have q := direct zf₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ col (of_eq (omega_rename _ u) (keep hw))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (move bm))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (move (.conjL ident)))
    (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ t) (move (.conjR ident))) orig
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename _ _ _ _ _ _ _ _ _ u) (keep actual))
  exact of_eq (rename_comp out e t).symm (use u (t (s g)) zf₃ keep
    (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ t) (move (.conjR (.conjL (.conjL sy))))) col q)

/-- The Separation embedding already shifts the parameters twice and keeps
the index. Lifting it through the witness binder gives exactly site 2. -/
private theorem site_two_of_lift {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w count g wide : Fin m) (gs : Fin 4 → Fin m)
    (graph : Derives Γ (SchemaIndexSyntax.graph 0 w count gs g))
    (next : Derives Γ (SyntaxIndexLiftSyntax.lifted w g (gs 0) (gs 2) (gs 1) (gs 3) wide)) :
    Derives Γ (SchemaIndexSyntax.graph 2 w count gs wide) := by
  let out := SchemaIndexSyntax.graph 2 w count gs wide
  refine eliminate_objects zf 2 (fun r h => SchemaIndexSyntax.matrix 0 (r w) (r count) (r ∘ gs) (r g) h)
    graph out ?_
  intro l Δ r h zf₁ move row
  apply of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ r).symm
  apply SchemaIndexSyntax.intro_graph 2 (r w) (r count) (r ∘ gs) (r wide) (h 0) (r g)
  exact .conjI (.conjL row) (.conjI (.conjR (.conjR row))
    (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ r) (move next)))

private theorem under_witness {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z count g B F raw child : Fin m) (gs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (site : Derives Γ (SchemaIndexRenameSystem.system 0 w count z gs g B F))
    (body : Derives Γ (SyntaxRenameRecursiveSyntax.advanced w raw B F (gs 0) z (gs 2) z child))
    (out : Formula m) (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (graph code : Fin l),
      ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SchemaIndexRenameSystem.system 2 (r w) (r count) (r z) (r ∘ gs) graph code (r F)) →
      Derives Δ (renamed (r w) code (r F) (r (gs 1)) (r z) (r (gs 3)) (r z) (r raw) (r child)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects zf 3 (fun r v => (SyntaxMapLiftSyntax.codedLift (r w) (r (gs 0)) (r (gs 2))
    (r B) (v 0) (v 1) (v 2)).conj
    (renamed (r w) (v 2) (r F) (v 0) (r z) (v 1) (r z) (r raw) (r child))) body out ?_
  intro l Δ r v zf₁ move lifted
  have sys := of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ r) (move site)
  have chain := Derives.conjL (.conjL (.conjL sys))
  have ext := (ZFContext.arithmetic zf₁).base.extensionality
  have succs := SyntaxMapLiftParameters.successors _ _ _ _ _ _ _ (.conjL lifted)
  have ea := OmegaUniversal.successor_unique _ _ _ ext (.conjL succs) (.conjL (.conjR chain))
  have ec := OmegaUniversal.successor_unique _ _ _ ext (.conjR succs) (.conjR (.conjR (.conjR chain)))
  have liftCode := SyntaxMapLiftParameters.subst_v _ _ _ _ _ _ _ _ ec
    (SyntaxMapLiftParameters.subst_u _ _ _ _ _ _ _ _ ea (.conjL lifted))
  have placed := SyntaxRenameJudgmentSubst.subst_c _ _ _ _ _ _ _ _ _ _ ec
    (SyntaxRenameJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ ea (.conjR lifted))
  have atG := SyntaxMapLift.at_source zf₁ _ _ _ _ _ _ _ _ (.conjR (.conjL sys)) liftCode
  refine eliminate_objects zf₁ 1 (fun s h =>
    (SyntaxIndexLiftSyntax.lifted (s (r w)) (s (r g)) (s (r (gs 0))) (s (r (gs 2)))
      (s (r (gs 1))) (s (r (gs 3))) (h 0)).conj
    (SyntaxMapCodeSyntax.encoded (s (r w)) (h 0) (s (r (gs 1))) (s (r (gs 3))) (s (v 2))))
    atG (out.rename r) ?_
  intro k Ξ s h zf₂ up maps
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (up (move p))
  have sy := of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ e) (pass site)
  have site₂ := site_two_of_lift zf₂ (e w) (e count) (e g) (h 0) (e ∘ gs)
    (.conjR (.conjL (.conjL sy))) (.conjL maps)
  have identity := Derives.conjL (.conjR sy)
  have system₂ : Derives Ξ (SchemaIndexRenameSystem.system 2 (e w) (e count) (e z) (e ∘ gs)
      (h 0) (s (v 2)) (e F)) := .conjI (.conjI (.conjI (.conjL (.conjL (.conjL sy))) site₂) (.conjR maps))
        (.conjI identity (SchemaIndexRenameSystem.law_proved zf₂ 2 (e w) (e ∘ gs) (h 0) (s (v 2)) (e F) (e z)
          (of_eq (omega_rename _ e) (pass hw)) (.conjR maps) identity))
  exact of_eq (rename_comp out r s).symm (use e (h 0) (s (v 2)) zf₂ pass system₂
    (of_eq (renamed_rename _ _ _ _ _ _ _ _ _ s) (up placed)))

theorem derive {m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z count valid witness validRaw witnessRaw sep coll : Fin m) (gs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (bind : Derives Γ (singleCode 10 w witness valid))
    (vb : Derives Γ (ProjectCompilerCodeSyntax.compiled w validRaw (gs 0) valid))
    (wb : Derives Γ (ProjectCompilerCodeSyntax.compiled w witnessRaw (gs 1) witness))
    (sr : Derives Γ (SchemaAxiomCompilation.compiledMatrix 0 w count z validRaw sep gs))
    (cr : Derives Γ (SchemaAxiomCompilation.compiledMatrix 1 w count z witnessRaw coll gs)) :
    Derives Γ (projections w z count witness sep coll gs) := by
  let out := projections w z count witness sep coll gs
  refine at_native_site zf 0 w z count validRaw valid sep gs hw vb sr out ?_
  intro l Δ r g B F zf₁ lift sys rename
  have freeCode := Derives.conjL (.conjR (SyntaxRenameJudgment.legal _ _ _ _ _ _ _ _ _ rename))
  refine eliminate_objects zf₁ 1 (fun s v => SyntaxMapCodeSyntax.encoded (s (r w)) (v 0) (s (r z)) (s (r z)) (s F))
    freeCode (out.rename r) ?_
  intro k Ξ s v zf₂ move free
  let e := s ∘ r
  have pass {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (move (lift h))
  have sy := of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ s) (move sys)
  have opening := SyntaxRenameLogicalKnown.single_of_renamed zf₂ 10 true (by decide)
    (e w) (s B) (s F) (s g) (v 0) (e (gs 0)) (e z) (e (gs 2)) (e z) (e valid) (e sep) (e witness)
    (of_eq (omega_rename _ e) (pass hw)) (.conjR (.conjL sy)) free
    (of_eq (singleCode_rename _ _ _ _ e) (pass bind)) (of_eq (renamed_rename _ _ _ _ _ _ _ _ _ s) (move rename))
  apply of_eq (rename_comp out r s).symm
  refine eliminate_objects zf₂ 2 (fun t x => SyntaxRenameRecursiveSyntax.singleData 10 true (t (e w)) (t (s B)) (t (s F))
    (t (e (gs 0))) (t (e z)) (t (e (gs 2))) (t (e z)) (t (e valid)) (t (e sep)) (x 0) (x 1)) opening (out.rename e) ?_
  intro j Ω t x zf₃ up rows
  let u := t ∘ e
  have keep {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P e t) (up (pass h))
  have same := SyntaxLogicalFields.single_fields zf₃ 10 (u w) (x 0) (u witness) (u valid)
    (of_eq (omega_rename _ u) (keep hw)) (.conjL rows) (of_eq (singleCode_rename _ _ _ _ u) (keep bind))
  let P := SyntaxRenameRecursiveSyntax.advanced (u w).castSucc (Fin.last j) (t (s B)).castSucc (t (s F)).castSucc
    (u (gs 0)).castSucc (u z).castSucc (u (gs 2)).castSucc (u z).castSucc (x 1).castSucc
  have inst (v : Fin j) : P.instantiate v = SyntaxRenameRecursiveSyntax.advanced (u w) v (t (s B)) (t (s F))
      (u (gs 0)) (u z) (u (gs 2)) (u z) (x 1) := by
    simp only [P, Formula.instantiate, SyntaxRenameRecursiveSyntax.advanced_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have underBinder := of_eq (inst (u witness)) (Derives.eqSubst P same (of_eq (inst (x 0)).symm
    (Derives.conjR (.conjR (.conjR rows)))))
  apply of_eq (rename_comp out e t).symm
  refine at_native_site zf₃ 1 (u w) (u z) (u count) (u witnessRaw) (u witness) (u coll) (u ∘ gs)
    (of_eq (omega_rename _ u) (keep hw)) (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ u) (keep wb))
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename _ _ _ _ _ _ _ u) (keep cr)) (out.rename u) ?_
  intro n Θ y gc R S zf₄ push col target
  let jmap := y ∘ u
  have keep₂ {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P u y) (push (keep pr))
  have site₀ := of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ (y ∘ t)) (of_eq (rename_comp _ t y) (push (up sy)))
  apply of_eq (rename_comp out u y).symm
  refine under_witness zf₄ (jmap w) (jmap z) (jmap count) _ _ _ (jmap witness) (y (x 1)) (jmap ∘ gs)
    (of_eq (omega_rename _ jmap) (keep₂ hw)) site₀
    (of_eq (SyntaxRenameRecursiveSyntax.advanced_rename _ _ _ _ _ _ _ _ _ y) (push underBinder)) (out.rename jmap) ?_
  intro k₅ Δ₅ a actual lifted zf₅ send site₂ placed
  let h := a ∘ jmap
  let values : Fin 7 → Fin k₅ := Fin.cases actual (Fin.cases lifted (Fin.cases (a (y (t (s F))))
    (Fin.cases (a (y (x 1))) (Fin.cases (a gc) (SyntaxAtomSyntax.two (a R) (a S))))))
  apply of_eq (rename_comp out jmap a).symm
  have filled : Derives Δ₅ (fields (h w) (h z) (h count) (h witness) (h sep) (h coll) (h ∘ gs) values) :=
    .conjI site₂ (.conjI (of_eq (singleCode_rename _ _ _ _ (a ∘ y)) (of_eq (rename_comp _ y a)
      (send (push (.conjL (.conjR (.conjR rows))))))) (.conjI placed (.conjI
      (of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ a) (send col))
      (of_eq (renamed_rename _ _ _ _ _ _ _ _ _ a) (send target)))))
  apply of_eq (projections_rename _ _ _ _ _ _ _ h).symm
  apply HornBinderRules.intro_many 7 _ values
  have instantiated : (fields (old 7 (h w)) (old 7 (h z)) (old 7 (h count)) (old 7 (h witness))
      (old 7 (h sep)) (old 7 (h coll)) (old 7 ∘ h ∘ gs) (slot 7)).rename (assign 7 values) =
      fields (h w) (h z) (h count) (h witness) (h sep) (h coll) (h ∘ gs) values := by
    simp only [fields_rename, Function.comp_def, assign_old, assign_slot]
  exact of_eq instantiated.symm filled


private theorem second_graph_unique {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w n g h : Fin m) (gs : Fin 4 → Fin m)
    (left : Derives Γ (SchemaIndexSyntax.graph 2 w n gs g))
    (right : Derives Γ (SchemaIndexSyntax.graph 2 w n gs h)) : Derives Γ (.equal g h) := by
  let out := Formula.equal g h
  refine eliminate_objects zf 2 (fun r v => SchemaIndexSyntax.matrix 2 (r w) (r n) (r ∘ gs) (r g) v)
    left out ?_
  intro l Δ r v zf₁ move first
  refine eliminate_objects zf₁ 2 (fun t u => SchemaIndexSyntax.matrix 2 (t (r w)) (t (r n))
    (t ∘ r ∘ gs) (t (r h)) u) (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ r) (move right)) (out.rename r) ?_
  intro k Ξ t u zf₂ up second
  have row := of_eq (SchemaIndexSyntax.matrix_rename _ _ _ _ _ _ t) (up first)
  have base := SchemaDoubleShiftGraph.unique_map zf₂ _ _ _ _ _ _ (.conjL row) (.conjL second)
  have inner := SyntaxIndexLift.unique zf₂ _ _ _ _ _ _ _ _
    (SyntaxMapLiftSyntax.source_graph_subst _ _ _ _ _ _ _ _ base (.conjL (.conjR row))) (.conjL (.conjR second))
  exact SyntaxIndexLift.unique zf₂ _ _ _ _ _ _ _ _
    (SyntaxMapLiftSyntax.source_graph_subst _ _ _ _ _ _ _ _ inner (.conjR (.conjR row))) (.conjR (.conjR second))

/-- Identify the actual child of Separation's existence projection with the
second Collection matrix from the ground compiler at this same parameter list. -/
theorem witness_head {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z count raw witness sep first second : Fin m) (gs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (sites : Derives Γ (projections w z count witness sep first gs))
    (compiled : Derives Γ (ProjectCompilerCodeSyntax.compiled w raw (gs 1) witness))
    (secondRow : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count z raw second gs)) :
    Derives Γ (singleCode 10 w second sep) := by
  let out := singleCode 10 w second sep
  refine eliminate_objects zf 7 (fun r v => fields (r w) (r z) (r count) (r witness) (r sep) (r first)
    (r ∘ gs) v) sites out ?_
  intro l Δ r v zf₁ move rows
  refine at_native_site zf₁ 2 (r w) (r z) (r count) (r raw) (r witness) (r second) (r ∘ gs)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ r) (move compiled))
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename 2 _ _ _ _ _ _ r) (move secondRow)) (out.rename r) ?_
  intro k Ξ t g B F zf₂ up sys real
  let e := t ∘ r
  have hω := of_eq (omega_rename _ e) (of_eq (rename_comp _ r t) (up (move hw)))
  have row := of_eq (fields_rename _ _ _ _ _ _ _ _ t) (up rows)
  have lhs := Derives.conjL row
  have eg := second_graph_unique zf₂ _ _ _ _ (e ∘ gs) (.conjR (.conjL (.conjL lhs))) (.conjR (.conjL (.conjL sys)))
  have eb := SyntaxMapCode.unique_code zf₂ _ _ _ _ _ _ hω
    (SyntaxMapCodeSyntax.graph_subst _ _ _ _ _ _ eg (.conjR (.conjL lhs))) (.conjR (.conjL sys))
  have ef := SyntaxIdentityUnique.code_unique zf₂ _ _ _ _ hω (.conjL (.conjR lhs)) (.conjL (.conjR sys))
  have placed := SyntaxRenameJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ eb (.conjL (.conjR (.conjR row)))
  let P := renamed (e w).castSucc B.castSucc (Fin.last k) (e (gs 1)).castSucc (e z).castSucc
    (e (gs 3)).castSucc (e z).castSucc (e witness).castSucc (t (v 3)).castSucc
  have inst (x : Fin k) : P.instantiate x =
      renamed (e w) B x (e (gs 1)) (e z) (e (gs 3)) (e z) (e witness) (t (v 3)) := by
    simp only [P, Formula.instantiate, renamed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have together := of_eq (inst F) (Derives.eqSubst P ef (of_eq (inst (t (v 2))).symm placed))
  have eq := SyntaxRenameOutputInduction.unique zf₂ _ _ _ _ _ _ _ _ _ _ hω together real
  exact of_eq (rename_comp out r t).symm (of_eq (singleCode_rename _ _ _ _ e).symm
    (SyntaxMixedFormulaLogicalSubst.single_child 10 _ _ _ _ eq (.conjL (.conjR row))))

/-- Site 2 lifts the double parameter shift twice, fixing the element and
the witness even when the ambient parameter count is nonstandard. -/
theorem site_two_heads {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z count g one : Fin m} {sc : Fin 4 → Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hs : Derives Γ (successor one z))
    (graph : Derives Γ (SchemaIndexSyntax.graph 2 w count sc g)) :
    Derives Γ ((GraphSyntax.edge g z z).conj (GraphSyntax.edge g one one)) := by
  refine eliminate_objects zf 2 (fun r v => SchemaIndexSyntax.matrix 2 (r w) (r count) (r ∘ sc) (r g) v)
    graph _ ?_
  intro l Δ r v zf₁ move rows
  have inner := Derives.conjL (.conjR rows)
  have outer := Derives.conjR (.conjR rows)
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have next := of_eq (successor_rename _ _ r) (move hs)
  have zeroIn := SyntaxIndexLiftOrder.zero_member zf₁ _ _ _ _ ω₁ (.conjL (.conjL (.conjL inner))) (.conjL (.conjR inner)) zero
  have fixedInner := Derives.impE (.conjR (SyntaxIndexLift.edge_iff zf₁ _ _ _ _ _ _ _ (r z) (r z) ω₁ inner))
    (.disjL (.conjI zero zero))
  simp only [Formula.rename, GraphSyntax.edge_rename]
  exact .conjI (.impE (.conjR (SyntaxIndexLift.edge_iff zf₁ _ _ _ _ _ _ _ _ _ ω₁ outer)) (.disjL (.conjI zero zero)))
    (.impE (.conjR (SyntaxIndexLift.edge_iff zf₁ _ _ _ _ _ _ _ _ _ ω₁ outer))
      (.disjR (SyntaxIndexLiftSyntax.intro_shifted _ _ _ _ _ _ zeroIn fixedInner next next)))

open StructuralListFieldSyntax (field)

structure SeedPrefix {m} (Γ : Context m) (w T z one two p child witness index : Fin m) : Prop where
  conditionAt : Derives Γ (field w T z p)
  childAt : Derives Γ (field w T one child)
  witnessAt : Derives Γ (field w T two witness)
  indexAt : ∀ three : Fin m, Derives Γ (successor three two) → Derives Γ (field w T three index)

/-- Decode the actual prefix [condition, child, witness, index] after the
second Collection site and the two existential introductions. -/
theorem seed_prefix {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b count g D base childTable T one two p child witness index : Fin m} {sc : Fin 4 → Fin m}
    (col : ForcingSchemaSeparation.Column Γ w (sc 1) (sc 3) z b g D)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (successor one z)) (h2 : Derives Γ (successor two one))
    (pw : Derives Γ (.mem p w)) (cw : Derives Γ (.mem child w)) (vw : Derives Γ (.mem witness w))
    (bw : Derives Γ (.mem base w)) (atBase : Derives Γ (field w base z index))
    (graph : Derives Γ (SchemaIndexSyntax.graph 2 w count sc g))
    (c₀ : Derives Γ (StructuralListSyntax.consCode w witness base D))
    (c₁ : Derives Γ (StructuralListSyntax.consCode w child col.direct childTable))
    (c₂ : Derives Γ (StructuralListSyntax.consCode w p childTable T)) :
    SeedPrefix Γ w T z one two p child witness index := by
  have ext := (ZFContext.arithmetic zf).base.extensionality
  have zw := OmegaStructureAlgebra.zero_member w z ext hw hz
  have ow := OmegaStructureAlgebra.successor_member _ _ _ ext hw zw h1
  have tw := OmegaStructureAlgebra.successor_member _ _ _ ext hw ow h2
  have dt := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR col.data))
  have natural := Derives.conjL (.conjL (.conjR (.conjR dt)))
  have childNat := StructuralConsCore.range zf _ _ _ _ hw c₁
  have fixed := site_two_heads zf hw hz h1 graph
  have witnessHead := Derives.impE (.conjR (col.field_iff zf z z witness hw zw zw (.conjL fixed)))
    (StructuralListFieldCons.zero_value zf _ _ _ _ _ hw vw bw c₀ hz)
  have indexHead := Derives.impE (.conjR (col.field_iff zf one one index hw ow ow (.conjR fixed)))
    (StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw vw bw zw h1 c₀ atBase)
  have childHead := StructuralListFieldCons.zero_value zf _ _ _ _ _ hw cw natural c₁ hz
  have w1 := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw cw natural zw h1 c₁ witnessHead
  have i2 := StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw cw natural ow h2 c₁ indexHead
  exact ⟨StructuralListFieldCons.zero_value zf _ _ _ _ _ hw pw childNat c₂ hz,
    StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw pw childNat zw h1 c₂ childHead,
    StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw pw childNat ow h2 c₂ w1,
    fun three h3 => StructuralListFieldCons.successor_backward zf _ _ _ _ _ _ _ hw pw childNat tw h3 c₂ i2⟩

end PPAC.Migration.ForcingCollectionSites
