import PPAC.Migration.ForcingCollectionFields
import PPAC.Migration.Internal.TypedArgumentListConstruction
import PPAC.Migration.Internal.SyntaxMixedFormulaOutputInduction

/-! The two Collection holes contain the same ordered pair of names. The
second hole also binds the image name between that pair and the source set. -/
namespace PPAC.Migration.ForcingCollectionAssignment
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open StructuralListSyntax (consCode consCode_rename)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open SyntaxMixedFormulaOutputSyntax (existsOutput existsOutput_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open NativeProofQuotation (eliminate_objects)
set_option autoImplicit false
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- The two actual schema renamings act on a single compiled Project body. -/
def matrices {m} (w count z raw first second : Fin m) (scopes : Fin 4 → Fin m)
    (source : Fin m) (left right : Fin 3 → Fin m) : Formula m :=
  (ProjectCompilerCodeSyntax.compiled w raw (scopes 1) source).conj
    ((formulaCode w source (scopes 1) z).conj
      ((SchemaIndexRenameSystem.system 1 w count z scopes (left 0) (left 1) (left 2)).conj
        ((SyntaxRenameJudgmentSyntax.renamed w (left 1) (left 2) (scopes 1) z (scopes 2) z source first).conj
          ((SchemaIndexRenameSystem.system 2 w count z scopes (right 0) (right 1) (right 2)).conj
            (SyntaxRenameJudgmentSyntax.renamed w (right 1) (right 2) (scopes 1) z (scopes 3) z source second)))))

def commonMatrix {m} (w count z raw first second : Fin m) (scopes : Fin 4 → Fin m) : Formula m :=
  existsMany 7 (matrices (old 7 w) (old 7 count) (old 7 z) (old 7 raw) (old 7 first) (old 7 second)
    (old 7 ∘ scopes) (slot 7 0) (fun i => slot 7 (Fin.natAdd 1 (i.castAdd 3))) (fun i => slot 7 (Fin.natAdd 4 i)))

theorem commonMatrix_rename {m l} (w count z raw first second : Fin m) (scopes : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (commonMatrix w count z raw first second scopes).rename r =
      commonMatrix (r w) (r count) (r z) (r raw) (r first) (r second) (r ∘ scopes) := by
  simp only [commonMatrix, matrices, existsMany_rename, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename,
    formulaCode_rename, SchemaIndexRenameSystem.system_rename, SyntaxRenameJudgmentSyntax.renamed_rename,
    Function.comp_apply, lift_old, lift_slot]
  rfl

theorem common_matrix {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w count z raw first second : Fin m)
    (scopes : Fin 4 → Fin m) (hw : Derives Γ (omega w))
    (one : Derives Γ (SchemaAxiomCompilation.compiledMatrix 1 w count z raw first scopes))
    (two : Derives Γ (SchemaAxiomCompilation.compiledMatrix 2 w count z raw second scopes)) :
    Derives Γ (commonMatrix w count z raw first second scopes) := by
  let out := commonMatrix w count z raw first second scopes
  refine ForcingSchemaSeparation.with_source_matrix_at_site zf 1 w count z raw first scopes hw one out ?_
  intro l Δ r a g R S zf₁ move compiled sys rename typed
  refine ForcingSchemaSeparation.with_source_matrix_at_site zf₁ 2 (r w) (r count) (r z) (r raw) (r second)
    (r ∘ scopes) (of_eq (omega_rename _ r) (move hw))
    (of_eq (SchemaAxiomCompilation.compiledMatrix_rename 2 _ _ _ _ _ _ r) (move two)) (out.rename r) ?_
  intro k Ξ s a' g' R' S' zf₂ up compiled' sys' rename' _
  let e := s ∘ r
  have hω := of_eq (omega_rename _ e) (of_eq (rename_comp _ r s) (up (move hw)))
  have hx := of_eq (ProjectCompilerCodeSyntax.compiled_rename _ _ _ _ s) (up compiled)
  have he := ProjectCompilerUnique.unique_outputs zf₂ (e w) (e raw) (e (scopes 1)) a' (s a) hω compiled' hx
  let P := SyntaxRenameJudgmentSyntax.renamed (e w).castSucc R'.castSucc S'.castSucc (e (scopes 1)).castSucc
    (e z).castSucc (e (scopes 3)).castSucc (e z).castSucc (Fin.last k) (e second).castSucc
  have replace (u : Fin k) : P.instantiate u =
      SyntaxRenameJudgmentSyntax.renamed (e w) R' S' (e (scopes 1)) (e z) (e (scopes 3)) (e z) u (e second) := by
    simp only [P, Formula.instantiate, SyntaxRenameJudgmentSyntax.renamed_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  have aligned := of_eq (replace (s a)) (Derives.eqSubst P he (of_eq (replace a').symm rename'))
  let v : Fin 7 → Fin k := fun i => match i.val with
    | 0 => s a | 1 => s g | 2 => s R | 3 => s S | 4 => g' | 5 => R' | _ => S'
  apply of_eq (rename_comp out r s).symm
  apply of_eq (commonMatrix_rename _ _ _ _ _ _ _ e).symm
  apply HornBinderRules.intro_many 7 _ v
  exact of_eq (by simp only [matrices, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename, formulaCode_rename,
    SchemaIndexRenameSystem.system_rename, SyntaxRenameJudgmentSyntax.renamed_rename, Function.comp_apply, assign_old,
    assign_slot]; rfl) (.conjI hx (.conjI (of_eq (formulaCode_rename _ _ _ _ s) (up typed)) (.conjI
      (of_eq (SchemaIndexRenameSystem.system_rename _ _ _ _ _ _ _ _ s) (up sys)) (.conjI
      (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (up rename)) (.conjI sys' aligned)))))


theorem matrices_rename {m l} (w count z raw first second : Fin m) (scopes : Fin 4 → Fin m)
    (source : Fin m) (left right : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (matrices w count z raw first second scopes source left right).rename r =
      matrices (r w) (r count) (r z) (r raw) (r first) (r second) (r ∘ scopes) (r source) (r ∘ left) (r ∘ right) := by
  simp only [matrices, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename, formulaCode_rename,
    SchemaIndexRenameSystem.system_rename, SyntaxRenameJudgmentSyntax.renamed_rename, Function.comp_apply]
  rfl

def forcedRows {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j count raw first second F G : Fin m)
    (scopes : Fin 4 → Fin m) (source : Fin m) (left right : Fin 3 → Fin m) (X I graph : Fin m) : Formula m :=
  (matrices w count z raw first second scopes source left right).conj
    ((ForcingCodeRecursion.compiled R H w z f j (scopes 1) source X).conj
      ((SyntaxMapCodeSyntax.encoded w graph f f I).conj ((SyntaxRenameTermIdentity.diagonal graph).conj
        ((SyntaxRenameJudgmentSyntax.renamed w (left 1) I (scopes 1) f (scopes 2) f X F).conj
          (SyntaxRenameJudgmentSyntax.renamed w (right 1) I (scopes 1) f (scopes 3) f X G)))))

def forcedMatrices {k m} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j count raw first second F G : Fin m)
    (scopes : Fin 4 → Fin m) : Formula m :=
  existsMany 10 (forcedRows R H (old 10 w) (old 10 z) (old 10 f) (old 10 j) (old 10 count) (old 10 raw)
    (old 10 first) (old 10 second) (old 10 F) (old 10 G) (old 10 ∘ scopes) (slot 10 0)
    (fun i => slot 10 (Fin.natAdd 1 (i.castAdd 6))) (fun i => slot 10 (Fin.natAdd 4 (i.castAdd 3)))
    (slot 10 7) (slot 10 8) (slot 10 9))

theorem forcedMatrices_rename {k m l} (R : Formula (k+2)) (H : Formula (k+1)) (w z f j count raw first second F G : Fin m)
    (scopes : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (forcedMatrices R H w z f j count raw first second F G scopes).rename r =
      forcedMatrices R H (r w) (r z) (r f) (r j) (r count) (r raw) (r first) (r second) (r F) (r G) (r ∘ scopes) := by
  simp only [forcedMatrices, forcedRows, matrices, existsMany_rename, Formula.rename, ProjectCompilerCodeSyntax.compiled_rename,
    formulaCode_rename, SchemaIndexRenameSystem.system_rename, SyntaxRenameJudgmentSyntax.renamed_rename,
    SyntaxMapCodeSyntax.encoded_rename, SyntaxRenameTermIdentity.diagonal_rename, ForcingCodeRecursion.compiled_rename,
    Function.comp_apply, lift_old, lift_slot]
  rfl


private theorem with_cons_at {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z b a next head tail : Fin m}
    (hw : Derives Γ (omega w)) (hs : Derives Γ (successor next a))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b head)) (hl : Derives Γ (termList w a z b tail)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (table : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (consCode (r w) (r head) (r tail) table) →
      Derives Δ (termList (r w) (r next) (r z) (r b) table) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj (consCode (r w) (r head) (r tail) (v 0)))
    (StructuralConsCore.exists_cons zf w head tail hw (SyntaxTerms.range zf _ _ _ _ hw ht)
      (.conjL (.conjL (.conjR (.conjR hl))))) out ?_
  intro l Δ r v zf₁ move node
  exact use r (v 0) zf₁ move (.conjR node) (TypedArgumentListConstruction.cons_list zf₁ (r w) (r a) (r next)
    (r z) (r b) (r head) (r tail) (v 0) (of_eq (omega_rename _ r) (move hw))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move ht)) (of_eq (termList_rename _ _ _ _ _ r) (move hl))
    (.conjR node) (of_eq (successor_rename _ _ r) (move hs)))

def pairQuery {m} (w z b f scope tail S x y code : Fin m) : Formula m :=
  existsMany 2 ((consCode (old 2 w) (old 2 x) (old 2 tail) (slot 2 0)).conj
    ((consCode (old 2 w) (old 2 y) (slot 2 0) (slot 2 1)).conj (existsOutput (old 2 w) (slot 2 1)
      (old 2 S) (old 2 scope) (old 2 f) (old 2 z) (old 2 b) (old 2 code))))

theorem pairQuery_rename {m l} (w z b f scope tail S x y code : Fin m) (r : Fin m → Fin l) :
    (pairQuery w z b f scope tail S x y code).rename r =
      pairQuery (r w) (r z) (r b) (r f) (r scope) (r tail) (r S) (r x) (r y) (r code) := by
  simp only [pairQuery, existsMany_rename, Formula.rename, consCode_rename, existsOutput_rename, lift_old, lift_slot]

private theorem pair_query {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b f a mid scope tail S x y code : Fin m)
    (hw : Derives Γ (omega w)) (step₁ : Derives Γ (successor mid a)) (step₂ : Derives Γ (successor scope mid))
    (hx : Derives Γ (SyntaxTermSyntax.term w z b x)) (hy : Derives Γ (SyntaxTermSyntax.term w z b y))
    (base : Derives Γ (termList w a z b tail)) (free : Derives Γ (termList w f z b S))
    (body : Derives Γ (formulaCode w code scope f)) : Derives Γ (pairQuery w z b f scope tail S x y code) := by
  let out := pairQuery w z b f scope tail S x y code
  refine with_cons_at zf hw step₁ hx base out ?_
  intro l Δ r left zf₁ move cx typed
  refine with_cons_at zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (successor_rename _ _ r) (move step₂))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move hy)) typed (out.rename r) ?_
  intro k Ξ s right zf₂ up cy table
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) := of_eq (rename_comp F r s) (up (move pr))
  have atQ := SyntaxMixedFormulaOutputInduction.actual_exists zf₂ (e w) right (e S) (e scope) (e f)
    (e z) (e b) (e code) (of_eq (omega_rename _ e) (pass hw)) (.conjI (of_eq (formulaCode_rename _ _ _ _ e)
      (pass body)) (.conjI table (of_eq (termList_rename _ _ _ _ _ e) (pass free))))
  apply of_eq (rename_comp out r s).symm
  apply of_eq (pairQuery_rename _ _ _ _ _ _ _ _ _ _ e).symm
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two (s left) right)
  exact of_eq (by simp only [Formula.rename, consCode_rename, existsOutput_rename, assign_old, assign_slot]; rfl)
    (.conjI (of_eq (consCode_rename _ _ _ _ s) (up cx)) (.conjI cy atQ))

/-- Both queries use the same source, image, element, witness, original
parameter table and forcing background at arbitrary internal arity. -/
def queries {m} (w z b f first second params S parent image x y : Fin m) (scopes : Fin 4 → Fin m) : Formula m :=
  existsMany 2 ((consCode (old 2 w) (old 2 parent) (old 2 params) (slot 2 0)).conj
    ((consCode (old 2 w) (old 2 image) (slot 2 0) (slot 2 1)).conj
      ((pairQuery (old 2 w) (old 2 z) (old 2 b) (old 2 f) (old 2 (scopes 2)) (slot 2 0) (old 2 S)
        (old 2 x) (old 2 y) (old 2 first)).conj
        (pairQuery (old 2 w) (old 2 z) (old 2 b) (old 2 f) (old 2 (scopes 3)) (slot 2 1) (old 2 S)
          (old 2 x) (old 2 y) (old 2 second)))))

theorem queries_rename {m l} (w z b f first second params S parent image x y : Fin m)
    (scopes : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (queries w z b f first second params S parent image x y scopes).rename r =
      queries (r w) (r z) (r b) (r f) (r first) (r second) (r params) (r S) (r parent) (r image) (r x) (r y)
        (r ∘ scopes) := by
  simp only [queries, existsMany_rename, Formula.rename, consCode_rename, pairQuery_rename, lift_old, lift_slot, Function.comp_apply]

def AtNames {m} (Γ : Context m) (w z f count first second : Fin m) (scopes : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (b params S parent image x y : Fin l), ZFContext.Evidence Δ →
    (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    Derives Δ (termList (r w) (r count) (r z) b params) → Derives Δ (termList (r w) (r f) (r z) b S) →
    Derives Δ (SyntaxTermSyntax.term (r w) (r z) b parent) → Derives Δ (SyntaxTermSyntax.term (r w) (r z) b image) →
    Derives Δ (SyntaxTermSyntax.term (r w) (r z) b x) → Derives Δ (SyntaxTermSyntax.term (r w) (r z) b y) →
    Derives Δ (queries (r w) (r z) b (r f) (r first) (r second) params S parent image x y (r ∘ scopes))

theorem from_reads {m k} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {w z f j n C count x F y : Fin m} {scopes : Fin 4 → Fin m}
    (reads : SchemaBodyReification.CollectionReads Γ R H w z f j n C (scopes 2) x F (scopes 3) y)
    (hw : Derives Γ (omega w)) (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (first : Derives Γ (ForcingCodeRecursion.compiled R H w z f j (scopes 2) x F)) :
    AtNames Γ w z f count F reads.secondForced scopes := by
  intro l Δ r b params S parent image el wit zf lift tail background hp hi he hy
  have hω := of_eq (omega_rename _ r) (lift hw)
  have steps := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (lift chain)
  let out := queries (r w) (r z) b (r f) (r F) (r reads.secondForced) params S parent image el wit (r ∘ scopes)
  refine with_cons_at zf hω (.conjL steps) hp tail out ?_
  intro l' Θ s base zf₁ up hBase baseTyped
  have hw₁ := of_eq (omega_rename _ s) (up hω)
  have steps₁ := of_eq (SchemaIndexSyntax.chain_rename _ _ s) (up steps)
  refine with_cons_at zf₁ hw₁ (.conjL (.conjR steps₁)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s)
    (up hi)) baseTyped (out.rename s) ?_
  intro d Ξ t bound zf₂ move hBound boundTyped
  let e := t ∘ s
  let ρ := e ∘ r
  have pass {L : Formula l} (pr : Derives Δ L) := of_eq (rename_comp L s t) (move (up pr))
  have keep {L : Formula m} (pr : Derives Γ L) := of_eq (rename_comp L r e) (pass (lift pr))
  have hω₂ := of_eq (omega_rename _ ρ) (keep hw)
  have sc := of_eq (SchemaIndexSyntax.chain_rename _ _ ρ) (keep chain)
  have element := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass he)
  have witness := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (pass hy)
  have free := of_eq (termList_rename _ _ _ _ _ e) (pass background)
  have firstAt := pair_query zf₂ (ρ w) (ρ z) (e b) (ρ f) (ρ (scopes 0)) (ρ (scopes 1)) (ρ (scopes 2))
    (t base) (e S) (e el) (e wit) (ρ F) hω₂ (.conjL (.conjR sc)) (.conjL (.conjR (.conjR sc))) element witness
    (of_eq (termList_rename _ _ _ _ _ t) (move baseTyped)) free
    (of_eq (formulaCode_rename _ _ _ _ ρ) (keep (ForcingCodeRecursion.target_type R H _ _ _ _ _ _ _ first)))
  have secondAt := pair_query zf₂ (ρ w) (ρ z) (e b) (ρ f) (ρ (scopes 1)) (ρ (scopes 2)) (ρ (scopes 3))
    bound (e S) (e el) (e wit) (ρ reads.secondForced) hω₂ (.conjL (.conjR (.conjR sc))) (.conjR (.conjR (.conjR sc)))
    element witness boundTyped free (of_eq (formulaCode_rename _ _ _ _ ρ)
      (keep (ForcingCodeRecursion.target_type R H _ _ _ _ _ _ _ reads.secondCompiled)))
  apply of_eq (rename_comp out s t).symm
  apply of_eq (queries_rename _ _ _ _ _ _ _ _ _ _ _ _ _ e).symm
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two (t base) bound)
  exact of_eq (by simp only [Formula.rename, consCode_rename, pairQuery_rename, assign_old, assign_slot]; rfl)
    (.conjI (of_eq (consCode_rename _ _ _ _ t) (move hBase)) (.conjI hBound (.conjI firstAt secondAt)))

open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)

/-- The existing mixed-formula composition theorem, specialized to a
bound schema column and an unchanged forcing background. -/
abbrev DirectQuery := ∀ {m} {Γ : Context m} (_zf : ZFContext.Evidence Γ) (w z a A f b g J I free T S raw wide Q : Fin m)
    (column : ForcingSchemaSeparation.Column Γ w a A z b g T), Derives Γ (omega w) →
    Derives Γ (SyntaxMapCodeSyntax.encoded w g a A J) → Derives Γ (SyntaxMapCodeSyntax.encoded w free f f I) →
    Derives Γ (SyntaxRenameTermIdentity.diagonal free) → Derives Γ (SyntaxRenameJudgmentSyntax.renamed w J I a f A f raw wide) →
    Derives Γ (substituted w T S A f z b wide Q) → Derives Γ (substituted w column.direct S a f z b raw Q)

theorem pull_query (direct : DirectQuery) {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a A f b g J I free T S compact raw wide Q : Fin m) (hw : Derives Γ (omega w))
    (map : Derives Γ (SyntaxMapCodeSyntax.encoded w g a A J)) (background : Derives Γ (SyntaxMapCodeSyntax.encoded w free f f I))
    (diag : Derives Γ (SyntaxRenameTermIdentity.diagonal free)) (rename : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w J I a f A f raw wide))
    (atWide : Derives Γ (substituted w T S A f z b wide Q)) (len : Derives Γ (StructuralListLengthSyntax.hasLength w compact a))
    (agree : Derives Γ (ForcingCollectionFields.reads w g compact T)) : Derives Γ (substituted w compact S a f z b raw Q) := by
  let out := substituted w compact S a f z b raw Q
  have tbl := Derives.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atWide))
  refine ForcingSchemaSeparation.with_projected_column zf w a A z b g T hw (.conjR map) tbl out ?_
  intro l Δ r xs top assigned gr zf₁ move data
  let col : ForcingSchemaSeparation.Column Δ (r w) (r a) (r A) (r z) (r b) (r g) (r T) := ⟨xs,top,assigned,gr,data⟩
  have ω' := of_eq (omega_rename _ r) (move hw)
  have bm := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (move map)
  have eqv := ForcingCollectionFields.column_eq zf₁ _ _ _ _ _ _ _ _ col ω' (.conjR bm)
    (of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ r) (move len))
    (of_eq (ForcingCollectionFields.reads_rename _ _ _ _ r) (move agree))
  have pulled := direct zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ col ω' bm (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (move background))
    (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ r) (move diag))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (move rename))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move atWide))
  exact of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r).symm (SyntaxMixedFormulaJudgmentSubst.subst_r _ _ _ _ _ _ _ _ _ _ eqv pulled)

/-- The input contains the two queried wide lists exactly as stored
by the two executions. Their compact restriction is constructed below. -/
structure NameLists {m} (Γ : Context m) (w z b count : Fin m) (v : Fin 11 → Fin m) : Prop where
  params : Derives Γ (termList w count z b (v 0))
  x : Derives Γ (SyntaxTermSyntax.term w z b (v 1))
  y : Derives Γ (SyntaxTermSyntax.term w z b (v 2))
  parent : Derives Γ (.mem (v 3) w)
  image : Derives Γ (.mem (v 4) w)
  base : Derives Γ (consCode w (v 3) (v 0) (v 5))
  inserted : Derives Γ (consCode w (v 4) (v 5) (v 6))
  left : ForcingCollectionFields.Pair Γ w (v 1) (v 2) (v 5) (v 7) (v 8)
  right : ForcingCollectionFields.Pair Γ w (v 1) (v 2) (v 6) (v 9) (v 10)

theorem NameLists.map {m l} {Γ : Context m} {Δ : Context l} {w z b count : Fin m} {v : Fin 11 → Fin m}
    (t : NameLists Γ w z b count v) (r : Fin m → Fin l) (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    NameLists Δ (r w) (r z) (r b) (r count) (r ∘ v) :=
  ⟨of_eq (termList_rename _ _ _ _ _ r) (move t.params), of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move t.x),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move t.y), move t.parent, move t.image,
    of_eq (consCode_rename _ _ _ _ r) (move t.base), of_eq (consCode_rename _ _ _ _ r) (move t.inserted),
    t.left.map r move, t.right.map r move⟩

def AtSameNames {m} (Γ : Context m) (w z f count F G : Fin m) (scopes : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (b S Q₁ Q₂ : Fin l) (v : Fin 11 → Fin l), ZFContext.Evidence Δ →
    (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) → NameLists Δ (r w) (r z) b (r count) v →
    Derives Δ (substituted (r w) (v 8) S (r (scopes 2)) (r f) (r z) b (r F) Q₁) →
    Derives Δ (substituted (r w) (v 10) S (r (scopes 3)) (r f) (r z) b (r G) Q₂) →
    Derives Δ (.equal Q₁ Q₂)

/-- Compare the two actual queries after the site maps discard their enclosing
binders. Only parameter and name fields reached by the maps have to agree. -/
def SiteRestrictions {l} (Δ : Context l) (w count compact T₁ T₂ : Fin l) (sc : Fin 4 → Fin l) :=
  ∀ {n} {Θ : Context n} (s : Fin l → Fin n) (g₁ g₂ : Fin n), ZFContext.Evidence Θ →
      (∀ {P}, Derives Δ P → Derives Θ (P.rename s)) →
      Derives Θ (SchemaIndexSyntax.graph 1 (s w) (s count) (s ∘ sc) g₁) →
      Derives Θ (SchemaIndexSyntax.graph 2 (s w) (s count) (s ∘ sc) g₂) →
      Derives Θ (ForcingCollectionFields.reads (s w) g₁ (s compact) (s T₁)) ∧
      Derives Θ (ForcingCollectionFields.reads (s w) g₂ (s compact) (s T₂))

/-- Instantiate both restrictions on cons-built tables. The parent in the
first query and the two omitted terms in the second query are independent. -/
theorem restrictions_of_binders {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w count x y params small compact parent outer inner base₁ base₂ inserted x₁ T₁ x₂ T₂ : Fin m}
    (sc : Fin 4 → Fin m) (hw : Derives Γ (omega w)) (hx : Derives Γ (.mem x w)) (hy : Derives Γ (.mem y w))
    (hp : Derives Γ (.mem parent w)) (ho : Derives Γ (.mem outer w)) (hi : Derives Γ (.mem inner w))
    (src : ForcingCollectionFields.Pair Γ w x y params small compact)
    (left : ForcingCollectionFields.Pair Γ w x y base₁ x₁ T₁)
    (right : ForcingCollectionFields.Pair Γ w x y inserted x₂ T₂)
    (c₁ : Derives Γ (consCode w parent params base₁)) (c₂ : Derives Γ (consCode w outer params base₂))
    (c₃ : Derives Γ (consCode w inner base₂ inserted)) : SiteRestrictions Γ w count compact T₁ T₂ sc := by
  intro n Θ r g₁ g₂ zf₁ step first second
  have ω₁ := of_eq (omega_rename _ r) (step hw)
  have cell {a b c : Fin m} (h : Derives Γ (consCode w a b c)) := of_eq (consCode_rename _ _ _ _ r) (step h)
  have a := left.map r step
  have b := right.map r step
  have compactPair := src.map r step
  have baseNat := step (StructuralConsCore.range zf _ _ _ _ hw c₂)
  exact ⟨ForcingCollectionFields.collection zf₁ false _ _ g₁ _ _ _ _ _ _ _ (r ∘ sc) _ _ _ _
    ω₁ (step hp) (step hx) (step hx) (step hy) a.tailNat compactPair a (cell c₁) a.first first,
    ForcingCollectionFields.collection zf₁ true _ _ g₂ _ _ _ _ _ _ _ (r ∘ sc) _ _ _ _
      ω₁ (step ho) (step hi) (step hx) (step hy) baseNat compactPair b (cell c₂) (cell c₃) second⟩

def AtSiteQueries {m} (Γ : Context m) (w z f count first second : Fin m) (sc : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (b compact T₁ T₂ S₁ S₂ Q₁ Q₂ : Fin l),
    ZFContext.Evidence Δ → (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
    Derives Δ (StructuralListLengthSyntax.hasLength (r w) compact (r (sc 1))) →
    Derives Δ (StructuralListCodeSyntax.agree (r w) (r f) S₂ S₁) →
    SiteRestrictions Δ (r w) (r count) compact T₁ T₂ (r ∘ sc) →
    Derives Δ (substituted (r w) T₁ S₁ (r (sc 2)) (r f) (r z) b (r first) Q₁) →
    Derives Δ (substituted (r w) T₂ S₂ (r (sc 3)) (r f) (r z) b (r second) Q₂) →
    Derives Δ (.equal Q₁ Q₂)

theorem AtSiteQueries.map {m l} {Γ : Context m} {Δ : Context l} {w z f count first second : Fin m} {sc : Fin 4 → Fin m}
    (compare : AtSiteQueries Γ w z f count first second sc) (r : Fin m → Fin l)
    (move : ∀ {P}, Derives Γ P → Derives Δ (P.rename r)) :
    AtSiteQueries Δ (r w) (r z) (r f) (r count) (r first) (r second) (r ∘ sc) := by
  intro n Θ s b compact T₁ T₂ S₁ S₂ Q₁ Q₂ zf step len free sites q₁ q₂
  exact compare (s ∘ r) b compact T₁ T₂ S₁ S₂ Q₁ Q₂ zf (fun p => of_eq (rename_comp _ r s) (step (move p)))
    len free sites q₁ q₂

theorem at_site_queries (direct : DirectQuery) {m k} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {w z f j count raw first second F G : Fin m} {sc : Fin 4 → Fin m} (hw : Derives Γ (omega w))
    (both : Derives Γ (forcedMatrices R H w z f j count raw first second F G sc)) :
    AtSiteQueries Γ w z f count F G sc := by
  intro l Δ r b compact T₁ T₂ S₁ S₂ Q₁ Q₂ zf move len free sites q₁ q₂
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have freeList₁ := Derives.conjR (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ q₁))
  have freeList₂ := Derives.conjR (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ q₂))
  have same := StructuralListCodeInduction.unique zf _ _ _ _ ω₁
    (.conjR (.conjL (.conjR (.conjR freeList₂)))) (.conjR (.conjL (.conjR (.conjR freeList₁)))) free
  have q := SyntaxMixedFormulaJudgmentSubst.subst_s _ _ _ _ _ _ _ _ _ _ same q₂
  refine eliminate_objects zf 10 (fun s u => forcedRows R H (s (r w)) (s (r z)) (s (r f)) (s (r j))
    (s (r count)) (s (r raw)) (s (r first)) (s (r second)) (s (r F)) (s (r G)) (s ∘ r ∘ sc)
    (u 0) (fun i => u (Fin.natAdd 1 (i.castAdd 6))) (fun i => u (Fin.natAdd 4 (i.castAdd 3))) (u 7) (u 8) (u 9))
    (of_eq (forcedMatrices_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move both)) (.equal Q₁ Q₂) ?_
  intro n Θ s u zf₁ step rows
  have mx := Derives.conjL rows
  have sys₁ := Derives.conjL (.conjR (.conjR mx))
  have sys₂ := Derives.conjL (.conjR (.conjR (.conjR (.conjR mx))))
  have fm := Derives.conjL (.conjR (.conjR rows))
  have tail := Derives.conjR (.conjR (.conjR rows))
  have aligned := sites s (u 1) (u 4) zf₁ step (.conjR (.conjL (.conjL sys₁))) (.conjR (.conjL (.conjL sys₂)))
  have ω₂ := of_eq (omega_rename _ s) (step ω₁)
  have width := of_eq (StructuralListLengthSyntax.hasLength_rename _ _ _ s) (step len)
  have left := pull_query direct zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ω₂ (.conjR (.conjL sys₁)) fm (.conjL tail)
    (.conjL (.conjR tail)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step q₁)) width aligned.1
  have right := pull_query direct zf₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ω₂ (.conjR (.conjL sys₂)) fm (.conjL tail)
    (.conjR (.conjR tail)) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (step q)) width aligned.2
  exact SyntaxMixedFormulaOutputInduction.unique zf₁ _ _ _ _ _ _ _ _ _ _ ω₂ left right

/-- Compare two uses of the source's second matrix through its own projection graph. -/
def AtSecondSite {m} (Γ : Context m) (w z f count matrix : Fin m) (sc : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (b A B S Q P : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
    (∀ {n} {Θ : Context n} (s : Fin l → Fin n) (g compact : Fin n), ZFContext.Evidence Θ →
      (∀ {F}, Derives Δ F → Derives Θ (F.rename s)) →
      Derives Θ (SchemaIndexSyntax.graph 2 (s (r w)) (s (r count)) (s ∘ r ∘ sc) g) →
      Derives Θ (ForcingCollectionFields.reads (s (r w)) g compact (s A)) →
      Derives Θ (ForcingCollectionFields.reads (s (r w)) g compact (s B))) →
    Derives Δ (substituted (r w) A S (r (sc 3)) (r f) (r z) b (r matrix) Q) →
    Derives Δ (substituted (r w) B S (r (sc 3)) (r f) (r z) b (r matrix) P) → Derives Δ (.equal Q P)

structure SiteComparisons {m} (Γ : Context m) (w z f count first second : Fin m) (sc : Fin 4 → Fin m) : Prop where
  firstSecond : AtSiteQueries Γ w z f count first second sc
  second : AtSecondSite Γ w z f count second sc

theorem SiteComparisons.map {m l} {Γ : Context m} {Δ : Context l} {w z f count first G : Fin m} {sc : Fin 4 → Fin m}
    (v : SiteComparisons Γ w z f count first G sc) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    SiteComparisons Δ (r w) (r z) (r f) (r count) (r first) (r G) (r ∘ sc) where
  firstSecond := by
    intro n Θ s
    exact AtSiteQueries.map (fun ρ => v.firstSecond ρ) r move s
  second := by
    intro n Θ s b A B S Q P zf up
    exact v.second (s ∘ r) b A B S Q P zf (fun pr => of_eq (rename_comp _ r s) (up (move pr)))

theorem comparisons_at_sites (direct : DirectQuery) {m k} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    {w z f j count raw first second F G : Fin m} {sc : Fin 4 → Fin m} (hw : Derives Γ (omega w))
    (both : Derives Γ (forcedMatrices R H w z f j count raw first second F G sc)) :
    SiteComparisons Γ w z f count F G sc := by
  refine ⟨at_site_queries direct hw both, ?_⟩
  intro l Δ r b A B S Q P zf move reads atA atB
  refine eliminate_objects zf 10 (fun s u => forcedRows R H (s (r w)) (s (r z)) (s (r f)) (s (r j))
    (s (r count)) (s (r raw)) (s (r first)) (s (r second)) (s (r F)) (s (r G)) (s ∘ r ∘ sc)
    (u 0) (fun i => u (Fin.natAdd 1 (i.castAdd 6))) (fun i => u (Fin.natAdd 4 (i.castAdd 3))) (u 7) (u 8) (u 9))
    (of_eq (forcedMatrices_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move both)) (.equal Q P) ?_
  intro n Θ s u zf₁ up rows
  have mx := Derives.conjL rows
  have sys := Derives.conjL (.conjR (.conjR (.conjR (.conjR mx))))
  have fm := Derives.conjL (.conjR (.conjR rows))
  have tail := Derives.conjR (.conjR (.conjR rows))
  have wt := of_eq (omega_rename _ (s ∘ r)) (of_eq (rename_comp _ r s) (up (move hw)))
  have boundMap := Derives.conjR (.conjL sys)
  have typed := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atA))
  refine ForcingSchemaSeparation.with_projected_column zf₁ _ _ _ _ _ _ _ wt (.conjR boundMap)
    (of_eq (termList_rename _ _ _ _ _ s) (up typed)) (.equal (s Q) (s P)) ?_
  intro d Ξ t xs top assigned gr zf₂ carry data_
  let e := t ∘ s
  have step {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (carry (up pr))
  have om := of_eq (omega_rename _ t) (carry wt)
  let col : ForcingSchemaSeparation.Column Ξ (e (r w)) (e (r (sc 1))) (e (r (sc 3))) (e (r z)) (e b) (t (u 4)) (e A) :=
    ⟨xs,top,assigned,gr,data_⟩
  have bm := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (carry boundMap)
  have idx := Derives.conjR bm
  have readA : Derives Ξ (ForcingCollectionFields.reads (e (r w)) (t (u 4)) col.direct (e A)) := by
    apply ForcingCollectionFields.intro_edges zf₂
    intro k Ω v i j y fresh send edge
    have omega := of_eq (omega_rename _ v) (send om)
    have index := of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ v) (send idx)
    exact (col.map v send).field_iff fresh i j y omega
      (StructuralListTraceOrder.member_member fresh _ _ _ omega (.conjL (.conjL index))
        (SyntaxIndexMapSyntax.edge_source fresh _ _ _ _ _ _ index edge))
      (StructuralListTraceOrder.member_member fresh _ _ _ omega (.conjR (.conjL index))
        (SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ index edge)) edge
  have readB := reads e (t (u 4)) col.direct zf₂ step
    (of_eq (SchemaIndexSyntax.graph_rename _ _ _ _ _ t) (carry (.conjR (.conjL (.conjL sys))))) readA
  have compactList := SyntaxMixedImageCodeFields.term_list _ _ _ _ _ _ (.conjR (.conjR col.data))
  have freeMap := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (carry fm)
  have identity := of_eq (SyntaxRenameTermIdentity.diagonal_rename _ t) (carry (.conjL tail))
  have rename := of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ t) (carry (.conjR (.conjR tail)))
  have left := direct zf₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ col om bm freeMap identity rename
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (step atA))
  have right := pull_query direct zf₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ om bm freeMap identity rename
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (step atB)) (.conjR (.conjL (.conjR (.conjR compactList)))) readB
  exact SyntaxMixedFormulaOutputInduction.unique zf₂ _ _ _ _ _ _ _ _ _ _ om left right

theorem same_names_from_site_queries {m} {Γ : Context m} {w z f count F G : Fin m} {scopes : Fin 4 → Fin m}
    (hw : Derives Γ (omega w)) (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (compare : AtSiteQueries Γ w z f count F G scopes) :
    AtSameNames Γ w z f count F G scopes := by
  intro l Δ r b S Q₁ Q₂ v zf move lists query₁ query₂
  let out := Formula.equal Q₁ Q₂
  have ω' := of_eq (omega_rename _ r) (move hw)
  have ch := of_eq (SchemaIndexSyntax.chain_rename _ _ r) (move chain)
  refine with_cons_at zf ω' (.conjL ch) lists.x lists.params out ?_
  intro n Θ s sx zf₁ up cx typedX
  refine with_cons_at zf₁ (of_eq (omega_rename _ s) (up ω')) (of_eq (successor_rename _ _ s) (up (.conjL (.conjR ch))))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (up lists.y)) typedX (out.rename s) ?_
  intro n' Ξ t sy zf₂ next cy typedY
  let e := t ∘ s
  let ρ := e ∘ r
  have pass {P : Formula l} (pr : Derives Δ P) := of_eq (rename_comp P s t) (next (up pr))
  have keep {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r e) (pass (move pr))
  refine of_eq (rename_comp out s t).symm ?_
  have free : Derives Ξ (StructuralListCodeSyntax.agree (ρ w) (ρ f) (e S) (e S)) :=
    .allI (.allI (.impI (.conjI (.impI (.hyp (Or.inl rfl))) (.impI (.hyp (Or.inl rfl))))))
  let names := lists.map e pass
  have hω := of_eq (omega_rename _ ρ) (keep hw)
  have xType := of_eq (termList_rename _ _ _ _ _ t) (next typedX)
  let compact : ForcingCollectionFields.Pair Ξ (ρ w) (e (v 1)) (e (v 2)) (e (v 0)) (t sx) sy :=
    ⟨.conjL (.conjL (.conjR (.conjR names.params))), .conjL (.conjL (.conjR (.conjR xType))),
      of_eq (consCode_rename _ _ _ _ t) (next cx), cy⟩
  have sites : SiteRestrictions Ξ (ρ w) (ρ count) sy (e (v 8)) (e (v 10)) (ρ ∘ scopes) :=
    restrictions_of_binders (count := ρ count) zf₂ (ρ ∘ scopes) hω
    (SyntaxTerms.range zf₂ _ _ _ _ hω names.x) (SyntaxTerms.range zf₂ _ _ _ _ hω names.y)
    names.parent names.parent names.image compact names.left names.right names.base names.base names.inserted
  exact compare ρ (e b) sy (e (v 8)) (e (v 10)) (e S) (e S) (e Q₁) (e Q₂) zf₂ keep
    (.conjR (.conjL (.conjR (.conjR typedY)))) free sites
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query₁))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query₂))


theorem at_same_names (direct : DirectQuery) {m k} {Γ : Context m} {R : Formula (k+2)} {H : Formula (k+1)}
    (w z f j count raw first second F G : Fin m) (scopes : Fin 4 → Fin m) (hw : Derives Γ (omega w))
    (chain : Derives Γ (SchemaIndexSyntax.chain count scopes))
    (both : Derives Γ (forcedMatrices R H w z f j count raw first second F G scopes)) :
    AtSameNames Γ w z f count F G scopes :=
  same_names_from_site_queries hw chain (at_site_queries direct hw both)

private theorem with_pair_output {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b f a tail S x y code : Fin m)
    (q : Derives Γ (pairQuery w z b f a tail S x y code)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (head full Q : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (consCode (r w) (r x) (r tail) head) → Derives Δ (consCode (r w) (r y) head full) →
      Derives Δ (substituted (r w) full (r S) (r a) (r f) (r z) (r b) (r code) Q) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine eliminate_objects zf 2 (fun r n => (consCode (r w) (r x) (r tail) (n 0)).conj
    ((consCode (r w) (r y) (n 0) (n 1)).conj (existsOutput (r w) (n 1) (r S) (r a) (r f) (r z) (r b) (r code)))) q out ?_
  intro l Δ r n zf₁ move parts
  refine eliminate_objects zf₁ 1 (fun s v => substituted (s (r w)) (s (n 1)) (s (r S)) (s (r a)) (s (r f))
    (s (r z)) (s (r b)) (s (r code)) (v 0)) (.conjR (.conjR parts)) (out.rename r) ?_
  intro k Ξ s v zf₂ up row
  let e := s ∘ r
  exact of_eq (rename_comp out r s).symm (use e (s (n 0)) (s (n 1)) (v 0) zf₂
    (fun h => of_eq (rename_comp _ r s) (up (move h))) (of_eq (consCode_rename _ _ _ _ s) (up (.conjL parts)))
    (of_eq (consCode_rename _ _ _ _ s) (up (.conjL (.conjR parts)))) row)

def outputData {m} (w z b f first second params S parent image x y A B : Fin m) (v : Fin 7 → Fin m) : Formula m :=
  (consCode w parent params (v 0)).conj ((consCode w image (v 0) (v 1)).conj
    ((consCode w x (v 0) (v 2)).conj ((consCode w y (v 2) (v 3)).conj
      ((consCode w x (v 1) (v 4)).conj ((consCode w y (v 4) (v 5)).conj
        ((substituted w (v 3) S A f z b first (v 6)).conj (substituted w (v 5) S B f z b second (v 6))))))))

def commonOutput {m} (w z b f first second params S parent image x y A B : Fin m) : Formula m :=
  existsMany 7 (outputData (old 7 w) (old 7 z) (old 7 b) (old 7 f) (old 7 first) (old 7 second) (old 7 params)
    (old 7 S) (old 7 parent) (old 7 image) (old 7 x) (old 7 y) (old 7 A) (old 7 B) (slot 7))

theorem commonOutput_rename {m l} (w z b f first second params S parent image x y A B : Fin m) (r : Fin m → Fin l) :
    (commonOutput w z b f first second params S parent image x y A B).rename r =
      commonOutput (r w) (r z) (r b) (r f) (r first) (r second) (r params) (r S) (r parent) (r image)
        (r x) (r y) (r A) (r B) := by
  simp only [commonOutput, outputData, existsMany_rename, Formula.rename, consCode_rename, substituted_rename, lift_old, lift_slot]

def CommonOutputAtNames {m} (Γ : Context m) (w z f count first second : Fin m) (scopes : Fin 4 → Fin m) :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (b params S parent image x y : Fin l), ZFContext.Evidence Δ →
    (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
    Derives Δ (termList (r w) (r count) (r z) b params) → Derives Δ (termList (r w) (r f) (r z) b S) →
    Derives Δ (SyntaxTermSyntax.term (r w) (r z) b parent) → Derives Δ (SyntaxTermSyntax.term (r w) (r z) b image) →
    Derives Δ (SyntaxTermSyntax.term (r w) (r z) b x) → Derives Δ (SyntaxTermSyntax.term (r w) (r z) b y) →
    Derives Δ (commonOutput (r w) (r z) b (r f) (r first) (r second) params S parent image x y (r (scopes 2)) (r (scopes 3)))

theorem common_output {m} {Γ : Context m} (w z f count F G : Fin m) (scopes : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (available : AtNames Γ w z f count F G scopes)
    (same : AtSameNames Γ w z f count F G scopes) : CommonOutputAtNames Γ w z f count F G scopes := by
  intro l Δ r b params S parent image x y zf move typed free hp hi hx hy
  let out := commonOutput (r w) (r z) b (r f) (r F) (r G) params S parent image x y (r (scopes 2)) (r (scopes 3))
  have pair := available r b params S parent image x y zf move typed free hp hi hx hy
  refine eliminate_objects zf 2 (fun s p => (consCode (s (r w)) (s parent) (s params) (p 0)).conj
    ((consCode (s (r w)) (s image) (p 0) (p 1)).conj
      ((pairQuery (s (r w)) (s (r z)) (s b) (s (r f)) (s (r (scopes 2))) (p 0) (s S) (s x) (s y) (s (r F))).conj
       (pairQuery (s (r w)) (s (r z)) (s b) (s (r f)) (s (r (scopes 3))) (p 1) (s S) (s x) (s y) (s (r G))))))
    pair out ?_
  intro n Θ s p zf₁ up tails
  refine with_pair_output zf₁ _ _ _ _ _ _ _ _ _ _ (.conjL (.conjR (.conjR tails))) (out.rename s) ?_
  intro n' Ξ t h₁ T₁ Q₁ zf₂ next leftX leftY atFirst
  let e := t ∘ s
  refine of_eq (rename_comp out s t).symm ?_
  refine with_pair_output zf₂ _ _ _ _ _ _ _ _ _ _
    (of_eq (pairQuery_rename _ _ _ _ _ _ _ _ _ _ t) (next (.conjR (.conjR (.conjR tails))))) (out.rename e) ?_
  intro d Ω u h₂ T₂ Q₂ zf₃ finish rightX rightY atSecond
  let τ := u ∘ e
  let world := τ ∘ r
  let step := u ∘ t
  have pass {P : Formula l} (pr : Derives Δ P) : Derives Ω (P.rename τ) :=
    of_eq (by simp only [τ, e, rename_comp]; rfl) (finish (next (up pr)))
  have all {P : Formula m} (pr : Derives Γ P) := of_eq (rename_comp P r τ) (pass (move pr))
  have fromTail {P : Formula n} (pr : Derives Θ P) := of_eq (rename_comp P t u) (finish (next pr))
  have ω' := of_eq (omega_rename _ world) (all hw)
  have c₀ := of_eq (consCode_rename _ _ _ _ step) (fromTail (.conjL tails))
  have c₁ := of_eq (consCode_rename _ _ _ _ step) (fromTail (.conjL (.conjR tails)))
  have x₁ := of_eq (consCode_rename _ _ _ _ u) (finish leftX)
  have y₁ := of_eq (consCode_rename _ _ _ _ u) (finish leftY)
  have q₁ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish atFirst)
  let v : Fin 11 → Fin d := fun i => match i.val with
    | 0 => τ params | 1 => τ x | 2 => τ y | 3 => τ parent | 4 => τ image | 5 => step (p 0)
    | 6 => step (p 1) | 7 => u h₁ | 8 => u T₁ | 9 => h₂ | _ => T₂
  have names : NameLists Ω (world w) (world z) (τ b) (world count) v :=
    ⟨of_eq (termList_rename _ _ _ _ _ τ) (pass typed), of_eq (SyntaxTermSyntax.term_rename _ _ _ _ τ) (pass hx),
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ τ) (pass hy),
      SyntaxTerms.range zf₃ _ _ _ _ ω' (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ τ) (pass hp)),
      SyntaxTerms.range zf₃ _ _ _ _ ω' (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ τ) (pass hi)), c₀, c₁,
      ⟨StructuralConsCore.range zf₃ _ _ _ _ ω' c₀, StructuralConsCore.range zf₃ _ _ _ _ ω' x₁, x₁, y₁⟩,
      ⟨StructuralConsCore.range zf₃ _ _ _ _ ω' c₁, StructuralConsCore.range zf₃ _ _ _ _ ω' rightX, rightX, rightY⟩⟩
  have eqv := same world (τ b) (τ S) (u Q₁) Q₂ v zf₃ all names q₁ atSecond
  have q₂ := SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ (eq_symm eqv) atSecond
  let p' : Fin 7 → Fin d := fun i => match i.val with
    | 0 => step (p 0) | 1 => step (p 1) | 2 => u h₁ | 3 => u T₁ | 4 => h₂ | 5 => T₂ | _ => u Q₁
  apply of_eq (rename_comp out e u).symm
  apply of_eq (commonOutput_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ).symm
  apply HornBinderRules.intro_many 7 _ p'
  exact of_eq (by simp only [outputData, Formula.rename, consCode_rename, substituted_rename, assign_old, assign_slot]; rfl)
    (.conjI c₀ (.conjI c₁ (.conjI x₁ (.conjI y₁ (.conjI rightX (.conjI rightY (.conjI q₁ q₂)))))))


end PPAC.Migration.ForcingCollectionAssignment
