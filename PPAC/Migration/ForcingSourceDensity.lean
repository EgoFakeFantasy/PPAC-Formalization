import PPAC.Migration.ForcingDensityGuards
import PPAC.Migration.ForcingSourceDensityConstant
import PPAC.Migration.ForcingAtomicDenseTemplate
import PPAC.Migration.ForcingSourceMonoInduction
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.ForcingReindexedImages
import PPAC.Migration.InternalFalseRoot
import PPAC.Migration.Internal.ProofAllNodes
import PPAC.Migration.Internal.ProofTreeInductionChildren

/-! The original force_of_dense clauses on actual internal compiler and
substitution outputs. The proof code is generated in the same conditional
Root context as the corresponding forcing query. -/
namespace PPAC.Migration.ForcingSourceDensity
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)
open NativeProofQuotation (eliminate_objects)
open FormulaCodeCaseLogic (disj_imp)
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
attribute [local irreducible] NaturalRecursionSyntax.matrix

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

private def point {k m} (Reln : Formula (k+2)) (w z a A B f b j R S G N D H Y : Fin m) : Formula m :=
  ((ForcingDensityCode.compiled Reln w a A B f j N D).conj
    ((substituted w R S a f z b D H).conj ((substituted w R S a f z b N Y).conj
      (implication test w z b G H)))).imp (implication test w z b G Y)

private theorem point_rename {k m l} (Reln : Formula (k+2)) (w z a A B f b j R S G N D H Y : Fin m)
    (r : Fin m → Fin l) :
    (point Reln w z a A B f b j R S G N D H Y).rename r =
      point Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r N) (r D) (r H) (r Y) := by
  simp only [point, Formula.rename, ForcingDensityCode.compiled_rename, substituted_rename, implication_rename]

private def body {k m} (Reln : Formula (k+2)) (w z a A B f b j R S G N : Fin m) : Formula (m+3) :=
  point Reln (old 3 w) (old 3 z) (old 3 a) (old 3 A) (old 3 B) (old 3 f) (old 3 b) (old 3 j)
    (old 3 R) (old 3 S) (old 3 G) (old 3 N) (slot 3 0) (slot 3 1) (slot 3 2)

/-- At a fixed actual compiled forcing code, quantify over all density
compilations and both corresponding query outputs. -/
def transfer {k m} (Reln : Formula (k+2)) (w z a A B f b j R S G N : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3 (body Reln w z a A B f b j R S G N)

theorem transfer_rename {k m l} (Reln : Formula (k+2)) (w z a A B f b j R S G N : Fin m)
    (r : Fin m → Fin l) :
    (transfer Reln w z a A B f b j R S G N).rename r =
      transfer Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r N) := by
  simp only [transfer, OriginalUniversalBlock.allMany_rename, body, point_rename, lift_old, lift_slot]

theorem apply_transfer {k m} {Γ : Context m} (Reln : Formula (k+2))
    (w z a A B f b j R S G N D H Y : Fin m)
    (hi : Derives Γ (transfer Reln w z a A B f b j R S G N))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hH : Derives Γ (substituted w R S a f z b D H))
    (hY : Derives Γ (substituted w R S a f z b N Y))
    (hp : Derives Γ (implication test w z b G H)) :
    Derives Γ (implication test w z b G Y) := by
  let outputs : Fin 3 → Fin m := Fin.cases D (SyntaxAtomSyntax.two H Y)
  have h : Derives Γ (point Reln w z a A B f b j R S G N D H Y) :=
    of_eq (by simp only [body, point_rename, assign_old, assign_slot]; rfl)
      (OriginalUniversalBlock.at_many 3 _ outputs hi)
  exact .impE h (.conjI hD (.conjI hH (.conjI hY hp)))

private theorem intro_transfer {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A B f b j R S G N : Fin m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (D H Y : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingDensityCode.compiled Reln (r w) (r a) (r A) (r B) (r f) (r j) (r N) D) →
      Derives Δ (substituted (r w) (r R) (r S) (r a) (r f) (r z) (r b) D H) →
      Derives Δ (substituted (r w) (r R) (r S) (r a) (r f) (r z) (r b) (r N) Y) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) H) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) Y)) :
    Derives Γ (transfer Reln w z a A B f b j R S G N) := by
  apply OriginalUniversalBlock.intro_many 3
  apply Derives.impI
  let r : Fin m → Fin (m+3) := old 3
  let D : Fin (m+3) := slot 3 0
  let H : Fin (m+3) := slot 3 1
  let Y : Fin (m+3) := slot 3 2
  let E := (ForcingDensityCode.compiled Reln (r w) (r a) (r A) (r B) (r f) (r j) (r N) D).conj
    ((substituted (r w) (r R) (r S) (r a) (r f) (r z) (r b) D H).conj
      ((substituted (r w) (r R) (r S) (r a) (r f) (r z) (r b) (r N) Y).conj
        (implication test (r w) (r z) (r b) (r G) H)))
  have hE : Derives (Context.add E (raisedContext 3 Γ)) E := .hyp (Or.inl rfl)
  exact use r D H Y (HornBinderRules.zf_body 3 hZ E) (fun h => HornBinderRules.under_body 3 h E)
    (.conjL hE) (.conjL (.conjR hE)) (.conjL (.conjR (.conjR hE))) (.conjR (.conjR (.conjR hE)))

private theorem child_at_queries {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (right : Bool) (w z a A B f b j R S G N X Y D H U V : Fin m)
    (d : Fin 7 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hN : Derives Γ (formulaCode w N a f)) (hG : Derives Γ (formulaCode w G z b))
    (hPair : Derives Γ (binaryCode 0 w X Y N))
    (hData : Derives Γ (ForcingDensityCode.data Reln w a A B f j N D d))
    (hH : Derives Γ (substituted w R S a f z b D H))
    (hp : Derives Γ (implication test w z b G H))
    (hi : Derives Γ (transfer Reln w z a A B f b j R S G (if right then Y else X)))
    (hF : Derives Γ (substituted w R S a f z b (if right then Y else X) (if right then V else U))) :
    Derives Γ (implication test w z b G (if right then V else U)) := by
  let C := if right then Y else X
  let P := if right then V else U
  refine ForcingDensityGuards.with_conjunct_density_proof hZ Reln right w z a A B f b j R S N X Y D H G d
    hw hz hA hB hN hG hPair hData hH hp (implication test w z b G P) ?_
  intro l Δ r D' H' c hZ1 lift hData' hH' hp'
  have hD' : Derives Δ (ForcingDensityCode.compiled Reln (r w) (r a) (r A) (r B) (r f) (r j) (r C) D') := by
    apply HornBinderRules.intro_many 7 (ForcingDensityCode.body Reln _ _ _ _ _ _ _ _) c
    exact of_eq (by simp only [ForcingDensityCode.body, ForcingDensityCode.data_rename, assign_old, assign_slot, C]) hData'
  exact of_eq (implication_rename test w z b G P r).symm
    (apply_transfer Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r C) D' H' (r P)
      (of_eq (transfer_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hi)) hD' hH'
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ _) (lift hF)) hp')

private theorem conjunction_at_record {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A B f b j R S G N X Y D H Z : Fin m)
    (d : Fin 7 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hG : Derives Γ (formulaCode w G z b))
    (hPair : Derives Γ (binaryCode 0 w X Y N))
    (hData : Derives Γ (ForcingDensityCode.data Reln w a A B f j N D d))
    (hH : Derives Γ (substituted w R S a f z b D H))
    (hZQ : Derives Γ (substituted w R S a f z b N Z))
    (hp : Derives Γ (implication test w z b G H))
    (hiX : Derives Γ (transfer Reln w z a A B f b j R S G X))
    (hiY : Derives Γ (transfer Reln w z a A B f b j R S G Y)) :
    Derives Γ (implication test w z b G Z) := by
  have hN := Derives.conjL (SyntaxMixedFormulaOutput.input_of_substituted hZ w R S a f z b N Z hw hZQ)
  have hXY := ForcingFormulaDiagram.binary_output hZ 0 w R S a f z b N X Y Z hw hPair hZQ
  refine eliminate_objects hZ 2 (fun r v => ForcingFormulaDiagram.binaryData 0
    (r w) (r R) (r S) (r a) (r f) (r z) (r b) (r X) (r Y) (r Z) (v 0) (v 1))
    hXY (implication test w z b G Z) ?_
  intro l Δ r v hZ1 lift h
  have hw1 := of_eq (omega_rename _ _) (lift hw)
  have hz1 := of_eq (empty_rename _ _) (lift hz)
  have hG1 := of_eq (formulaCode_rename _ _ _ _ _) (lift hG)
  have hX := Derives.conjL (.conjR h)
  have hY := Derives.conjR (.conjR h)
  have child (right : Bool)
      (hi : Derives Γ (transfer Reln w z a A B f b j R S G (if right then Y else X)))
      (hq : Derives Δ (substituted (r w) (r R) (r S) (r a) (r f) (r z) (r b)
        (if right then r Y else r X) (if right then v 1 else v 0))) :
      Derives Δ (implication test (r w) (r z) (r b) (r G) (if right then v 1 else v 0)) := by
    have hi1 : Derives Δ (transfer Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b)
        (r j) (r R) (r S) (r G) (if right then r Y else r X)) := by
      cases right <;> exact of_eq (transfer_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hi)
    exact child_at_queries hZ1 Reln right (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S)
      (r G) (r N) (r X) (r Y) (r D) (r H) (v 0) (v 1) (r ∘ d) hw1 hz1
      (of_eq (successor_rename _ _ _) (lift hA)) (of_eq (successor_rename _ _ _) (lift hB))
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hN)) hG1 (of_eq (binaryCode_rename _ _ _ _ _ _) (lift hPair))
      (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ r) (lift hData))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ _) (lift hH))
      (of_eq (implication_rename _ _ _ _ _ _ _) (lift hp)) hi1 hq
  exact of_eq (implication_rename test w z b G Z r).symm
    (ForcingProofContext.join hZ1 test (r w) (r z) (r b) (r G) (v 0) (v 1) (r Z) hw1 hz1 hG1
      (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hX)
      (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hY) (.conjL h)
      (child false hiX hX) (child true hiY hY))


private theorem conjunction_from_compiled {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A B f b j R S G N X Y D H Z : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hG : Derives Γ (formulaCode w G z b))
    (hPair : Derives Γ (binaryCode 0 w X Y N))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hH : Derives Γ (substituted w R S a f z b D H))
    (hZQ : Derives Γ (substituted w R S a f z b N Z))
    (hp : Derives Γ (implication test w z b G H))
    (hiX : Derives Γ (transfer Reln w z a A B f b j R S G X))
    (hiY : Derives Γ (transfer Reln w z a A B f b j R S G Y)) :
    Derives Γ (implication test w z b G Z) := by
  refine eliminate_objects hZ 7 (fun r d => ForcingDensityCode.data Reln
    (r w) (r a) (r A) (r B) (r f) (r j) (r N) (r D) d) hD (implication test w z b G Z) ?_
  intro l Δ r d hZ1 lift hData
  exact of_eq (implication_rename test w z b G Z r).symm
    (conjunction_at_record hZ1 Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j)
      (r R) (r S) (r G) (r N) (r X) (r Y) (r D) (r H) (r Z) d
      (of_eq (omega_rename _ _) (lift hw)) (of_eq (empty_rename _ _) (lift hz))
      (of_eq (successor_rename _ _ _) (lift hA)) (of_eq (successor_rename _ _ _) (lift hB))
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hG)) (of_eq (binaryCode_rename _ _ _ _ _ _) (lift hPair))
      hData (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ _) (lift hH))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ _) (lift hZQ))
      (of_eq (implication_rename _ _ _ _ _ _ _) (lift hp))
      (of_eq (transfer_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hiX))
      (of_eq (transfer_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hiY)))

/-- The object-language induction step for the original conjunction branch.
The two premises are universally quantified object induction hypotheses. -/
theorem conjunction {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A B f b j R S G N X Y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hG : Derives Γ (formulaCode w G z b))
    (hPair : Derives Γ (binaryCode 0 w X Y N))
    (hiX : Derives Γ (transfer Reln w z a A B f b j R S G X))
    (hiY : Derives Γ (transfer Reln w z a A B f b j R S G Y)) :
    Derives Γ (transfer Reln w z a A B f b j R S G N) := by
  refine intro_transfer hZ Reln w z a A B f b j R S G N ?_
  intro l Δ r D H Z hZ1 lift hD hH hZQ hp
  exact conjunction_from_compiled hZ1 Reln (r w) (r z) (r a) (r A) (r B)
    (r f) (r b) (r j) (r R) (r S) (r G) (r N) (r X) (r Y) D H Z
    (of_eq (omega_rename _ _) (lift hw)) (of_eq (empty_rename _ _) (lift hz))
    (of_eq (successor_rename _ _ _) (lift hA)) (of_eq (successor_rename _ _ _) (lift hB))
    (of_eq (formulaCode_rename _ _ _ _ _) (lift hG)) (of_eq (binaryCode_rename _ _ _ _ _ _) (lift hPair))
    hD hH hZQ hp
    (of_eq (transfer_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hiX))
    (of_eq (transfer_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hiY))

/-- Density transfer on every genuine forcing compiler output of the same
source formula code. The typing premise is also an object formula. -/
def atSource {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f b j R S G n : Fin m) : Formula m :=
  (formulaCode w n a z).imp (.all
    ((ForcingCodeRecursion.compiled Reln Dom w.castSucc z.castSucc f.castSucc j.castSucc
      a.castSucc n.castSucc (Fin.last m)).imp
      (transfer Reln w.castSucc z.castSucc a.castSucc A.castSucc B.castSucc f.castSucc
        b.castSucc j.castSucc R.castSucc S.castSucc G.castSucc (Fin.last m))))

theorem atSource_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f b j R S G n : Fin m) (r : Fin m → Fin l) :
    (atSource Reln Dom w z a A B f b j R S G n).rename r =
      atSource Reln Dom (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r n) := by
  simp only [atSource, Formula.rename, formulaCode_rename, ForcingCodeRecursion.compiled_rename, transfer_rename,
    Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last]

def below {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f b j R S G n : Fin m) : Formula m := .all
  ((Formula.mem (Fin.last m) w.castSucc).imp ((Formula.mem (Fin.last m) n.castSucc).imp
    (atSource Reln Dom w.castSucc z.castSucc a.castSucc A.castSucc B.castSucc f.castSucc b.castSucc
      j.castSucc R.castSucc S.castSucc G.castSucc (Fin.last m))))

theorem below_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f b j R S G n : Fin m) (r : Fin m → Fin l) :
    (below Reln Dom w z a A B f b j R S G n).rename r =
      below Reln Dom (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r n) := by
  simp only [below, Formula.rename, atSource_rename, Formula.liftRen, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem below_at {k m} {Γ : Context m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f b j R S G n x X : Fin m)
    (hi : Derives Γ (below Reln Dom w z a A B f b j R S G n))
    (hx : Derives Γ (.mem x n)) (ht : Derives Γ (formulaCode w x a z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a x X)) :
    Derives Γ (transfer Reln w z a A B f b j R S G X) := by
  have hStep : Derives Γ ((Formula.mem x w).imp ((Formula.mem x n).imp (atSource Reln Dom w z a A B f b j R S G x))) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, atSource_rename, Fin.lastCases_castSucc,
      Fin.lastCases_last, id_eq]) (Derives.allE x hi)
  have h := Derives.impE (.impE (.impE hStep (.conjL (FormulaCodeProperties.guards w x a z ht))) hx) ht
  have hiX : Derives Γ ((ForcingCodeRecursion.compiled Reln Dom w z f j a x X).imp
      (transfer Reln w z a A B f b j R S G X)) :=
    of_eq (by simp only [Formula.instantiate, Formula.rename, ForcingCodeRecursion.compiled_rename, transfer_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]) (Derives.allE X h)
  exact .impE hiX hX

/-- Use the two actual lower source codes in the original conjunction compiler
step and consume the object induction hypothesis at each of them. -/
theorem conjunction_step {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z a A B C f b j R S G h n Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hG : Derives Γ (formulaCode w G z b)) (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hh : Derives Γ (ForcingCodeRecursion.graph Reln Dom w z f j h n))
    (hi : Derives Γ (below Reln Dom w z a A B f b j R S G n))
    (hc : Derives Γ (ForcingCodeStep.binary 0 Reln w z f j a A B C h n Q)) :
    Derives Γ (transfer Reln w z a A B f b j R S G Q) := by
  refine eliminate_objects hZ 4 (fun r v => ForcingCodeStep.binaryData 0 Reln (r w) (r z) (r f) (r j)
    (r a) (r A) (r B) (r C) (r h) (r n) (r Q) (v 0) (v 1) (v 2) (v 3)) hc
    (transfer Reln w z a A B f b j R S G Q) ?_
  intro l Δ r v hZ1 lift hd
  have hx := Derives.conjL (.conjR (.conjL hd))
  have hy := Derives.conjL (.conjR (.conjR (.conjL hd)))
  have hLower := of_eq (below_rename Reln Dom _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hi)
  have hn1 := of_eq (OrdinalSyntax.ordinal_rename n r) (lift hn)
  have hGraph := of_eq (ForcingCodeRecursion.graph_rename Reln Dom w z f j h n r) (lift hh)
  have hLeft := ForcingCodeRecursion.read_to_compiled hZ1 Reln Dom (r w) (r z) (r f) (r j) (r h) (r n) (r a)
    (v 0) (v 2) hn1 hx hGraph (.conjL (.conjR hd))
  have hRight := ForcingCodeRecursion.read_to_compiled hZ1 Reln Dom (r w) (r z) (r f) (r j) (r h) (r n) (r a)
    (v 1) (v 3) hn1 hy hGraph (.conjL (.conjR (.conjR hd)))
  have left := below_at Reln Dom (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r n)
    (v 0) (v 2) hLower hx (.conjL (.conjR (.conjR (.conjR (.conjL hd))))) hLeft
  have right := below_at Reln Dom (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r n)
    (v 1) (v 3) hLower hy (.conjR (.conjR (.conjR (.conjR (.conjL hd))))) hRight
  exact of_eq (transfer_rename Reln w z a A B f b j R S G Q r).symm
    (conjunction hZ1 Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r R) (r S) (r G) (r Q)
      (v 2) (v 3) (of_eq (omega_rename _ _) (lift hw)) (of_eq (empty_rename _ _) (lift hz))
      (of_eq (successor_rename _ _ _) (lift hA)) (of_eq (successor_rename _ _ _) (lift hB))
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hG)) (.conjL (.conjR (.conjR (.conjR hd)))) left right)


private def conjunctionInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f b j R S G h n Q : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((successor A a).conj ((successor B A).conj ((formulaCode w G z b).conj
    ((OrdinalSyntax.ordinal n).conj ((ForcingCodeRecursion.graph Reln Dom w z f j h n).conj
      ((below Reln Dom w z a A B f b j R S G n).conj (ForcingCodeStep.binary 0 Reln w z f j a A B C h n Q))))))))

def conjunctionSentence {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f b j R S G h n Q : Fin m) : Source.Sentence :=
  ((conjunctionInput Reln Dom w z a A B C f b j R S G h n Q).imp
    (transfer Reln w z a A B f b j R S G Q)).close

theorem conjunction_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f b j R S G h n Q : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (conjunctionSentence Reln Dom w z a A B C f b j R S G h n Q)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := conjunctionInput Reln Dom w z a A B C f b j R S G h n Q
  have hE : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have e1 := Derives.conjR hE
  have e2 := Derives.conjR e1
  have e3 := Derives.conjR e2
  have e4 := Derives.conjR e3
  have e5 := Derives.conjR e4
  have e6 := Derives.conjR e5
  have e7 := Derives.conjR e6
  exact conjunction_step (ZFContext.add (ZFContext.source_ZF m) E) Reln Dom w z a A B C f b j R S G h n Q
    (.conjL hE) (.conjL e1) (.conjL e2) (.conjL e3) (.conjL e4) (.conjL e5) (.conjL e6) (.conjL e7) (.conjR e7)

section Constants

open SyntaxNumeralSyntax (numeral numeral_rename)
open ForcingReflexiveImages (replacement replacement_rename)
open StructuralListFieldSyntax (field field_rename)

theorem truth_step {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z a A B C f b j R S G n N : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hn : Derives Γ (formulaCode w n a z)) (hG : Derives Γ (formulaCode w G z b))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 1 w Fin.elim0 n))
    (hN : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n N)) :
    Derives Γ (transfer Reln w z a A B f b j R S G N) := by
  refine intro_transfer hZ Reln w z a A B f b j R S G N ?_
  intro l Δ r _ _ Y hZ1 lift _ _ hY _
  have hc1 : Derives Δ (SyntaxNodeSyntax.constructor 0 1 (r w) Fin.elim0 (r n)) :=
    of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map]) (lift hc)
  exact ForcingSourceDensityConstant.truth_from_compiler hZ1 Reln Dom (r w) (r z) (r a) (r A) (r B) (r C)
    (r f) (r j) (r n) (r N) (r b) (r R) (r S) Y (r G)
    (of_eq (omega_rename _ _) (lift hw)) (of_eq (empty_rename _ _) (lift hz))
    (of_eq (formulaCode_rename _ _ _ _ _) (lift hn))
    (of_eq (successor_rename _ _ _) (lift hA)) (of_eq (successor_rename _ _ _) (lift hB))
    (of_eq (successor_rename _ _ _) (lift hC)) hc1
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hN))
    hY (of_eq (formulaCode_rename _ _ _ _ _) (lift hG))

/-- The original falsum induction case, with the original compiler and
the actual runtime at which the reflexive witness is selected. -/
private theorem falsum_step_from_reflexive_query {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f b j R S Base carrierIndex carrier Extra A1 A2 A3 Cr Bd Refl Pre n N : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U F P : Fin 3 → Fin m) (I : Fin 5 → Fin m) (Ds : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b (P 1)))
    (hG : Derives Γ (formulaCode w (layout 3) z b))
    (hIndex : Derives Γ (numeral k carrierIndex))
    (hf : Derives Γ (numeral (k+2) f)) (hj : Derives Γ (numeral (k+1) j))
    (hUpdate : Derives Γ (replacement w f z b Base j (P 1) S))
    (hV : Derives Γ (field w Base carrierIndex carrier))
    (hA1 : Derives Γ (numeral 1 A1)) (hA2 : Derives Γ (numeral 2 A2))
    (hRow : Derives Γ (ForcingPreorderLeaves.data test Reln w z A1 A2 A3 f b Cr Bd Base Refl Pre raw Gb H U F P I Ds))
    (hRun : Derives Γ (substituted w Bd Base z f z b (raw 1) Refl))
    (hExtra : Derives Γ (formulaCode w Extra z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (hn : Derives Γ (formulaCode w n a z))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 n))
    (hN : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n N)) :
    Derives Γ (transfer Reln w z a A B f b j R S (layout 3) N) := by
  have he := ForcingCodeUnary.nullary hZ false Reln Dom w z f j a A B C n N hw hn hA hB hC hc hN
  let Ctor := SyntaxNodeSyntax.constructor 0 0 w.castSucc Fin.elim0 (Fin.last m)
  have eval (q : Fin m) : Ctor.instantiate q = SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 q := by
    simp only [Ctor, Formula.instantiate, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  have hN0 := of_eq (eval N) (.eqSubst Ctor (eq_symm he) (of_eq (eval n).symm hc))
  refine intro_transfer hZ Reln w z a A B f b j R S (layout 3) N ?_
  intro l Δ r D E Y hZ1 lift hD hE hY hp
  have hN1 : Derives Δ (SyntaxNodeSyntax.constructor 0 0 (r w) Fin.elim0 (r N)) :=
    of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map]) (lift hN0)
  exact ForcingDensityGuards.falsum_from_reflexive_query hZ1 Reln (r w) (r z) (r a) (r A) (r B) (r f)
    (r b) (r j) (r R) (r S) (r Base) (r carrierIndex) (r carrier) (r Extra) (r A1) (r A2) (r A3)
    (r Cr) (r Bd) (r Refl) (r Pre) D E (r N) Y (r ∘ raw) (r ∘ Gb) (r ∘ H) (r ∘ layout)
    (r ∘ U) (r ∘ F) (r ∘ P) (r ∘ I) (r ∘ Ds)
    (of_eq (omega_rename _ _) (lift hw)) (of_eq (empty_rename _ _) (lift hz))
    (of_eq (successor_rename _ _ _) (lift hA)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ _) (lift ht))
    (of_eq (formulaCode_rename _ _ _ _ _) (lift hG))
    (of_eq (numeral_rename _ _ _) (lift hIndex)) (of_eq (numeral_rename _ _ _) (lift hf))
    (of_eq (numeral_rename _ _ _) (lift hj))
    (of_eq (replacement_rename _ _ _ _ _ _ _ _ _) (lift hUpdate)) (of_eq (field_rename _ _ _ _ _) (lift hV))
    (of_eq (numeral_rename _ _ _) (lift hA1)) (of_eq (numeral_rename _ _ _) (lift hA2))
    (of_eq (ForcingPreorderLeaves.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hRow))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ _) (lift hRun))
    (of_eq (formulaCode_rename _ _ _ _ _) (lift hExtra))
    (of_eq (ForcingProofContext.layoutData_rename _ _ _ _ _ _ _ _) (lift hLayout)) hN1 (.conjI hD hE) hp hY

theorem falsum_step {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f b j R S Base carrierIndex carrier Extra A1 A2 A3 Cr Bd Refl Pre n N : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U F P : Fin 3 → Fin m) (I : Fin 5 → Fin m) (Ds : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b (P 1)))
    (hG : Derives Γ (formulaCode w (layout 3) z b))
    (hIndex : Derives Γ (numeral k carrierIndex))
    (hf : Derives Γ (numeral (k+2) f)) (hj : Derives Γ (numeral (k+1) j))
    (hUpdate : Derives Γ (replacement w f z b Base j (P 1) S))
    (hV : Derives Γ (field w Base carrierIndex carrier))
    (hA1 : Derives Γ (numeral 1 A1)) (hA2 : Derives Γ (numeral 2 A2))
    (hRow : Derives Γ (ForcingPreorderLeaves.data test Reln w z A1 A2 A3 f b Cr Bd Base Refl Pre raw Gb H U F P I Ds))
    (hTarget : Derives Γ (ForcingPreorderInstances.targetData test w z f b Cr Bd Base
      (raw 0) (raw 1) (raw 2) P Pre Refl (U 0)))
    (hExtra : Derives Γ (formulaCode w Extra z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (hn : Derives Γ (formulaCode w n a z))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 n))
    (hN : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n N)) :
    Derives Γ (transfer Reln w z a A B f b j R S (layout 3) N) :=
  falsum_step_from_reflexive_query hZ Reln Dom w z a A B C f b j R S Base carrierIndex carrier Extra A1 A2 A3 Cr Bd Refl Pre n N
    raw Gb H layout U F P I Ds hw hz hA hB hC ht hG hIndex hf hj hUpdate hV hA1 hA2 hRow
    (.conjL (.conjR (.conjR (.conjR hTarget)))) hExtra hLayout hn hc hN


/-- Consume the existing global runtime. The actual current-condition update
is already retained there; read the reflexive query and the carrier field
from its original preorder and substitution records. -/
theorem falsum_step_from_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hn : Derives Γ (formulaCode w n a z))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 n))
    (hN : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n N)) :
    Derives Γ (transfer Reln w z a A B f b j T SNew (layout 3) N) := by
  let row : Fin 24 → Fin m := fun i => rows (i.castAdd 24)
  let Gb := ForcingMemberRows.backgroundFields row
  let H := ForcingMemberRows.leafFields row
  let U := ForcingMemberRows.nativeFields (U0 0) row
  let F := ForcingMemberRows.proofFields row
  let I := ForcingMemberRows.tailFields row
  let Ds := ForcingMemberRows.prefixFields row
  have hGlobal := Derives.conjL hr
  have hRows := Derives.conjL (.conjL hGlobal)
  have hBasis := Derives.conjL hRows
  have hRow : Derives Γ (ForcingPreorderLeaves.data test Reln w z A1 A2 A3 f b (Cr 0) R S
      (Refl 0) (Pre 0) raw Gb H U F (P 0) I Ds) :=
    .conjL (.conjR hRows)
  have hFresh := Derives.conjL (.conjL (.conjR hGlobal))
  have hz := Derives.conjL hFresh
  have hImages := Derives.conjL (.conjR (.conjR hFresh))
  have hw := Derives.conjL (.conjL hImages)
  have hBase := Derives.conjR (.conjR (.conjR (.conjL hImages)))
  have hOldPre := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hFresh)))))
  have hCore := Derives.conjL (.conjL (.conjR hRow))
  have hAnd : Derives Γ (binaryCode 0 w (Refl 0) (U0 0) (Pre 0)) := .conjL (.conjR hCore)
  have hRun := ForcingPreorderInstances.reflexive_query hZ Reln w z A1 A2 A3 f b R S (Pre 0) (Refl 0) (U0 0)
    raw hw (.conjL hRow) hOldPre hAnd
  have hf : Derives Γ (numeral (k+2) f) := .conjL (.conjR (.conjR (.conjR (.conjR hBasis))))
  have hK : Derives Γ (numeral k K) := .conjL (.conjR (.conjR (.conjR hBasis)))
  have hAux := Derives.conjR hr
  have hj : Derives Γ (numeral (k+1) j) := .conjL (.conjR hAux)
  have hUpdate : Derives Γ (replacement w f z b S j (P 0 1) SNew) := .conjR (.conjR (.conjR hAux))
  have hExtra : Derives Γ (formulaCode w Extra z b) := .conjL (.conjR (.conjR hGlobal))
  have hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra (Pre 0) H layout) :=
    .conjR (.conjR (.conjR hGlobal))
  have hG := Derives.conjR (.conjL (.conjR (.conjR (.conjR hLayout))))
  have ht := ForcingRelationWeakening.row_term test Reln w z A1 A2 A3 f b (Cr 0) R S (Refl 0) (Pre 0)
    (U0 0) raw (P 0) row hRow 1
  have hKf : Derives Γ (.mem K f) := SyntaxNumeralMembers.index_member hZ (k+2) (Fin.last k).castSucc f K hf hK
  have hKw := StructuralListTraceOrder.member_member hZ w K f hw (.conjL hBase) hKf
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (field (r w) (r S) (r K) (v 0)))
    (StructuralListFieldValues.exists_value hZ w S K hw hKw) (transfer Reln w z a A B f b j T SNew (layout 3) N) ?_
  intro l Δ r v hZ1 lift hField
  have hc1 : Derives Δ (SyntaxNodeSyntax.constructor 0 0 (r w) Fin.elim0 (r n)) :=
    of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map]) (lift hc)
  exact of_eq (transfer_rename Reln w z a A B f b j T SNew (layout 3) N r).symm
    (falsum_step_from_reflexive_query hZ1 Reln Dom (r w) (r z) (r a) (r A) (r B) (r C) (r f) (r b)
      (r j) (r T) (r SNew) (r S) (r K) (v 0) (r Extra) (r A1) (r A2) (r A3)
      (r (Cr 0)) (r R) (r (Refl 0)) (r (Pre 0)) (r n) (r N)
      (r ∘ raw) (r ∘ Gb) (r ∘ H) (r ∘ layout) (r ∘ U) (r ∘ F) (r ∘ P 0) (r ∘ I) (r ∘ Ds)
      (of_eq (omega_rename _ _) (lift hw)) (of_eq (empty_rename _ _) (lift hz))
      (of_eq (successor_rename _ _ _) (lift hA)) (of_eq (successor_rename _ _ _) (lift hB))
      (of_eq (successor_rename _ _ _) (lift hC)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ _) (lift ht))
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hG)) (of_eq (numeral_rename _ _ _) (lift hK))
      (of_eq (numeral_rename _ _ _) (lift hf)) (of_eq (numeral_rename _ _ _) (lift hj))
      (of_eq (replacement_rename _ _ _ _ _ _ _ _ _) (lift hUpdate)) (.conjR hField)
      (of_eq (numeral_rename _ _ _) (lift (.conjL (.conjR hBasis))))
      (of_eq (numeral_rename _ _ _) (lift (.conjL (.conjR (.conjR hBasis)))))
      (of_eq (ForcingPreorderLeaves.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hRow))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ _) (lift hRun))
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hExtra))
      (of_eq (ForcingProofContext.layoutData_rename _ _ _ _ _ _ _ _) (lift hLayout))
      (of_eq (formulaCode_rename _ _ _ _ _) (lift hn)) hc1
      (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hN)))


private def falsumRuntimeInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Formula m :=
  (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra
    raw images Cr Refl Pre U0 P rows layout).conj
    ((successor A a).conj ((successor B A).conj ((successor C B).conj ((formulaCode w n a z).conj
      ((SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 n).conj (ForcingCodeRecursion.compiled Reln Dom w z f j a n N))))))

def falsumSentence {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Source.Sentence :=
  ((falsumRuntimeInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n N
    raw images Cr Refl Pre U0 P rows layout).imp
      (transfer Reln w z a A B f b j T SNew (layout 3) N)).close

theorem falsum_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (falsumSentence Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n N
        raw images Cr Refl Pre U0 P rows layout)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := falsumRuntimeInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n N
    raw images Cr Refl Pre U0 P rows layout
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  exact falsum_step_from_runtime (ZFContext.add (ZFContext.source_ZF m) E) Reln Dom w z a f j b Big R S T SOld SNew
    A1 A2 A3 K Extra A B C n N raw images Cr Refl Pre U0 P rows layout
    (.conjL h) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5) (.conjR h5)

end Constants

section Atoms

/-- The member and equality constructors satisfy the original source density
induction predicate for every actual compiler output and density query. -/
theorem atomic_step_from_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n symbol x y : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hCase : Derives Γ (ForcingSourceMono.atomAt equality w a z symbol x y n)) :
    Derives Γ (atSource Reln Dom w z a A B f b j T SNew (layout 3) n) := by
  have hGlobal := Derives.conjL hr
  have hFresh := Derives.conjL (.conjL (.conjR hGlobal))
  have hw : Derives Γ (omega w) := .conjL (.conjL (.conjL (.conjR (.conjR hFresh))))
  unfold atSource
  apply Derives.impI
  apply Derives.allI
  apply Derives.impI
  let H := formulaCode w n a z
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let F := Fin.last m
  let E := ForcingCodeRecursion.compiled Reln Dom (r w) (r z) (r f) (r j) (r a) (r n) F
  let Δ := Context.add E (Context.image Formula.raise (Context.add H Γ))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hH : Derives (Context.add H Γ) H := .hyp (Or.inl rfl)
  have lift {J : Formula m} (h : Derives Γ J) : Derives Δ (J.rename r) := under (add h H) E
  have hZ1 := ZFContext.under (ZFContext.add hZ H) E
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hN := FormulaCodeProperties.guards (r w) (r n) (r a) (r z)
    (of_eq (formulaCode_rename w n a z r) (under hH E))
  have hCase1 := of_eq (ForcingSourceMono.atomAt_rename equality w a z symbol x y n r) (lift hCase)
  have hAtomic : Derives Δ (SyntaxAtomSyntax.atomic (r w) (r a) (r z) (r n)) := by
    cases equality
    · exact .disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ hCase1))
    · exact .disjR (.disjR (SyntaxAtomLogic.intro_equality _ _ _ _ _ _ hCase1))
  have hCode := ForcingCodeUnary.atomic hZ1 Reln Dom (r w) (r z) (r f) (r j) (r a) (r A) (r B) (r C) (r n) F
    hw1 (.conjL hN) (of_eq (successor_rename A a r) (lift hA)) (of_eq (successor_rename B A r) (lift hB))
    (of_eq (successor_rename C B r) (lift hC)) hAtomic hE
  have hAtom : Derives Δ (ForcingAtomicCode.compiled equality Reln (r w) (r a) (r x) (r y) F) := by
    cases equality
    · exact ForcingAtomCode.member_output hZ1 Reln (r w) (r a) (r z) (r n) (r symbol) (r x) (r y) F hw1 hCase1 hCode
    · exact ForcingAtomCode.equal_output hZ1 Reln (r w) (r a) (r z) (r n) (r x) (r y) F hw1 hCase1 hCode
  have hx : Derives Δ (SyntaxTermSyntax.term (r w) (r a) (r z) (r x)) := by
    cases equality
    · exact .conjL (.conjR (.conjL hCase1))
    · exact .conjL (.conjL hCase1)
  have hy : Derives Δ (SyntaxTermSyntax.term (r w) (r a) (r z) (r y)) := by
    cases equality
    · exact .conjR (.conjR (.conjL hCase1))
    · exact .conjR (.conjL hCase1)
  refine intro_transfer hZ1 Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r T) (r SNew) (r (layout 3)) F ?_
  intro l Ξ s D E' Y hZ2 move hD hE' hY hProof
  let p := s ∘ r
  have carry {J : Formula m} (h : Derives Γ J) : Derives Ξ (J.rename p) :=
    of_eq (SourceAlgebra.rename_comp J r s) (move (lift h))
  exact ForcingAtomicDenseTemplate.transfer_from_new_query hZ2 equality Reln
    (p w) (p z) (p a) (p f) (p j) (p b) (p Big) (p R) (p S) (p T) (p SOld) (p SNew)
    (p A1) (p A2) (p A3) (p K) (p Extra) (p x) (p y) (s F) Y (p A) (p B) D E'
    (p ∘ raw) (p ∘ images) (p ∘ Cr) (p ∘ Refl) (p ∘ Pre) (p ∘ U0)
    (fun i j => p (P i j)) (p ∘ rows) (p ∘ layout)
    (of_eq (ForcingRawModalBody.globalModalInput_rename test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout p) (carry hr))
    (of_eq (successor_rename A a p) (carry hA)) (of_eq (successor_rename B A p) (carry hB))
    (of_eq (SyntaxTermSyntax.term_rename (r w) (r a) (r z) (r x) s) (move hx))
    (of_eq (SyntaxTermSyntax.term_rename (r w) (r a) (r z) (r y) s) (move hy))
    (of_eq (ForcingAtomicCode.compiled_rename equality Reln (r w) (r a) (r x) (r y) F s) (move hAtom))
    hY hD hE' hProof

private def atomicRuntimeInput {k m} (equality : Bool) (Reln : Formula (k+2))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n symbol x y : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Formula m :=
  (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra
    raw images Cr Refl Pre U0 P rows layout).conj
    ((successor A a).conj ((successor B A).conj ((successor C B).conj
      (ForcingSourceMono.atomAt equality w a z symbol x y n))))

def atomicSentence {k m} (equality : Bool) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n symbol x y : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Source.Sentence :=
  ((atomicRuntimeInput equality Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n symbol x y
    raw images Cr Refl Pre U0 P rows layout).imp
      (atSource Reln Dom w z a A B f b j T SNew (layout 3) n)).close

theorem atomic_kernel_certificate {k m} (equality : Bool) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n symbol x y : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (atomicSentence equality Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n symbol x y
        raw images Cr Refl Pre U0 P rows layout)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := atomicRuntimeInput equality Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n symbol x y
    raw images Cr Refl Pre U0 P rows layout
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  exact atomic_step_from_runtime (ZFContext.add (ZFContext.source_ZF m) E) equality Reln Dom w z a f j b Big R S T SOld SNew
    A1 A2 A3 K Extra A B C n symbol x y raw images Cr Refl Pre U0 P rows layout
    (.conjL h) (.conjL h1) (.conjL h2) (.conjL h3) (.conjR h3)

end Atoms


private structure WitnessRuntimeArgs (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  f : Fin m
  j : Fin m
  b : Fin m
  B : Fin m
  R : Fin m
  S : Fin m
  T : Fin m
  Old : Fin m
  New : Fin m
  A1 : Fin m
  A2 : Fin m
  A3 : Fin m
  K : Fin m
  C : Fin m
  Extra : Fin m
  q : Fin m
  r : Fin m
  raw : Fin 16 → Fin m

private def WitnessRuntimeArgs.map {m l} (p : WitnessRuntimeArgs m) (ρ : Fin m → Fin l) : WitnessRuntimeArgs l :=
  ⟨ρ p.w, ρ p.z, ρ p.a, ρ p.f, ρ p.j, ρ p.b, ρ p.B, ρ p.R, ρ p.S, ρ p.T, ρ p.Old, ρ p.New,
    ρ p.A1, ρ p.A2, ρ p.A3, ρ p.K, ρ p.C, ρ p.Extra, ρ p.q, ρ p.r, ρ ∘ p.raw⟩

private def WitnessRuntimeArgs.terms {m} (p : WitnessRuntimeArgs m) : Fin 3 → Fin m :=
  Fin.cases p.r (SyntaxAtomSyntax.two p.r p.q)

private theorem WitnessRuntimeArgs.terms_map {m l} (p : WitnessRuntimeArgs m) (ρ : Fin m → Fin l) :
    ρ ∘ p.terms = (p.map ρ).terms := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun e => e.elim0) k) j) i

private structure WitnessRuntimeInput {k m} (Γ : Context m) (Reln : Formula (k+2))
    (p : WitnessRuntimeArgs m) : Prop where
  omega : Derives Γ (omega p.w)
  zero : Derives Γ (SyntaxNumeralSyntax.numeral 0 p.z)
  one : Derives Γ (SyntaxNumeralSyntax.numeral 1 p.A1)
  two : Derives Γ (SyntaxNumeralSyntax.numeral 2 p.A2)
  three : Derives Γ (SyntaxNumeralSyntax.numeral 3 p.A3)
  free : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) p.f)
  carrier : Derives Γ (SyntaxNumeralSyntax.numeral k p.K)
  condition : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) p.j)
  boundSuccessor : Derives Γ (successor p.C p.z)
  freshSuccessor : Derives Γ (successor p.B p.b)
  emptyBound : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.z p.z p.b p.R)
  freeBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.f p.z p.b p.S)
  names : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T)
  older : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j p.q p.Old)
  newer : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.b p.S p.j p.r p.New)
  extra : Derives Γ (formulaCode p.w p.Extra p.z p.b)
  terms : ∀ i, Derives Γ (SyntaxTermSyntax.term p.w p.z p.b (p.terms i))
  raw : Derives Γ (ForcingPreorderCode.rawData Reln p.w p.z p.A1 p.A2 p.A3 p.f p.raw)

private theorem WitnessRuntimeInput.map {k m l} {Γ : Context m} {Δ : Context l}
    {Reln : Formula (k+2)} {p : WitnessRuntimeArgs m} (h : WitnessRuntimeInput Γ Reln p)
    (ρ : Fin m → Fin l) (lift : ∀ {F}, Derives Γ F → Derives Δ (F.rename ρ)) :
    WitnessRuntimeInput Δ Reln (p.map ρ) := by
  constructor
  · exact of_eq (omega_rename _ _) (lift h.omega)
  · exact of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift h.zero)
  · exact of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift h.one)
  · exact of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift h.two)
  · exact of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift h.three)
  · exact of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift h.free)
  · exact of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift h.carrier)
  · exact of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift h.condition)
  · exact of_eq (successor_rename _ _ _) (lift h.boundSuccessor)
  · exact of_eq (successor_rename _ _ _) (lift h.freshSuccessor)
  · exact of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ _) (lift h.emptyBound)
  · exact of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ _) (lift h.freeBase)
  · exact of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ _) (lift h.names)
  · exact of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ _) (lift h.older)
  · exact of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ _) (lift h.newer)
  · exact of_eq (formulaCode_rename _ _ _ _ _) (lift h.extra)
  · intro i
    have e := congrFun (WitnessRuntimeArgs.terms_map p ρ) i
    exact of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ |>.trans (congrArg (SyntaxTermSyntax.term (ρ p.w) (ρ p.z) (ρ p.b)) e))
      (lift (h.terms i))
  · exact of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ _) (lift h.raw)

private def witnessFreshTerms {m} (u : Fin 6 → Fin m) : Fin 3 → Fin m :=
  Fin.cases (u 0) (SyntaxAtomSyntax.two (u 1) (u 2))

private def witnessRowTerms {m} (p : WitnessRuntimeArgs m) (u : Fin 6 → Fin m) : Fin 2 → Fin 3 → Fin m :=
  Fin.cases p.terms (fun _ => witnessFreshTerms u)

private def witnessScopes {m} (p : WitnessRuntimeArgs m) : Fin 2 → Fin m := fun _ => p.C

private def witnessRefl {m} (t : Fin 3 → Fin m) (u : Fin 6 → Fin m) : Fin 2 → Fin m :=
  SyntaxAtomSyntax.two (t 1) (u 4)
private def witnessPre {m} (t : Fin 3 → Fin m) (u : Fin 6 → Fin m) : Fin 2 → Fin m :=
  SyntaxAtomSyntax.two (t 0) (u 3)
private def witnessTail {m} (t : Fin 3 → Fin m) (u : Fin 6 → Fin m) : Fin 2 → Fin m :=
  SyntaxAtomSyntax.two (t 2) (u 5)

private theorem witnessRowTerms_map {m l} (p : WitnessRuntimeArgs m) (u : Fin 6 → Fin m) (ρ : Fin m → Fin l) :
    (fun s j => ρ (witnessRowTerms p u s j)) = witnessRowTerms (p.map ρ) (ρ ∘ u) := by
  funext s j
  refine Fin.cases ?_ (fun _ => ?_) s
  · exact congrFun (WitnessRuntimeArgs.terms_map p ρ) j
  · exact Fin.cases rfl (fun i => Fin.cases rfl (fun k => Fin.cases rfl (fun e => e.elim0) k) i) j

private def WitnessRuntimeArgs.runtime {k m} (p : WitnessRuntimeArgs m) (Reln : Formula (k+2))
    (t : Fin 3 → Fin m) (u : Fin 6 → Fin m) (images : Fin 10 → Fin m) (rows : Fin 48 → Fin m)
    (layout : Fin 6 → Fin m) : Formula m :=
  ForcingRawModalBody.globalModalInput test Reln p.w p.z p.a p.f p.j p.b p.B p.R p.S p.T p.Old p.New
    p.A1 p.A2 p.A3 p.K p.Extra p.raw images (witnessScopes p) (witnessRefl t u) (witnessPre t u)
    (witnessTail t u) (witnessRowTerms p u) rows layout

private def WitnessRuntimeArgs.assembled {k m} (p : WitnessRuntimeArgs m) (Reln : Formula (k+2))
    (t : Fin 3 → Fin m) (u : Fin 6 → Fin m) (images : Fin 10 → Fin m) (rows : Fin 48 → Fin m)
    (layout : Fin 6 → Fin m) : Formula m :=
  (p.runtime Reln t u images rows layout).conj
    (substituted p.w p.R p.S p.z p.f p.z p.b (p.raw 0) (t 0))

private theorem at_witness_rows {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {Reln : Formula (k+2)} {p : WitnessRuntimeArgs m} (h : WitnessRuntimeInput Γ Reln p)
    (t : Fin 3 → Fin m) (u : Fin 6 → Fin m) (images : Fin 10 → Fin m) (rows : Fin 48 → Fin m)
    (hOld : Derives Γ (ForcingPreorderInstances.targetData test p.w p.z p.f p.b p.C p.R p.S
      (p.raw 0) (p.raw 1) (p.raw 2) p.terms (t 0) (t 1) (t 2)))
    (hFresh : Derives Γ (ForcingFreshPreorder.data test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b p.C p.B p.R p.S
      p.r p.q (t 0) p.raw images u))
    (hRows : Derives Γ (ForcingMemberRows.data test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b p.B p.R p.S p.K
      p.raw images (witnessScopes p) (witnessRefl t u) (witnessPre t u) (witnessTail t u) (witnessRowTerms p u) rows))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (layout : Fin 6 → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename ρ)) →
      Derives Δ ((p.map ρ).assembled Reln (ρ ∘ t) (ρ ∘ u) (ρ ∘ images) (ρ ∘ rows) layout) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  let row : Fin 24 → Fin m := fun i => rows (i.castAdd 24)
  let H := ForcingMemberRows.leafFields row
  let V := ForcingMemberRows.prefixFields row
  have hOldRow := Derives.conjL (.conjR hRows)
  have hQuery := Derives.conjR (.conjR (.conjR (.conjR hOldRow)))
  have hType (i : Fin 5) : Derives Γ (formulaCode p.w (H i.castSucc) p.z p.b) :=
    SyntaxMixedFormulaJudgment.target_type p.w (V 2) p.S p.A3 p.f p.z p.b _ _
      (ForcingPreorderLeaves.leaf_at p.w (V 2) p.S p.A3 p.f p.z p.b p.raw H
        (ForcingMemberRows.tailFields row) i.castSucc hQuery)
  have hLayout := ForcingProofContext.layout_from_typed hZ p.w p.z p.b p.Extra (t 0) H h.omega h.extra
    (.conjL hOld) hType
  refine eliminate_objects hZ 6 (fun ρ layout => ForcingProofContext.layoutData (ρ p.w) (ρ p.z) (ρ p.b)
    (ρ p.Extra) (ρ (t 0)) (ρ ∘ H) layout) hLayout out ?_
  intro l Δ ρ layout hZ1 lift hLayout1
  let p1 := p.map ρ
  have h1 := h.map ρ lift
  have hRows1 : Derives Δ (ForcingMemberRows.data test Reln p1.w p1.z p1.A1 p1.A2 p1.A3 p1.f p1.b p1.B
      p1.R p1.S p1.K p1.raw (ρ ∘ images) (witnessScopes p1) (witnessRefl (ρ ∘ t) (ρ ∘ u))
      (witnessPre (ρ ∘ t) (ρ ∘ u)) (witnessTail (ρ ∘ t) (ρ ∘ u)) (witnessRowTerms p1 (ρ ∘ u)) (ρ ∘ rows)) :=
    of_eq (by simp only [ForcingMemberRows.data_rename, witnessRowTerms_map, witnessScopes, witnessRefl,
    witnessPre, witnessTail, SyntaxAtomSyntax.two_map, p1, WitnessRuntimeArgs.map, Function.comp_apply]; rfl)
    (lift hRows)
  have hFresh1 := of_eq (ForcingFreshPreorder.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ) (lift hFresh)
  have eH : ρ ∘ H = ForcingMemberRows.leafFields (fun i : Fin 24 => ρ (rows (i.castAdd 24))) := by
    funext ⟨i, hi⟩
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [eH] at hLayout1
  have hRuntime : Derives Δ (p1.runtime Reln (ρ ∘ t) (ρ ∘ u) (ρ ∘ images) (ρ ∘ rows) layout) :=
    .conjI (.conjI (.conjI hRows1 h1.three) (.conjI hFresh1 (.conjI h1.extra hLayout1)))
      (.conjI h1.names (.conjI h1.condition (.conjI h1.older h1.newer)))
  exact use ρ layout hZ1 lift (.conjI hRuntime
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ _) (lift (.conjL (.conjR hOld)))))


private theorem witness_proof_output {m} {Γ : Context m}
    (w z b G A B : Fin m) (e : Derives Γ (.equal A B))
    (h : Derives Γ (implication test w z b G A)) :
    Derives Γ (implication test w z b G B) := by
  let P := implication test w.castSucc z.castSucc b.castSucc G.castSucc (Fin.last m)
  exact of_eq (by simp only [P, Formula.instantiate, implication_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst P e (of_eq (by simp only [P, Formula.instantiate, implication_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h))

private theorem witness_layout_from_proofs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b J Extra Pre : Fin m) (H layout : Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hJ : Derives Γ (formulaCode w J z b)) (hExtra : Derives Γ (formulaCode w Extra z b))
    (hPre : Derives Γ (formulaCode w Pre z b))
    (hR : Derives Γ (formulaCode w (H 1) z b)) (hQ : Derives Γ (formulaCode w (H 2) z b))
    (hOrder : Derives Γ (formulaCode w (H 4) z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (pExtra : Derives Γ (implication test w z b J Extra))
    (pPre : Derives Γ (implication test w z b J Pre))
    (pR : Derives Γ (implication test w z b J (H 1)))
    (pQ : Derives Γ (implication test w z b J (H 2)))
    (pOrder : Derives Γ (implication test w z b J (H 4))) :
    Derives Γ (implication test w z b J (layout 3)) := by
  have h0 := Derives.conjL hLayout
  have h1 := Derives.conjL (.conjR hLayout)
  have h2 := Derives.conjL (.conjR (.conjR hLayout))
  have h3 := Derives.conjL (.conjR (.conjR (.conjR hLayout)))
  have p0 := ForcingProofContext.join hZ test w z b J (H 2) (H 4) (layout 0)
    hw hz hJ hQ hOrder (.conjL h0) pQ pOrder
  have p1 := ForcingProofContext.join hZ test w z b J (H 1) (layout 0) (layout 1)
    hw hz hJ hR (.conjR h0) (.conjL h1) pR p0
  have p2 := ForcingProofContext.join hZ test w z b J Pre (layout 1) (layout 2)
    hw hz hJ hPre (.conjR h1) (.conjL h2) pPre p1
  exact ForcingProofContext.join hZ test w z b J Extra (layout 2) (layout 3)
    hw hz hJ hExtra (.conjR h2) (.conjL h3) pExtra p2

-- Generate the two rows and their layout from the shared runtime inputs.
private theorem with_witness_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    {Reln : Formula (k+2)} {p : WitnessRuntimeArgs m} (h : WitnessRuntimeInput Γ Reln p) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l)
      (Refl Pre U0 : Fin 2 → Fin l) (P : Fin 2 → Fin 3 → Fin l)
      (images : Fin 10 → Fin l) (rows : Fin 48 → Fin l) (layout : Fin 6 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename ρ)) →
      P 0 1 = ρ p.r → P 0 2 = ρ p.q →
      Derives Δ (ForcingRawModalBody.globalModalInput test Reln (ρ p.w) (ρ p.z) (ρ p.a) (ρ p.f) (ρ p.j)
        (ρ p.b) (ρ p.B) (ρ p.R) (ρ p.S) (ρ p.T) (ρ p.Old) (ρ p.New) (ρ p.A1) (ρ p.A2) (ρ p.A3)
        (ρ p.K) (ρ p.Extra) (ρ ∘ p.raw) images (fun _ => ρ p.C) Refl Pre U0 P rows layout) →
      Derives Δ (substituted (ρ p.w) (ρ p.R) (ρ p.S) (ρ p.z) (ρ p.f) (ρ p.z) (ρ p.b) (ρ (p.raw 0)) (Pre 0)) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  have hTarget := ForcingPreorderInstances.open_target hZ test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b p.C p.R p.S p.terms p.raw
    h.omega h.zero h.boundSuccessor h.terms h.emptyBound h.freeBase h.raw
  refine eliminate_objects hZ 3 (fun ρ t => let p1 := p.map ρ
    ForcingPreorderInstances.targetData test p1.w p1.z p1.f p1.b p1.C p1.R p1.S
      (p1.raw 0) (p1.raw 1) (p1.raw 2) p1.terms (t 0) (t 1) (t 2)) ?_ out ?_
  · dsimp only []
    rw [← WitnessRuntimeArgs.terms_map p (old 3)]
    exact hTarget
  intro l Δ ρ t hZ1 lift hTarget1
  let p1 := p.map ρ
  have h1 := h.map ρ lift
  have hImages := ForcingWeakenedImages.produce hZ1 p1.w p1.z p1.f p1.z p1.b p1.B p1.R p1.S
    (.conjI h1.omega (.conjI h1.freshSuccessor (.conjI h1.emptyBound h1.freeBase)))
  refine eliminate_objects hZ1 10 (fun σ images => let p2 := p1.map σ
    ForcingWeakenedImages.data p2.w p2.z p2.f p2.z p2.b p2.B p2.R p2.S images)
    hImages (out.rename ρ) ?_
  intro l2 Ξ σ images hZ2 move hImages2
  let p2 := p1.map σ
  have h2 := h1.map σ move
  have hTarget2 : Derives Ξ (ForcingPreorderInstances.targetData test p2.w p2.z p2.f p2.b p2.C p2.R p2.S
      (p2.raw 0) (p2.raw 1) (p2.raw 2) p2.terms (σ (t 0)) (σ (t 1)) (σ (t 2))) :=
    of_eq (by
      dsimp only []
      rw [ForcingPreorderInstances.targetData_rename]
      change _ = ForcingPreorderInstances.targetData test _ _ _ _ _ _ _ _ _ _ ((p1.map _).terms) _ _ _
      rw [← WitnessRuntimeArgs.terms_map]
      rfl) (move hTarget1)
  have hFresh := ForcingFreshPreorder.produce hZ2 test Reln p2.w p2.z p2.A1 p2.A2 p2.A3 p2.f p2.b p2.C p2.B
    p2.R p2.S p2.r p2.q (σ (t 0)) p2.raw images
    (.conjI h2.zero (.conjI h2.boundSuccessor (.conjI hImages2 (.conjI h2.raw
      (.conjI (h2.terms 1) (.conjI (h2.terms 2) (.conjL (.conjR hTarget2))))))))
  refine eliminate_objects hZ2 6 (fun τ u => let p3 := p2.map τ
    ForcingFreshPreorder.data test Reln p3.w p3.z p3.A1 p3.A2 p3.A3 p3.f p3.b p3.C p3.B p3.R p3.S
      p3.r p3.q (τ (σ (t 0))) p3.raw (τ ∘ images) u) hFresh ((out.rename ρ).rename σ) ?_
  intro l3 Ω τ u hZ3 move3 hFresh3
  let p3 := p2.map τ
  let t3 := τ ∘ σ ∘ t
  let images3 := τ ∘ images
  let P := witnessRowTerms p3 u
  let C3 := witnessScopes p3
  let Refl := witnessRefl t3 u
  let Pre := witnessPre t3 u
  let U0 := witnessTail t3 u
  have h3 := h2.map τ move3
  have hImages3 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ τ) (move3 hImages2)
  have hTarget3 : Derives Ω (ForcingPreorderInstances.targetData test p3.w p3.z p3.f p3.b p3.C p3.R p3.S
      (p3.raw 0) (p3.raw 1) (p3.raw 2) p3.terms (t3 0) (t3 1) (t3 2)) :=
    of_eq (by
      rw [ForcingPreorderInstances.targetData_rename]
      change _ = ForcingPreorderInstances.targetData test _ _ _ _ _ _ _ _ _ _ ((p2.map _).terms) _ _ _
      rw [← WitnessRuntimeArgs.terms_map]
      rfl) (move3 hTarget2)
  have hTail := Derives.conjR (.conjR (.conjR hFresh3))
  have hShiftQ := Derives.conjL hTail
  have hShiftP := Derives.conjL (.conjR hTail)
  have hNewTarget := Derives.conjL (.conjR (.conjR hTail))
  have hRow0 := ForcingPreorderLeafTarget.at_target hZ3 test Reln p3.w p3.z p3.A1 p3.A2 p3.A3 p3.f p3.b
    (C3 0) p3.R p3.S (Refl 0) (Pre 0) (U0 0) p3.raw (P 0)
    h3.omega h3.zero h3.one h3.two h3.three h3.raw hTarget3
  have hRow1 := ForcingPreorderLeafTarget.at_target hZ3 test Reln p3.w p3.z p3.A1 p3.A2 p3.A3 p3.f p3.B
    (C3 1) (images3 8) (images3 9) (Refl 1) (Pre 1) (U0 1) p3.raw (P 1)
    h3.omega h3.zero h3.one h3.two h3.three h3.raw hNewTarget
  have hRowsInput : Derives Ω (ForcingMemberRows.input test Reln p3.w p3.z p3.A1 p3.A2 p3.A3 p3.f p3.b
      p3.B p3.R p3.S p3.K p3.raw images3 C3 Refl Pre U0 P) :=
    .conjI h3.zero (.conjI h3.one (.conjI h3.two (.conjI h3.carrier (.conjI h3.free
      (.conjI hImages3 (.conjI hRow0 (.conjI hRow1 (.conjI hShiftQ hShiftP))))))))
  have hRows := ForcingMemberRows.produce hZ3 test Reln p3.w p3.z p3.A1 p3.A2 p3.A3 p3.f p3.b
    p3.B p3.R p3.S p3.K p3.raw images3 C3 Refl Pre U0 P hRowsInput
  let e := τ ∘ σ ∘ ρ
  have carry {F : Formula m} (hp : Derives Γ F) : Derives Ω (F.rename e) :=
    of_eq (by simp only [SourceAlgebra.rename_comp]; rfl) (move3 (move (lift hp)))
  apply of_eq (by simp only [SourceAlgebra.rename_comp]; rfl)
  refine eliminate_objects hZ3 48 (fun i rows => let p4 := p3.map i
    ForcingMemberRows.data test Reln p4.w p4.z p4.A1 p4.A2 p4.A3 p4.f p4.b p4.B p4.R p4.S p4.K
      p4.raw (i ∘ images3) (witnessScopes p4) (witnessRefl (i ∘ t3) (i ∘ u))
      (witnessPre (i ∘ t3) (i ∘ u)) (witnessTail (i ∘ t3) (i ∘ u)) (witnessRowTerms p4 (i ∘ u)) rows)
    ?_ (out.rename e) ?_
  · refine of_eq ?_ hRows
    dsimp only []
    simp only [ForcingMemberRows.produced, ForcingMemberRows.body, witnessRowTerms_map,
      witnessScopes, witnessRefl, witnessPre, witnessTail, SyntaxAtomSyntax.two_map,
      WitnessRuntimeArgs.map, Function.comp_apply, P, C3, Refl, Pre, U0]
    rfl
  intro l4 Λ i rows hZ4 move4 hRows4
  let p4 := p3.map i
  have h4 := h3.map i move4
  have hTarget4 : Derives Λ (ForcingPreorderInstances.targetData test p4.w p4.z p4.f p4.b p4.C p4.R p4.S
      (p4.raw 0) (p4.raw 1) (p4.raw 2) p4.terms (i (t3 0)) (i (t3 1)) (i (t3 2))) :=
    of_eq (by
      rw [ForcingPreorderInstances.targetData_rename]
      change _ = ForcingPreorderInstances.targetData test _ _ _ _ _ _ _ _ _ _ ((p3.map _).terms) _ _ _
      rw [← WitnessRuntimeArgs.terms_map]
      rfl) (move4 hTarget3)
  have hFresh4 := of_eq (ForcingFreshPreorder.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i) (move4 hFresh3)
  apply of_eq (SourceAlgebra.rename_comp out e i).symm
  refine at_witness_rows hZ4 h4 (i ∘ t3) (i ∘ u) (i ∘ images3) rows hTarget4 hFresh4 hRows4 (out.rename (i ∘ e)) ?_
  intro l5 Ψ v layout hZ5 move5 hResult
  let ρ' := v ∘ i ∘ e
  let p5 := p4.map v
  let lift' : ∀ {F : Formula m}, Derives Γ F → Derives Ψ (F.rename ρ') :=
    fun hp => of_eq (by simp only [ρ', SourceAlgebra.rename_comp]; rfl) (move5 (move4 (carry hp)))
  let Refl5 := witnessRefl (v ∘ i ∘ t3) (v ∘ i ∘ u)
  let Pre5 := witnessPre (v ∘ i ∘ t3) (v ∘ i ∘ u)
  let U5 := witnessTail (v ∘ i ∘ t3) (v ∘ i ∘ u)
  let P5 := witnessRowTerms p5 (v ∘ i ∘ u)
  let images5 := v ∘ i ∘ images3
  let rows5 := v ∘ rows
  have hRuntime := Derives.conjL hResult
  exact of_eq (SourceAlgebra.rename_comp out (i ∘ e) v).symm
    (use ρ' Refl5 Pre5 U5 P5 images5 rows5 layout hZ5 lift' rfl rfl hRuntime (.conjR hResult))


-- Match the actual witness guard proofs to the generated preorder.
private theorem with_witness_preorder {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a f j b B R S T Old New A1 A2 A3 K C Extra q r OrderA OrderHead OrderCode OrderOut Selected Sel : Fin m)
    (raw : Fin 16 → Fin m) (Local PriorPre : Fin m) (memberQ memberR : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hC : Derives Γ (successor C z)) (hB : Derives Γ (successor B b))
    (hR : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b R))
    (hS : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b S))
    (hT : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b T))
    (hOld : Derives Γ (ForcingReflexiveImages.replacement w f z b S j q Old))
    (hNew : Derives Γ (ForcingReflexiveImages.replacement w f z b S j r New))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z b S j Sel Selected))
    (hExtra : Derives Γ (formulaCode w Extra z b))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hr : Derives Γ (SyntaxTermSyntax.term w z b r))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hOrder : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder Reln)
      w z f b q New OrderA OrderHead OrderCode OrderOut))
    (hLocal : Derives Γ (formulaCode w Local z b))
    (hPriorPre : Derives Γ (substituted w R S z f z b (raw 0) PriorPre))
    (hMemberQ : Derives Γ (ForcingGuardOpening.result false Reln
      w z f b q Selected (memberQ 0) (memberQ 1) (memberQ 2) (memberQ 3)))
    (hMemberR : Derives Γ (ForcingGuardOpening.result false Reln
      w z f b r Selected (memberR 0) (memberR 1) (memberR 2) (memberR 3)))
    (pExtra : Derives Γ (implication test w z b Local Extra))
    (pPre : Derives Γ (implication test w z b Local PriorPre))
    (pMemberQ : Derives Γ (implication test w z b Local (memberQ 3)))
    (pMemberR : Derives Γ (implication test w z b Local (memberR 3)))
    (pOrder : Derives Γ (implication test w z b Local OrderOut))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l)
      (Refl Pre U0 : Fin 2 → Fin l) (P : Fin 2 → Fin 3 → Fin l)
      (images : Fin 10 → Fin l) (rows : Fin 48 → Fin l) (layout : Fin 6 → Fin l),
      ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename ρ)) →
      P 0 1 = ρ r → P 0 2 = ρ q →
      Derives Δ (ForcingRawModalBody.globalModalInput test Reln (ρ w) (ρ z) (ρ a) (ρ f) (ρ j)
        (ρ b) (ρ B) (ρ R) (ρ S) (ρ T) (ρ Old) (ρ New) (ρ A1) (ρ A2) (ρ A3)
        (ρ K) (ρ Extra) (ρ ∘ raw) images (fun _ => ρ C) Refl Pre U0 P rows layout) →
      Derives Δ (substituted (ρ w) (ρ R) (ρ S) (ρ z) (ρ f) (ρ z) (ρ b) (ρ (raw 0)) (Pre 0)) →
      Derives Δ (.equal (ForcingMemberRows.leafFields (fun i => rows (i.castAdd 24)) 4) (ρ OrderOut)) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ b) (ρ Local) (layout 3)) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  let p : WitnessRuntimeArgs m := ⟨w,z,a,f,j,b,B,R,S,T,Old,New,A1,A2,A3,K,C,Extra,q,r,raw⟩
  have hTerms (i : Fin 3) : Derives Γ (SyntaxTermSyntax.term w z b (p.terms i)) :=
    Fin.cases hr (fun j => Fin.cases hr (fun k => Fin.cases hq (fun e => e.elim0) k) j) i
  have h : WitnessRuntimeInput Γ Reln p := ⟨hw,hz,hA1,hA2,hA3,hf,hK,hj,hC,hB,hR,hS,hT,hOld,hNew,hExtra,hTerms,hRaw⟩
  refine with_witness_runtime hZ h out ?_
  intro l5 Ψ ρ' Refl5 Pre5 U5 P5 images5 rows5 layout hZ5 lift' eR0 eQ0 hRuntime hPreQuery
  let row : Fin 24 → Fin l5 := fun k => rows5 (k.castAdd 24)
  have hGlobal := Derives.conjL hRuntime
  have hRows := Derives.conjL (.conjL hGlobal)
  have hRow := Derives.conjL (.conjR hRows)
  have h5 := h.map ρ' lift'
  have hLayout := Derives.conjR (.conjR (.conjR hGlobal))
  have at_r : P5 0 1 = ρ' r := eR0
  have at_q : P5 0 2 = ρ' q := eQ0
  have newer : Derives Ψ (ForcingReflexiveImages.replacement (ρ' w) (ρ' f) (ρ' z) (ρ' b)
      (ρ' S) (ρ' j) (P5 0 1) (ρ' New)) := by
    rw [at_r]
    exact h5.newer
  have terms (i : Fin 3) : Derives Ψ (SyntaxTermSyntax.term (ρ' w) (ρ' z) (ρ' b) (P5 0 i)) :=
    ForcingRelationWeakening.row_term test Reln (ρ' w) (ρ' z) (ρ' A1) (ρ' A2) (ρ' A3) (ρ' f)
      (ρ' b) (ρ' C) (ρ' R) (ρ' S) (Refl5 0) (Pre5 0) (U5 0) (ρ' ∘ raw) (P5 0) row hRow i
  have hOrderGuard : Derives Ψ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder Reln)
      (ρ' w) (ρ' z) (ρ' f) (ρ' b) (P5 0 2) (ρ' New) (ρ' OrderA) (ρ' OrderHead) (ρ' OrderCode) (ρ' OrderOut)) := by
    rw [at_q]
    exact of_eq (ForcingGuardOpening.result_rename true (ForcingExistGuardsCode.reverseOrder Reln)
      _ _ _ _ _ _ _ _ _ _ ρ') (lift' hOrder)
  have hOrderEq := ForcingDensityGuards.witness_order_from_row hZ5 Reln (ρ' w) (ρ' z) (ρ' A1) (ρ' A2)
    (ρ' A3) (ρ' f) (ρ' b) (ρ' C) (ρ' R) (ρ' S) (Refl5 0) (Pre5 0) (ρ' New) (ρ' OrderA) (ρ' OrderHead)
    (ρ' OrderCode) (ρ' OrderOut) (ρ' j) (ρ' ∘ raw) (ForcingMemberRows.backgroundFields row)
    (ForcingMemberRows.leafFields row) (ForcingMemberRows.nativeFields (U5 0) row)
    (ForcingMemberRows.proofFields row) (P5 0) (ForcingMemberRows.tailFields row)
    (ForcingMemberRows.prefixFields row) h5.omega h5.zero h5.one h5.two h5.three h5.free h5.condition
    terms h5.emptyBound h5.freeBase hRow newer hOrderGuard
  let H := ForcingMemberRows.leafFields row
  let D := ForcingMemberRows.prefixFields row
  let N := ForcingMemberRows.tailFields row
  have member_eq (ix : Fin 3) (fields : Fin 4 → Fin l5)
      (hGuard : Derives Ψ (ForcingGuardOpening.result false Reln (ρ' w) (ρ' z) (ρ' f) (ρ' b)
        (P5 0 ix) (ρ' Selected) (fields 0) (fields 1) (fields 2) (fields 3))) :
      Derives Ψ (.equal (H (ForcingPreorderMember.memberPosition ix)) (fields 3)) :=
    ForcingDensityGuards.witness_member_from_updated_row hZ5 Reln ix (ρ' w) (ρ' z) (ρ' A1) (ρ' A2)
      (ρ' A3) (ρ' f) (ρ' b) (ρ' C) (ρ' R) (ρ' S) (ρ' Selected) (Refl5 0) (Pre5 0)
      (fields 0) (fields 1) (fields 2) (fields 3) (ρ' K) (ρ' j) (ρ' Sel)
      (ρ' ∘ raw) (ForcingMemberRows.backgroundFields row) H (ForcingMemberRows.nativeFields (U5 0) row)
      (ForcingMemberRows.proofFields row) (P5 0) N D h5.omega h5.zero h5.one h5.two
      h5.free h5.carrier h5.freeBase hRow h5.condition
      (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ') (lift' hSelected)) hGuard
  have eQ := member_eq 2 (ρ' ∘ memberQ) (by
    rw [at_q]
    exact of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ ρ') (lift' hMemberQ))
  have eR := member_eq 1 (ρ' ∘ memberR) (by
    rw [at_r]
    exact of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ ρ') (lift' hMemberR))
  have hQueries := Derives.conjR (.conjR (.conjR (.conjR hRow)))
  have hLeafType (j : Fin 6) : Derives Ψ (formulaCode (ρ' w) (H j) (ρ' z) (ρ' b)) :=
    SyntaxMixedFormulaJudgment.target_type (ρ' w) (D 2) (ρ' S) (ρ' A3) (ρ' f)
      (ρ' z) (ρ' b) _ _ (ForcingPreorderLeaves.leaf_at (ρ' w) (D 2) (ρ' S) (ρ' A3)
        (ρ' f) (ρ' z) (ρ' b) (ρ' ∘ raw) H N j hQueries)
  have hPreType := SyntaxMixedFormulaJudgment.target_type (ρ' w) (ρ' R) (ρ' S)
    (ρ' z) (ρ' f) (ρ' z) (ρ' b) (ρ' (raw 0)) (Pre5 0) hPreQuery
  have ePre := SyntaxMixedFormulaOutputInduction.unique hZ5 (ρ' w) (ρ' R) (ρ' S)
    (ρ' z) (ρ' f) (ρ' z) (ρ' b) (ρ' (raw 0)) (ρ' PriorPre) (Pre5 0) h5.omega
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ') (lift' hPriorPre)) hPreQuery
  have local_output (A : Fin m) (B : Fin l5) (hEq : Derives Ψ (.equal (ρ' A) B))
      (hp : Derives Γ (implication test w z b Local A)) :
      Derives Ψ (implication test (ρ' w) (ρ' z) (ρ' b) (ρ' Local) B) :=
    witness_proof_output (ρ' w) (ρ' z) (ρ' b) (ρ' Local) (ρ' A) B hEq
      (of_eq (implication_rename test _ _ _ _ _ ρ') (lift' hp))
  have hLocalType := of_eq (formulaCode_rename _ _ _ _ ρ') (lift' hLocal)
  have hLocalGlobal := witness_layout_from_proofs hZ5 (ρ' w) (ρ' z) (ρ' b) (ρ' Local)
    (ρ' Extra) (Pre5 0) H layout h5.omega h5.zero hLocalType h5.extra hPreType
    (hLeafType 1) (hLeafType 2) (hLeafType 4) hLayout
    (of_eq (implication_rename test _ _ _ _ _ ρ') (lift' pExtra))
    (local_output PriorPre (Pre5 0) ePre pPre)
    (local_output (memberR 3) (H 1) (eq_symm eR) pMemberR)
    (local_output (memberQ 3) (H 2) (eq_symm eQ) pMemberQ)
    (local_output OrderOut (H 4) (eq_symm hOrderEq) pOrder)
  exact use ρ' Refl5 Pre5 U5 P5 images5 rows5 layout hZ5 lift' eR0 eQ0 hRuntime hPreQuery
    hOrderEq hLocalGlobal

/-- Generate the actual preorder runs and proof context required by the
original monotonicity certificate at the density witness. Replay that
certificate on the actual child compilation at q and r. The order leaf
and member leaves of this runtime are identified with the original guards.
Rebuild its background inside the opened density context and use it to
transfer the positive child to r. -/
theorem with_witness_monotonicity {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b B R S T Old New A1 A2 A3 K C Extra q r n Child AtQ AtR OrderA OrderHead OrderCode OrderOut Selected Sel : Fin m)
    (raw : Fin 16 → Fin m) (Local PriorPre : Fin m) (memberQ memberR : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hC : Derives Γ (successor C z)) (hB : Derives Γ (successor B b))
    (hR : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b R))
    (hS : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b S))
    (hT : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b T))
    (hOld : Derives Γ (ForcingReflexiveImages.replacement w f z b S j q Old))
    (hNew : Derives Γ (ForcingReflexiveImages.replacement w f z b S j r New))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z b S j Sel Selected))
    (hExtra : Derives Γ (formulaCode w Extra z b))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hr : Derives Γ (SyntaxTermSyntax.term w z b r))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hSource : Derives Γ (formulaCode w n a z))
    (hChild : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n Child))
    (hAtQ : Derives Γ (substituted w T Old a f z b Child AtQ))
    (hAtR : Derives Γ (substituted w T New a f z b Child AtR))
    (hPositive : Derives Γ (implication test w z b Extra AtQ))
    (hOrder : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder Reln)
      w z f b q New OrderA OrderHead OrderCode OrderOut))
    (hLocal : Derives Γ (formulaCode w Local z b))
    (hPriorPre : Derives Γ (substituted w R S z f z b (raw 0) PriorPre))
    (hMemberQ : Derives Γ (ForcingGuardOpening.result false Reln
      w z f b q Selected (memberQ 0) (memberQ 1) (memberQ 2) (memberQ 3)))
    (hMemberR : Derives Γ (ForcingGuardOpening.result false Reln
      w z f b r Selected (memberR 0) (memberR 1) (memberR 2) (memberR 3)))
    (pExtra : Derives Γ (implication test w z b Local Extra))
    (pPre : Derives Γ (implication test w z b Local PriorPre))
    (pMemberQ : Derives Γ (implication test w z b Local (memberQ 3)))
    (pMemberR : Derives Γ (implication test w z b Local (memberR 3)))
    (pOrder : Derives Γ (implication test w z b Local OrderOut))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l)
      (Refl Pre U0 : Fin 2 → Fin l) (P : Fin 2 → Fin 3 → Fin l)
      (images : Fin 10 → Fin l) (rows : Fin 48 → Fin l) (layout : Fin 6 → Fin l),
      ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename ρ)) →
      P 0 1 = ρ r → P 0 2 = ρ q →
      Derives Δ (ForcingRawModalBody.globalModalInput test Reln (ρ w) (ρ z) (ρ a) (ρ f) (ρ j)
        (ρ b) (ρ B) (ρ R) (ρ S) (ρ T) (ρ Old) (ρ New) (ρ A1) (ρ A2) (ρ A3)
        (ρ K) (ρ Extra) (ρ ∘ raw) images (fun _ => ρ C) Refl Pre U0 P rows layout) →
      Derives Δ (substituted (ρ w) (ρ R) (ρ S) (ρ z) (ρ f) (ρ z) (ρ b) (ρ (raw 0)) (Pre 0)) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ b) (layout 3) (ρ AtR)) →
      Derives Δ (.equal (ForcingMemberRows.leafFields (fun i => rows (i.castAdd 24)) 4) (ρ OrderOut)) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ b) (ρ Local) (layout 3)) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ b) (ρ Local) (ρ AtR)) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  refine with_witness_preorder hZ Reln w z a f j b B R S T Old New A1 A2 A3 K C Extra q r
    OrderA OrderHead OrderCode OrderOut Selected Sel raw Local PriorPre memberQ memberR hw hz hA1 hA2 hA3
    hf hK hj hC hB hR hS hT hOld hNew hSelected hExtra hq hr hRaw hOrder hLocal hPriorPre hMemberQ hMemberR
    pExtra pPre pMemberQ pMemberR pOrder out ?_
  intro l5 Ψ ρ' Refl5 Pre5 U5 P5 images5 rows5 layout hZ5 lift' eR eQ hRuntime hPreQuery hOrderEq hLocalGlobal
  have hMono := ForcingSourceMonoInduction.at_code hZ5 Reln Dom (ρ' w) (ρ' z) (ρ' a) (ρ' f) (ρ' j)
    (ρ' b) (ρ' B) (ρ' R) (ρ' S) (ρ' T) (ρ' Old) (ρ' New) (ρ' A1) (ρ' A2) (ρ' A3)
    (ρ' K) (ρ' Extra) (ρ' n) (ρ' ∘ raw) images5 (fun _ => ρ' C) Refl5 Pre5 U5 P5 rows5 layout
    hRuntime (of_eq (formulaCode_rename w n a z ρ') (lift' hSource))
  have hTransfer := ForcingSourceMono.apply_atSource test Reln Dom (ρ' w) (ρ' z) (ρ' f) (ρ' j) (ρ' a)
    (ρ' b) (layout 3) (fun _ => ρ' T) (SyntaxAtomSyntax.two (ρ' Old) (ρ' New)) (ρ' n) (ρ' Child) hMono
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ') (lift' hChild))
  have hGlobal := Derives.conjL hRuntime
  have hLayout := Derives.conjR (.conjR (.conjR hGlobal))
  have hw5 := of_eq (omega_rename _ ρ') (lift' hw)
  have hz5 := of_eq (empty_rename _ ρ') (lift' hz)
  have hExtra5 := of_eq (formulaCode_rename _ _ _ _ ρ') (lift' hExtra)
  have hLocalType := of_eq (formulaCode_rename _ _ _ _ ρ') (lift' hLocal)
  have hMiddle := Derives.conjR (.conjL (.conjR (.conjR hLayout)))
  have hG := Derives.conjL (.conjR (.conjR (.conjR hLayout)))
  have hProj := ForcingRelationGuardProof.project hZ5 test false (ρ' w) (ρ' z) (ρ' b)
    (ρ' Extra) (layout 2) (layout 3) hw5 hz5 hExtra5 hMiddle (.conjR hG) (.conjL hG)
  have qQuery := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ') (lift' hAtQ)
  have rQuery := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ') (lift' hAtR)
  have hQType := SyntaxMixedFormulaJudgment.target_type (ρ' w) (ρ' T) (ρ' Old)
    (ρ' a) (ρ' f) (ρ' z) (ρ' b) (ρ' Child) (ρ' AtQ) qQuery
  have hProofQ := ForcingRelationGuardProof.chain hZ5 test (ρ' w) (ρ' z) (ρ' b) (layout 3)
    (ρ' Extra) (ρ' AtQ) hw5 hz5 (.conjR hG) hExtra5 hQType hProj
    (of_eq (implication_rename test _ _ _ _ _ ρ') (lift' hPositive))
  have hProofR := ForcingConjunctionMono.apply_transfer test (ρ' w) (ρ' z) (ρ' a) (ρ' f) (ρ' b) (layout 3)
    (fun _ => ρ' T) (SyntaxAtomSyntax.two (ρ' Old) (ρ' New)) (ρ' Child) (ρ' AtQ) (ρ' AtR)
    hTransfer qQuery rQuery hProofQ
  have hRType := SyntaxMixedFormulaJudgment.target_type (ρ' w) (ρ' T) (ρ' New)
    (ρ' a) (ρ' f) (ρ' z) (ρ' b) (ρ' Child) (ρ' AtR) rQuery
  have hLocalR := ForcingRelationGuardProof.chain hZ5 test (ρ' w) (ρ' z) (ρ' b)
    (ρ' Local) (layout 3) (ρ' AtR) hw5 hz5 hLocalType (.conjR hG)
    hRType hLocalGlobal hProofR
  exact use ρ' Refl5 Pre5 U5 P5 images5 rows5 layout hZ5 lift' eR eQ hRuntime hPreQuery
    hProofR hOrderEq hLocalGlobal hLocalR

set_option maxHeartbeats 600000 in
/-- Use the actual witness table to raise the two original outer proofs, then
consume the local guard proofs in the original monotonicity replay. The
inherited preorder is queried on the unchanged witness free column. -/
private theorem with_raised_witness_monotonicity {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b d A L S R T Old New A1 A2 A3 K C H Extra Local
      q r n Child Yq AtQ AtR OldPre OrderA OrderHead OrderCode OrderOut Selected Sel : Fin m)
    (raw : Fin 16 → Fin m) (v : Fin 10 → Fin m) (memberQ memberR : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hC : Derives Γ (successor C z))
    (hImages : Derives Γ (ForcingWeakenedImages.data w A f z b d L S v))
    (hT : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z d T))
    (hOld : Derives Γ (ForcingReflexiveImages.replacement w f z d (v 9) j q Old))
    (hNew : Derives Γ (ForcingReflexiveImages.replacement w f z d (v 9) j r New))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (v 9) j Sel Selected))
    (hq : Derives Γ (SyntaxTermSyntax.term w z d q)) (hr : Derives Γ (SyntaxTermSyntax.term w z d r))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hSource : Derives Γ (formulaCode w n a z))
    (hChild : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n Child))
    (hAtQ : Derives Γ (substituted w T Old a f z d Child AtQ))
    (hAtR : Derives Γ (substituted w T New a f z d Child AtR))
    (hLocal : Derives Γ (formulaCode w Local z d))
    (hOldPre : Derives Γ (substituted w R S z f z b (raw 0) OldPre))
    (hWeakExtra : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d H Extra))
    (hWeakAtQ : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d Yq AtQ))
    (hOrder : Derives Γ (ForcingGuardOpening.result true (ForcingExistGuardsCode.reverseOrder Reln)
      w z f d q New OrderA OrderHead OrderCode OrderOut))
    (hMemberQ : Derives Γ (ForcingGuardOpening.result false Reln
      w z f d q Selected (memberQ 0) (memberQ 1) (memberQ 2) (memberQ 3)))
    (hMemberR : Derives Γ (ForcingGuardOpening.result false Reln
      w z f d r Selected (memberR 0) (memberR 1) (memberR 2) (memberR 3)))
    (pOldPre : Derives Γ (implication test w z b H OldPre))
    (pOldPositive : Derives Γ (implication test w z b H Yq))
    (pExtra : Derives Γ (implication test w z d Local Extra))
    (pMemberQ : Derives Γ (implication test w z d Local (memberQ 3)))
    (pMemberR : Derives Γ (implication test w z d Local (memberR 3)))
    (pOrder : Derives Γ (implication test w z d Local OrderOut))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (R' B : Fin l)
      (Refl Pre U0 : Fin 2 → Fin l) (P : Fin 2 → Fin 3 → Fin l)
      (images : Fin 10 → Fin l) (rows : Fin 48 → Fin l) (layout : Fin 6 → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename ρ)) →
      P 0 1 = ρ r → P 0 2 = ρ q →
      Derives Δ (ForcingRawModalBody.globalModalInput test Reln (ρ w) (ρ z) (ρ a) (ρ f) (ρ j)
        (ρ d) B R' (ρ (v 9)) (ρ T) (ρ Old) (ρ New) (ρ A1) (ρ A2) (ρ A3)
        (ρ K) (ρ Extra) (ρ ∘ raw) images (fun _ => ρ C) Refl Pre U0 P rows layout) →
      Derives Δ (substituted (ρ w) R' (ρ (v 9)) (ρ z) (ρ f) (ρ z) (ρ d) (ρ (raw 0)) (Pre 0)) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ d) (ρ Local) (layout 3)) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ d) (ρ Local) (ρ AtR)) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  have hExtra := SyntaxWeakenFreeOutput.target_type w z b d H Extra hWeakExtra
  have hd := Derives.conjR (.conjR (FormulaCodeProperties.guards w Extra z d hExtra))
  refine ForcingDensityInstantiation.with_raised_witness_proofs hZ w z A f b d L S R (raw 0)
    OldPre H Extra Yq AtQ v hw hz hImages hOldPre hWeakExtra hWeakAtQ pOldPre pOldPositive out ?_
  intro l Δ s R' PriorPre hZ1 move hR hS hPre pPriorPre pPositive
  have hw1 := of_eq (omega_rename w s) (move hw)
  refine InternalProofTemplates.eliminate_successor hZ1 (s w) (s d) hw1 (move hd) (out.rename s) ?_
  intro l2 Ξ t B hZ2 move2 hB
  let e := t ∘ s
  have carry {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F s t) (move2 (move h))
  have hw2 := of_eq (omega_rename w e) (carry hw)
  have hz2 := of_eq (empty_rename z e) (carry hz)
  have hLocal2 := of_eq (formulaCode_rename w Local z d e) (carry hLocal)
  have hExtra2 := of_eq (formulaCode_rename w Extra z d e) (carry hExtra)
  have hPre2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (move2 hPre)
  have hPreT := SyntaxMixedFormulaJudgment.target_type (e w) (t R') (e (v 9)) (e z) (e f)
    (e z) (e d) (e (raw 0)) (t PriorPre) hPre2
  have pExtra2 := of_eq (implication_rename test _ _ _ _ _ e) (carry pExtra)
  have pPre2 := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e d) (e Local) (e Extra) (t PriorPre)
    hw2 hz2 hLocal2 hExtra2 hPreT pExtra2
    (of_eq (implication_rename test _ _ _ _ _ t) (move2 pPriorPre))
  apply of_eq (SourceAlgebra.rename_comp out s t).symm
  refine with_witness_monotonicity hZ2 Reln Dom (e w) (e z) (e a) (e f) (e j) (e d) B
    (t R') (e (v 9)) (e T) (e Old) (e New) (e A1) (e A2) (e A3) (e K) (e C)
    (e Extra) (e q) (e r) (e n) (e Child) (e AtQ) (e AtR)
    (e OrderA) (e OrderHead) (e OrderCode) (e OrderOut) (e Selected) (e Sel)
    (e ∘ raw) (e Local) (t PriorPre) (e ∘ memberQ) (e ∘ memberR)
    hw2 hz2 (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hj))
    (of_eq (successor_rename _ _ e) (carry hC)) hB
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (move2 hR))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (move2 hS))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hT))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hOld))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hNew))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hSelected))
    hExtra2 (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hq))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hr))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ e) (carry hRaw))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hSource))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ e) (carry hChild))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hAtQ))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hAtR))
    (of_eq (implication_rename test _ _ _ _ _ t) (move2 pPositive))
    (of_eq (ForcingGuardOpening.result_rename true (ForcingExistGuardsCode.reverseOrder Reln)
      _ _ _ _ _ _ _ _ _ _ e) (carry hOrder))
    hLocal2 hPre2
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ e) (carry hMemberQ))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ e) (carry hMemberR))
    pExtra2 pPre2 (of_eq (implication_rename test _ _ _ _ _ e) (carry pMemberQ))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pMemberR))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pOrder)) (out.rename e) ?_
  intro l3 Θ u Refl Pre U0 P images rows layout hZ3 move3 er eq hRuntime hPre3 _ _ pGlobal pAtR
  let ρ := u ∘ e
  have lift {F : Formula m} (h : Derives Γ F) : Derives Θ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e u) (move3 (carry h))
  exact of_eq (SourceAlgebra.rename_comp out e u).symm
    (use ρ (u (t R')) (u B) Refl Pre U0 P images rows layout hZ3 lift er eq
      hRuntime hPre3 pGlobal pAtR)

set_option maxHeartbeats 1000000 in
/-- The original negative density witness supplies the actual q/r queries,
the local guards and the negative proof. Raise the two outer proofs and replay
original monotonicity there. The actual negative proof is instantiated at
that same witness, and the original existential elimination returns falsum
under the original outer background. -/
theorem with_negative_density_transfer {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f j n N C b c d t L S D E G W H body Parent Yq Bot
      A1 A2 A3 K R Base Sel OldPre : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hNeg : Derives Γ (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes))
    (hNegQueries : Derives Γ (ForcingRawModalBody.data w (negOpen 7) (images 9) A f z d
      (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut))
    (hOperand : Derives Γ (ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) Yq Bot))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hWeakG : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hProof : Derives Γ (implication test w z b G E))
    (hH : Derives Γ (formulaCode w H z d)) (hW : Derives Γ (formulaCode w W z d))
    (hToW : Derives Γ (implication test w z d H W))
    (hM : Derives Γ (implication test w z d H (negOut 1)))
    (hO : Derives Γ (implication test w z d H (negOut 2)))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hSource : Derives Γ (formulaCode w n a z))
    (hChild : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n C))
    (hOldPre : Derives Γ (substituted w R Base z f z d (raw 0) OldPre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z d Sel))
    (hBaseUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Sel (images 9)))
    (pOldPre : Derives Γ (implication test w z d H OldPre))
    (pOldPositive : Derives Γ (implication test w z d H Yq))
    : Derives Γ (implication test w z d H (negNodes 0)) := by
  let out := implication test w z d H (negNodes 0)
  refine ForcingDensityInstantiation.with_negative_witness_queries hZ Reln w z a A B f j N C b c d t
    L S D E G W H body Parent Yq Bot images negOpen negData negNodes negOut hB hNeg hNegQueries
    hOperand hCompiled hQuery hWeakG hProof hH hW hToW hM hO out ?_
  intro l Δ s B' T Q K' Fq Fr AtQ AtR Tail Bound OrderHead OrderCode MemberQ Extra Local
    density shell v u x hZ1 move hTail hOpen _ hQ hTable _ _ hFq hFr hWeakQ
    hAtQ hAtR hNegR hWeakExtra _ hMQ hMR hOrder hLocal pExtra pMQ pMR pOrder pNeg
  let membersQ : Fin 4 → Fin l :=
    Fin.cases (s A) (Fin.cases (s (negData 1)) (SyntaxAtomSyntax.two (s (negData 3)) MemberQ))
  let membersR : Fin 4 → Fin l :=
    Fin.cases (s B) (Fin.cases (density 1) (SyntaxAtomSyntax.two (density 4) (x 1)))
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hc := Derives.conjL (.conjR (.conjR (.conjR hInput)))
  have hr := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hInput))))))
  have hOldPre1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hOldPre)
  have hBase := Derives.conjR (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ1
    (s w) (s R) (s Base) (s z) (s f) (s z) (s d) (s (raw 0)) (s OldPre) hw hOldPre1))
  refine ForcingWeakenedOverwrite.with_base_of_update hZ1 (s w) (s A) (s f) (s z) (s d) B'
    Bound (s Base) (s j) (s Sel) (s (images 9)) v (.conjL (.conjR hOpen)) hBase
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (move hBaseUpdate))
    (out.rename s) ?_
  intro l1 Δ1 e baseV sel hZbase advance hBaseImages hSel1 hUpdate1
  let baseMap := e ∘ s
  have carryBase {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename baseMap) :=
    of_eq (SourceAlgebra.rename_comp F s e) (advance (move h))
  have hw1 := of_eq (omega_rename _ e) (advance hw)
  have hz1 := of_eq (empty_rename _ e) (advance hz)
  have hQ1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (advance hQ)
  have hr1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (advance hr)
  have hFree := Derives.conjR (SyntaxMixedImageCodePairs.term_lists (baseMap w) (baseV 6) (baseV 7)
    (baseMap A) (baseMap f) (baseMap z) (e B') (baseV 8) (baseV 9) (.conjR (.conjR (.conjR (.conjR hBaseImages)))))
  have hQdirect := ForcingReflexiveImages.replacement_after_replacement hZbase (baseMap w) (baseMap f) (baseMap z)
    (e B') (baseV 9) (baseMap j) sel (e (v 9)) (e Q) (e Fq) hw1 hFree hQ1 hUpdate1
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (advance hFq))
  have hRdirect := ForcingReflexiveImages.replacement_after_replacement hZbase (baseMap w) (baseMap f) (baseMap z)
    (e B') (baseV 9) (baseMap j) sel (e (v 9)) (e T) (e Fr) hw1 hFree hr1 hUpdate1
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (advance hFr))
  apply of_eq (SourceAlgebra.rename_comp out s e).symm
  refine with_raised_witness_monotonicity hZbase Reln Dom (baseMap w) (baseMap z) (baseMap a) (baseMap f) (baseMap j) (baseMap d) (e B')
    (baseMap A) (e Bound) (baseMap Base) (baseMap R) (e K') (e Fq) (e Fr) (baseMap A1) (baseMap A2) (baseMap A3) (baseMap K) (baseMap c)
    (baseMap H) (e Extra) (e Local) (e Q) (e T) (baseMap n) (baseMap C) (baseMap Yq) (e AtQ) (e AtR) (baseMap OldPre)
    (baseMap A) (e OrderHead) (e OrderCode) (e (x 2)) (e (v 9)) sel
    (baseMap ∘ raw) baseV (e ∘ membersQ) (e ∘ membersR) hw1 hz1
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ baseMap) (carryBase hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ baseMap) (carryBase hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ baseMap) (carryBase hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ baseMap) (carryBase hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ baseMap) (carryBase hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ baseMap) (carryBase hj))
    (of_eq (successor_rename _ _ e) (advance hc)) hBaseImages
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (advance hTable))
    hQdirect hRdirect hUpdate1 hQ1 hr1
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ baseMap) (carryBase hRaw))
    (of_eq (formulaCode_rename _ _ _ _ baseMap) (carryBase hSource))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ baseMap) (carryBase hChild))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (advance hAtQ))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (advance hAtR))
    (of_eq (formulaCode_rename _ _ _ _ e) (advance (.conjR hLocal)))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ baseMap) (carryBase hOldPre))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (advance hWeakExtra))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (advance hWeakQ))
    (of_eq (ForcingGuardOpening.result_rename true (ForcingExistGuardsCode.reverseOrder Reln)
      _ _ _ _ _ _ _ _ _ _ e) (advance hOrder))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ e) (advance hMQ))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ e) (advance hMR))
    (of_eq (implication_rename test _ _ _ _ _ baseMap) (carryBase pOldPre))
    (of_eq (implication_rename test _ _ _ _ _ baseMap) (carryBase pOldPositive))
    (of_eq (implication_rename test _ _ _ _ _ e) (advance pExtra))
    (of_eq (implication_rename test _ _ _ _ _ e) (advance pMQ))
    (of_eq (implication_rename test _ _ _ _ _ e) (advance pMR))
    (of_eq (implication_rename test _ _ _ _ _ e) (advance pOrder)) (out.rename baseMap) ?_
  intro l2 Ξ δ R' B'' Refl Pre U0 P nextImages rows layout hZ2 finish er eq hRuntime hPre
    pGlobal pAtR
  let t := δ ∘ e
  let ρ := δ ∘ baseMap
  have move2 {F : Formula l} (h : Derives Δ F) : Derives Ξ (F.rename t) :=
    of_eq (SourceAlgebra.rename_comp F e δ) (finish (advance h))
  have carry {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F baseMap δ) (finish (carryBase h))
  let WitnessBase := δ (baseV 9)
  let row : Fin 24 → Fin l2 := fun i => rows (i.castAdd 24)
  have hGlobal := Derives.conjL hRuntime
  have hRows := Derives.conjL (.conjL hGlobal)
  have hRow := Derives.conjL (.conjR hRows)
  have hLayout := Derives.conjR (.conjR (.conjR hGlobal))
  have hExtra := Derives.conjL (.conjR (.conjR hGlobal))
  have hw2 := of_eq (omega_rename _ t) (move2 hw)
  have hz2 := of_eq (empty_rename _ t) (move2 hz)
  have hPreInput := SyntaxMixedFormulaOutput.input_of_substituted hZ2 (ρ w) R' WitnessBase
    (ρ z) (ρ f) (ρ z) (t B') (ρ (raw 0)) (Pre 0) hw2 hPre
  have hBase := Derives.conjR (.conjR hPreInput)
  have hTerm : Derives Ξ (SyntaxTermSyntax.term (ρ w) (ρ z) (t B') (P 0 1)) := by
    rw [er]
    exact of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (move2 hr)
  have hUpdate : Derives Ξ (ForcingReflexiveImages.replacement (ρ w) (ρ f) (ρ z) (t B')
      WitnessBase (ρ j) (P 0 1) (t Fr)) := by
    rw [er]
    exact of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ δ) (finish hRdirect)
  have hLocal2 := of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]; rfl)
    (move2 hLocal)
  have hAtR2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (move2 hAtR)
  have hNegR2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (move2 hNegR)
  have pNeg2 := of_eq (implication_rename test _ _ _ _ _ t) (move2 pNeg)
  have hOuter := Derives.conjL (.conjL hNeg)
  have hScope := Derives.conjL (.conjR (.conjR hOuter))
  have hCompiler := Derives.conjL (.conjR hNeg)
  have hShell := Derives.conjL (.conjR (.conjR hNeg))
  have pBot := ForcingDensityGuards.negative_reflexive_contradiction hZ2 Reln
    (ρ w) (ρ z) (ρ a) (ρ A) (ρ f) (t B') (ρ j) (t K') (t Fr) WitnessBase (ρ K) (t Extra)
    (ρ A1) (ρ A2) (ρ A3) (ρ c) R' (Refl 0) (Pre 0) (ρ C) (ρ N) (t AtR) (t (x 3)) (t Local)
    (ρ ∘ raw) (ForcingMemberRows.backgroundFields row) (ForcingMemberRows.leafFields row) layout
    (ForcingMemberRows.nativeFields (U0 0) row) (ForcingMemberRows.proofFields row) (P 0)
    (ForcingMemberRows.tailFields row) (ForcingMemberRows.prefixFields row) (ρ ∘ negData) (ρ ∘ negNodes)
    hw2 hz2 (of_eq (successor_rename _ _ ρ) (carry hScope)) hTerm
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hj)) hBase hUpdate
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hA2)) hRow hPre hExtra hLayout
    (of_eq (ForcingNegCode.data_rename Reln _ _ _ _ _ _ _ negData ρ) (carry hCompiler))
    (of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ negNodes ρ) (carry hShell))
    hAtR2 hNegR2 (.conjR hLocal2) pGlobal pAtR pNeg2
  have hOpen2 := of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t)
    (move2 hOpen)
  have hWeak2 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ t) (move2 hWeakExtra)
  have pTail2 := of_eq (implication_rename test _ _ _ _ _ t) (move2 hTail)
  have hOpenedBody := Derives.conjR (.conjR (.conjR (.conjR
    (.conjR (.conjR (.conjR (.conjR hOpen2)))))))
  have hBotCtor : Derives Ξ (SyntaxNodeSyntax.constructor 0 0 (ρ w) Fin.elim0 (ρ (negNodes 0))) :=
    of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map])
      (carry (.conjL (.conjL hShell)))
  have pOuterBot := ForcingDensityGuards.negative_witness_discharge hZ2 (ρ w) (ρ z) (ρ d) (ρ c)
    (t B') (ρ H) (t Extra) (t (u 8)) (t (u 4)) (t Tail) (t Local) (ρ (negNodes 0))
    hw2 hz2 (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hH)) hWeak2
    (.conjR (.conjR (.conjR hOpenedBody))) (.conjL (.conjR hOpenedBody))
    (.conjL hLocal2) hBotCtor pTail2 pBot
  exact of_eq (SourceAlgebra.rename_comp out baseMap δ).symm
    (of_eq (implication_rename test _ _ _ _ _ ρ).symm pOuterBot)

private theorem second_witness_guards {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (leaf : Fin 3)
    (first : ForcingRelationRawTerms.reversed id (ForcingRelationSource.leftIndex leaf) = 0)
    (w z a A B C f j Child Parent Br c Fresh Pfx Selected Tail A1 A2 A3 K R Base Refl Pre U0 Selection : Fin m)
    (raw : Fin 16 → Fin m) (P : Fin 3 → Fin m) (row : Fin 24 → Fin m)
    (cv : Fin 8 → Fin m) (sv : Fin 7 → Fin m) (v : Fin 10 → Fin m)
    (u : Fin 9 → Fin m) (x : Fin 4 → Fin m)
    (ha : Derives Γ (.mem a w)) (hA : Derives Γ (successor A a))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (h2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (h3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hF : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hR : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z Fresh R))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z Fresh Base))
    (hRow : Derives Γ (ForcingMemberRows.rowData test Reln w z A1 A2 A3 f Fresh c R Base Refl Pre U0 raw P row))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z Fresh Base j Selection (v 9)))
    (hRField : Derives Γ (StructuralListFieldSyntax.field w (v 8) z
      (P (ForcingRelationRawTerms.reversed id (ForcingRelationSource.rightIndex leaf)))))
    (hCompiler : Derives Γ (ForcingExistCode.data Reln Dom w a A B C f j Child Parent cv))
    (hOpen : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z A f B Br c Fresh (P 0)
      Pfx Selected (sv 4) (sv 3) Tail v u))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (u 7) (v 9) B f z Fresh
      (cv 4) (cv 5) (sv 1) (sv 2) (u 8) x)) :
    Derives Γ ((Formula.equal (ForcingMemberRows.leafFields row 0) (x 1)).conj
      (Formula.equal (ForcingMemberRows.leafFields row (ForcingPreorderLeaves.relationPosition leaf)) (x 2))) := by
  let upper := P (ForcingRelationRawTerms.reversed id (ForcingRelationSource.rightIndex leaf))
  let H := ForcingMemberRows.leafFields row
  let G := ForcingMemberRows.backgroundFields row
  let U := ForcingMemberRows.nativeFields U0 row
  let F := ForcingMemberRows.proofFields row
  let N := ForcingMemberRows.tailFields row
  let V := ForcingMemberRows.prefixFields row
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hB := Derives.conjL (.conjR (.conjR hInput))
  have hs := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hInput))))))
  have hCons := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen)))))))
  have hLift := Derives.conjL (.conjR (.conjR (.conjR hOpen)))
  have hLists := SyntaxCodedMixedBinderTyping.input_lists w (v 8) (v 9) A f z Fresh B c (u 2) (u 3) hLift
  have hNames := Derives.conjL hLists
  have hFree := Derives.conjR hLists
  have hzA := SyntaxIndexLiftOrder.zero_member hZ w a A z hw ha hA hz
  have hzB := SyntaxIndexLiftOrder.zero_member hZ w A B z hw (.conjL hNames) hB hz
  have hsField := StructuralListFieldCons.zero_value hZ w (P 0) (v 8) (u 7) z hw
    (SyntaxTerms.range hZ w z Fresh (P 0) hw hs) (.conjL (.conjL (.conjR (.conjR hNames)))) hCons hz
  have hHead := Derives.conjL hCompiler
  have eZero := OmegaUniversal.empty_unique (cv 0) z (ZFContext.arithmetic hZ).base.extensionality (.conjL hHead) hz
  have hVar := SyntaxVariableImagePoint.code_subst_index true w (cv 0) (cv 1) z eZero (.conjL (.conjR hHead))
  have hMember := ForcingGuardOpening.from_lifted_at hZ false Reln w z B f z Fresh (u 7) (v 9)
    (cv 1) (P 0) (cv 4) (x 1) hw hz hVar hzB hsField
    (.conjL (.conjR (.conjR (.conjR hCompiler)))) (.conjL (.conjR (.conjL hFields)))
  have eMember := ForcingDensityGuards.witness_member_from_updated_row hZ Reln 0 w z A1 A2 A3 f Fresh c R Base
    (v 9) Refl Pre B (cv 1) (cv 4) (x 1) K j Selection raw G H U F P N V
    hw hz h1 h2 hF hK hBase hRow hj hSelected hMember
  apply Derives.conjI eMember
  let out := Formula.equal (H (ForcingPreorderLeaves.relationPosition leaf)) (x 2)
  have hNew := ForcingReflexiveImages.exists_replacement hZ w f z Fresh (v 9) j (P 0) hw hFree hs
  refine eliminate_objects hZ 1 (fun r y => ForcingReflexiveImages.replacement (r w) (r f) (r z)
    (r Fresh) (r (v 9)) (r j) (r (P 0)) (y 0)) hNew out ?_
  intro l Δ r y hZ1 lift hReplace
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hs1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hs)
  have hBase1 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hBase)
  have hDirect := ForcingReflexiveImages.replacement_after_replacement hZ1 (r w) (r f) (r z)
    (r Fresh) (r Base) (r j) (r Selection) (r (v 9)) (r (P 0)) (y 0) hw1 hBase1 hs1
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected)) hReplace
  refine ForcingExistOrderOpening.with_prefixed_guard hZ1 Reln (r w) (r z) (r A) (r B) (r f) (r j) (r Fresh)
    (r (u 7)) (r (v 9)) (r (v 8)) (r (P 0)) (r upper) (y 0) (r (cv 5)) (r (x 2))
    hw1 hz1 hs1 (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hNames))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hCons)) (lift hzA)
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (lift hRField)) hReplace
    (of_eq (ForcingExistGuardsCode.compiled_rename Reln _ _ _ _ _ _ r)
      (lift (.conjL (.conjR (.conjR (.conjR (.conjR hCompiler)))))))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (.conjL (.conjR (.conjR hFields))))) (out.rename r) ?_
  intro l1 Ξ σ head order hZ2 move hOrder
  let e := σ ∘ r
  have carry {J : Formula m} (p : Derives Γ J) : Derives Ξ (J.rename e) :=
    of_eq (SourceAlgebra.rename_comp J r σ) (move (lift p))
  apply of_eq (SourceAlgebra.rename_comp out r σ).symm
  refine ForcingDensityGuards.order_from_row hZ2 Reln leaf (e w) (e z) (e A1) (e A2) (e A3) (e f) (e Fresh)
    (e c) (e R) (e Base) (e Refl) (e Pre) (σ (y 0)) (e A) head order (e (x 2)) (e j)
    (e ∘ raw) (e ∘ G) (e ∘ H) (e ∘ U) (e ∘ F) (e ∘ P) (e ∘ N) (e ∘ V)
    (of_eq (omega_rename _ e) (carry hw)) (of_eq (empty_rename _ e) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry h1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry h2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry h3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hF))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hj))
    (fun i => of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry (ForcingRelationWeakening.row_term test Reln
      w z A1 A2 A3 f Fresh c R Base Refl Pre U0 raw P row hRow i)))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hR))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hBase))
    (of_eq (ForcingPreorderLeaves.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ raw G H U F P N V e) (carry hRow))
    ?_ hOrder
  rw [first]
  exact of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ σ) (move hDirect)

-- Open the actual second body under the weakening of the first local
-- assumptions. Both body conjunctions are the literal compiler outputs.
private theorem with_second_local_proofs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b B Local Global Raised Body M I O Name Id Shift : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hB : Derives Γ (successor B b))
    (hLocal : Derives Γ (formulaCode w Local z b))
    (hBody : Derives Γ (formulaCode w Body z B)) (hM : Derives Γ (formulaCode w M z B))
    (hI : Derives Γ (formulaCode w I z B)) (hO : Derives Γ (formulaCode w O z B))
    (hName : Derives Γ (formulaCode w Name z B))
    (hOuter : Derives Γ (binaryCode 0 w M I Body)) (hInner : Derives Γ (binaryCode 0 w O Name I))
    (hId : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z Id))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B Shift))
    (hWeakGlobal : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B Global Raised))
    (pGlobal : Derives Γ (implication test w z b Local Global))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Weak LocalS : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r Local) Weak) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w)
        (SyntaxAtomSyntax.two Weak (r Body)) LocalS (r z) (r B)) →
      Derives Δ (implication test (r w) (r z) (r B) LocalS (r Raised)) →
      Derives Δ (implication test (r w) (r z) (r B) LocalS (r M)) →
      Derives Δ (implication test (r w) (r z) (r B) LocalS (r O)) →
      Derives Δ (implication test (r w) (r z) (r B) LocalS (r Name)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hWeak := SyntaxWeakenFreeOutput.exists_at_codes hZ w z b B Local Id Shift hw hLocal hId hShift
  refine eliminate_objects hZ 1 (fun r x => SyntaxWeakenFreeSyntax.weakened
    (r w) (r z) (r b) (r B) (r Local) (x 0)) hWeak out ?_
  intro l Δ r x hZ1 lift hWeak1
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hWeakT := SyntaxWeakenFreeOutput.target_type (r w) (r z) (r b) (r B) (r Local) (x 0) hWeak1
  have hAnd := ForcingProofContext.and_exists hZ1 (r w) (r z) (r B) (x 0) (r Body)
    hw1 hWeakT (of_eq (formulaCode_rename _ _ _ _ r) (lift hBody))
  refine eliminate_objects hZ1 1 (fun s x' => (Formula.mem (x' 0) (s (r w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (s (r w)) (SyntaxAtomSyntax.two (s (x 0)) (s (r Body)))
      (x' 0) (s (r z)) (s (r B)))) hAnd (out.rename r) ?_
  intro l1 Ξ s y hZ2 move hLocal2
  let e := s ∘ r
  have carry {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift p))
  let Weak := s (x 0)
  let LocalS := y 0
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hWT := of_eq (formulaCode_rename _ _ _ _ s) (move hWeakT)
  have hBT := of_eq (formulaCode_rename _ _ _ _ e) (carry hBody)
  have hMT := of_eq (formulaCode_rename _ _ _ _ e) (carry hM)
  have hIT := of_eq (formulaCode_rename _ _ _ _ e) (carry hI)
  have hOT := of_eq (formulaCode_rename _ _ _ _ e) (carry hO)
  have hNT := of_eq (formulaCode_rename _ _ _ _ e) (carry hName)
  have hLT := Derives.conjR (.conjR hLocal2)
  have hLC := Derives.conjL (.conjR hLocal2)
  have hOuter2 := of_eq (binaryCode_rename _ _ _ _ _ e) (carry hOuter)
  have hInner2 := of_eq (binaryCode_rename _ _ _ _ _ e) (carry hInner)
  have hWeak2 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ s) (move hWeak1)
  have hWeakGlobal2 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (carry hWeakGlobal)
  have pWeakGlobal := ForcingOldParentInstance.raise_implication hZ2 test (e w) (e z) (e b) (e B)
    (e Local) (e Global) Weak (e Raised) (e Id) (e Shift) hw2 hz2
    (of_eq (successor_rename _ _ e) (carry hB))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hId))
    (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ e) (carry hShift)) hWeak2 hWeakGlobal2
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pGlobal))
  have pWeak := ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e B)
    Weak (e Body) LocalS hw2 hz2 hWT hBT hLT hLC
  have pBody := ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e B)
    Weak (e Body) LocalS hw2 hz2 hWT hBT hLT hLC
  have pWide := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e B)
    LocalS Weak (e Raised) hw2 hz2 hLT hWT
    (SyntaxWeakenFreeOutput.target_type (e w) (e z) (e b) (e B) (e Global) (e Raised) hWeakGlobal2) pWeak pWeakGlobal
  have pM := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e B) LocalS (e Body) (e M)
    hw2 hz2 hLT hBT hMT pBody (ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e B)
      (e M) (e I) (e Body) hw2 hz2 hMT hIT hBT hOuter2)
  have pI := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e B) LocalS (e Body) (e I)
    hw2 hz2 hLT hBT hIT pBody (ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e B)
      (e M) (e I) (e Body) hw2 hz2 hMT hIT hBT hOuter2)
  have pO := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e B) LocalS (e I) (e O)
    hw2 hz2 hLT hIT hOT pI (ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e B)
      (e O) (e Name) (e I) hw2 hz2 hOT hNT hIT hInner2)
  have pN := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e B) LocalS (e I) (e Name)
    hw2 hz2 hLT hIT hNT pI (ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e B)
      (e O) (e Name) (e I) hw2 hz2 hOT hNT hIT hInner2)
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use e Weak LocalS hZ2 carry hWeak2 (.conjR hLocal2) pWide pM pO pN)

-- Apply the original transitivity proof to the actual second witness
-- guards. The original name existential is projected from the same body.
private theorem with_second_witness_transitivity {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z A1 A2 A3 f b B R S K Extra Local Body M I O Name : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (C Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hRuntime : Derives Γ (ForcingGlobalWeakening.input test Reln w z A1 A2 A3 f b B R S K Extra
      raw images C Refl Pre U0 P rows layout))
    (hLocal : Derives Γ (formulaCode w Local z b))
    (hBody : Derives Γ (formulaCode w Body z B)) (hM : Derives Γ (formulaCode w M z B))
    (hI : Derives Γ (formulaCode w I z B)) (hO : Derives Γ (formulaCode w O z B))
    (hName : Derives Γ (formulaCode w Name z B))
    (hOuter : Derives Γ (binaryCode 0 w M I Body)) (hInner : Derives Γ (binaryCode 0 w O Name I))
    (hGuards : Derives Γ (let row : Fin 24 → Fin m := fun i => rows (i.addNat 24)
      (Formula.equal (ForcingMemberRows.leafFields row 0) M).conj
        (Formula.equal (ForcingMemberRows.leafFields row 3) O)))
    (hTrans : Derives Γ (let row : Fin 24 → Fin m := fun i => rows (i.addNat 24)
      implication test w z B (ForcingMemberRows.backgroundFields row 0) (ForcingMemberRows.leafFields row 5)))
    (pGlobal : Derives Γ (implication test w z b Local (layout 3)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Weak LocalS : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r B) (r Local) Weak) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w)
        (SyntaxAtomSyntax.two Weak (r Body)) LocalS (r z) (r B)) →
      Derives Δ (implication test (r w) (r z) (r B) LocalS (r M)) →
      Derives Δ (implication test (r w) (r z) (r B) LocalS (r Name)) →
      Derives Δ (implication test (r w) (r z) (r B) LocalS
        (r (ForcingMemberRows.leafFields (fun i => rows (i.addNat 24)) 5))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let row : Fin 24 → Fin m := fun i => rows (i.addNat 24)
  let H := ForcingMemberRows.leafFields row
  let G := ForcingMemberRows.backgroundFields row
  let F := ForcingMemberRows.proofFields row
  let U := ForcingMemberRows.nativeFields (U0 1) row
  let N := ForcingMemberRows.tailFields row
  let V := ForcingMemberRows.prefixFields row
  have hRows := Derives.conjL (.conjL hRuntime)
  have hLeaves := Derives.conjL (.conjR (.conjR hRows))
  have hRow := Derives.conjL (.conjL (.conjR hLeaves))
  have hFresh := Derives.conjL (.conjR hRuntime)
  have hImages := Derives.conjL (.conjR (.conjR (.conjL hFresh)))
  have hMaps := Derives.conjL (.conjR hImages)
  have hw := Derives.conjL (.conjL hImages)
  have hz := Derives.conjL (.conjL hFresh)
  have hB := Derives.conjL (.conjR (.conjL hImages))
  have hTypes (i : Fin 6) : Derives Γ (formulaCode w (H i) z B) :=
    SyntaxMixedFormulaJudgment.target_type w (V 2) (images 9) A3 f z B _ _
      (ForcingPreorderLeaves.leaf_at w (V 2) (images 9) A3 f z B raw H N i
        (.conjR (.conjR (.conjR (.conjR hLeaves)))))
  have hLayout := ForcingGlobalWeakening.produce hZ test Reln w z A1 A2 A3 f b B R S K Extra
    raw images C Refl Pre U0 P rows layout hRuntime
  refine eliminate_objects hZ 7 (fun r y => ForcingGlobalWeakening.data test Reln (r w) (r z)
    (r A1) (r A2) (r A3) (r f) (r b) (r B) (r R) (r S) (r K) (r Extra) (r ∘ raw) (r ∘ images)
    (r ∘ C) (r ∘ Refl) (r ∘ Pre) (r ∘ U0) (fun i => r ∘ P i) (r ∘ rows) (r ∘ layout) y) hLayout out ?_
  intro l Δ r y hZ1 lift hData
  let next : Fin 6 → Fin l := fun i => y i.succ
  have hLayout1 := Derives.conjL (.conjR (.conjR hData))
  have hWeakGlobal := Derives.conjR (.conjR (.conjR hData))
  have hExtra1 := SyntaxWeakenFreeOutput.target_type (r w) (r z) (r b) (r B) (r Extra) (y 0)
    (.conjL (.conjR hData))
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hRow1 := of_eq (ForcingTransitiveGuardProof.row_rename _ _ _ _ _ _ G H U F (P 1) N r) (lift hRow)
  have pRow := Derives.conjR (ForcingProofContext.canonical_projections hZ1 test (r w) (r z) (r B)
    (r (C 1)) (r (Refl 1)) (r (Pre 1)) (y 0) (r ∘ G) (r ∘ H) (r ∘ U) (r ∘ F) (r ∘ P 1)
    (r ∘ N) next hw1 hz1 hExtra1 hRow1 hLayout1)
  refine with_second_local_proofs hZ1 (r w) (r z) (r b) (r B) (r Local) (r (layout 3)) (next 3)
    (r Body) (r M) (r I) (r O) (r Name) (r (images 0)) (r (images 1)) hw1 hz1
    (of_eq (successor_rename _ _ r) (lift hB))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hLocal))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hBody))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hM))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hI))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hO))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hName))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hOuter))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hInner))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift (.conjL hMaps)))
    (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ r) (lift (.conjL (.conjR hMaps)))) hWeakGlobal
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pGlobal)) (out.rename r) ?_
  intro l1 Ξ s Weak LocalS hZ2 move hWeak hLocal2 pWide pMember pOrder pName
  let e := s ∘ r
  have carry {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift p))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hLT := Derives.conjR hLocal2
  have hTypes2 (i : Fin 6) := of_eq (formulaCode_rename _ _ _ _ e) (carry (hTypes i))
  have hLayout2 := of_eq (ForcingProofContext.layoutData_rename _ _ _ _ _ (r ∘ H) next s) (move hLayout1)
  have hGlobalT := Derives.conjR (.conjL (.conjR (.conjR (.conjR hLayout2))))
  have hLast := Derives.conjR (.conjR (.conjR (.conjR hLayout2)))
  have hPair := Derives.conjL hLast
  have hWide := Derives.conjR hLast
  have hEq := carry hGuards
  have pM := witness_proof_output (e w) (e z) (e B) LocalS (e M) (e (H 0)) (eq_symm (.conjL hEq)) pMember
  have pO := witness_proof_output (e w) (e z) (e B) LocalS (e O) (e (H 3)) (eq_symm (.conjR hEq)) pOrder
  have pPair := ForcingProofContext.join hZ2 test (e w) (e z) (e B) LocalS (e (H 0)) (e (H 3))
    (s (next 4)) hw2 hz2 hLT (hTypes2 0) (hTypes2 3) (.conjL hPair) pM pO
  have pLocal := ForcingProofContext.join hZ2 test (e w) (e z) (e B) LocalS (s (next 3)) (s (next 4))
    (s (next 5)) hw2 hz2 hLT hGlobalT (.conjR hPair) (.conjL hWide) pWide pPair
  have hBackground := of_eq (formulaCode_rename _ _ _ _ e) (carry (.conjL hRow))
  have pBackground := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e B) LocalS
    (s (next 5)) (e (G 0)) hw2 hz2 hLT (.conjR hWide) hBackground pLocal
    (of_eq (implication_rename test _ _ _ _ _ s) (move pRow))
  have pTrans := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e B) LocalS (e (G 0)) (e (H 5))
    hw2 hz2 hLT hBackground (hTypes2 5) pBackground
    (of_eq (implication_rename test _ _ _ _ _ e) (carry hTrans))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use e Weak LocalS hZ2 carry hWeak hLocal2 pMember pName pTrans)

private def secondWitnessData {m} (w z b B Local Body M Name Order Weak LocalS : Fin m) : Formula m :=
  (SyntaxWeakenFreeSyntax.weakened w z b B Local Weak).conj
    ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak Body) LocalS z B).conj
      ((implication test w z B LocalS M).conj
        ((implication test w z B LocalS Name).conj (implication test w z B LocalS Order))))

private theorem secondWitnessData_rename {m l} (w z b B Local Body M Name Order Weak LocalS : Fin m)
    (r : Fin m → Fin l) :
    (secondWitnessData w z b B Local Body M Name Order Weak LocalS).rename r =
      secondWitnessData (r w) (r z) (r b) (r B) (r Local) (r Body) (r M) (r Name) (r Order) (r Weak) (r LocalS) := by
  simp only [secondWitnessData, Formula.rename, SyntaxWeakenFreeSyntax.weakened_rename,
    FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map, implication_rename]

private def secondWitnessProofs {m} (w z b B Local Body M Name Order : Fin m) : Formula m :=
  existsMany 2 (secondWitnessData (old 2 w) (old 2 z) (old 2 b) (old 2 B) (old 2 Local) (old 2 Body)
    (old 2 M) (old 2 Name) (old 2 Order) (slot 2 0) (slot 2 1))

private theorem secondWitnessProofs_rename {m l} (w z b B Local Body M Name Order : Fin m) (r : Fin m → Fin l) :
    (secondWitnessProofs w z b B Local Body M Name Order).rename r =
      secondWitnessProofs (r w) (r z) (r b) (r B) (r Local) (r Body) (r M) (r Name) (r Order) := by
  simp only [secondWitnessProofs, existsMany_rename, secondWitnessData_rename, lift_old, lift_slot]


-- Retain the weakening and top-instance executions of the actual name field.
-- The old body is identified by its existential constructor in both traces.
private theorem name_through_fresh_opening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z A B f b c d t Prefix Selected Tail Body Parent M O E I Base j p : Fin m)
    (s : Fin 9 → Fin m) (v : Fin 16 → Fin m)
    (images : Fin 10 → Fin m) (u : Fin 9 → Fin m) (fields : Fin 4 → Fin m)
    (hScope : Derives Γ (ForcingExistTailOpening.scopeData w Prefix Selected A f z b Parent Base j p s v))
    (hOpen : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z A f B b c d t Prefix Selected Tail Body Parent images u))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (u 7) (images 9) B f z d M O E I (u 8) fields))
    (hOuter : Derives Γ (binaryCode 0 w M I Body))
    (hInner : Derives Γ (binaryCode 0 w O E I)) :
    Derives Γ (.ex ((SyntaxWeakenFreeSyntax.weakened w.castSucc c.castSucc b.castSucc d.castSucc (v 8).castSucc (Fin.last m)).conj
      (SyntaxTopFormulaSyntax.instantiated w.castSucc z.castSucc d.castSucc c.castSucc t.castSucc (Fin.last m) (fields 3).castSucc))) := by
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hNext := Derives.conjL (.conjR (.conjR (.conjR (.conjR hInput))))
  have hLift := Derives.conjR (.conjR (.conjR (.conjR hOpen)))
  have hAtWeak := Derives.conjL (.conjR hLift)
  have hEnd := Derives.conjR (.conjR (.conjR (.conjR (.conjR hLift))))
  have hInverse := Derives.conjL (.conjR hEnd)
  have hOps := Derives.conjR (.conjR (.conjR (.conjR hInverse)))
  have hData := Derives.conjL hScope
  have eqOld := SyntaxLogicalFields.single_fields hZ 10 w (u 4) (v 0) Parent hw (.conjL hEnd) (.conjL (.conjL hData))
  let oldWeak := SyntaxWeakenFreeSyntax.weakened w.castSucc c.castSucc b.castSucc d.castSucc (Fin.last m) (u 5).castSucc
  have hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w c b d (v 0) (u 5)) :=
    of_eq (by simp only [oldWeak, Formula.instantiate, SyntaxWeakenFreeSyntax.weakened_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst oldWeak eqOld (of_eq (by simp only [oldWeak, Formula.instantiate, SyntaxWeakenFreeSyntax.weakened_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjL hOps)))
  have hInst := Derives.conjR hOps
  have hTy := SyntaxWeakenFreeOutput.source_type hZ w c b d (v 0) (u 5) hw hWeak
  have hNat := Derives.conjR (FormulaCodeProperties.guards w (v 0) c b hTy)
  have hWeakFields := ForcingRawModalBody.nested_from_query hZ 0 w (u 2) (u 3) B f c d M O E I Body (u 5)
    hw hOuter hInner hAtWeak
  let out : Formula m := .ex ((SyntaxWeakenFreeSyntax.weakened w.castSucc c.castSucc b.castSucc d.castSucc (v 8).castSucc (Fin.last m)).conj
    (SyntaxTopFormulaSyntax.instantiated w.castSucc z.castSucc d.castSucc c.castSucc t.castSucc (Fin.last m) (fields 3).castSucc))
  refine eliminate_objects hZ 4 (fun r x =>
    ForcingRawModalBody.nestedData 0 (r w) (r (u 2)) (r (u 3)) (r B) (r f) (r c) (r d)
      (r M) (r O) (r E) (r I) (r (u 5)) x) hWeakFields out ?_
  intro l Δ r x hZ1 lift hW
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hNext1 := of_eq (successor_rename _ _ r) (lift hNext)
  have hcn : Derives Δ (.mem (r c) (r w)) := lift (.conjL hNat)
  have hbn : Derives Δ (.mem (r b) (r w)) := lift (.conjR hNat)
  have hWeak1 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak)
  have hInst1 := of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ r) (lift hInst)
  have hF := of_eq (ForcingRawModalBody.nestedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ fields r) (lift hFields)
  have oldOuter := of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL (.conjL (.conjR hData))))
  have oldInner := of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL (.conjL (.conjR (.conjR hData)))))
  have weakRest := Derives.conjR (.impE (.conjL (SyntaxWeakenFreeLogicalInternal.binary_iff hZ1 0
    (r w) (r c) (r b) (r d) (r (v 0)) (r (u 5)) (r (v 5)) (r (v 6)) (x 1) (x 0)
    hw1 hcn hbn hNext1 oldOuter (.conjL (.conjL hW)))) hWeak1)
  have weakName := Derives.conjR (.impE (.conjL (SyntaxWeakenFreeLogicalInternal.binary_iff hZ1 0
    (r w) (r c) (r b) (r d) (r (v 6)) (x 0) (r (v 7)) (r (v 8)) (x 2) (x 3)
    hw1 hcn hbn hNext1 oldInner (.conjL (.conjR hW)))) weakRest)
  have hTop := SyntaxTopFormulaTyping.instantiate_input hZ1 (r w) (r z) (r d) (r c) (r t) (r (u 5)) (r (u 8)) hw1 hInst1
  have instRest := Derives.conjR (.impE (.conjL (SyntaxTopFormulaLogicalEndpoints.instantiate_binary_iff hZ1 0
    (r w) (r z) (r d) (r c) (r t) (r (u 5)) (r (u 8)) (x 1) (x 0) (r (fields 1)) (r (fields 0))
    hw1 hTop (.conjL (.conjL hW)) (.conjL (.conjL hF)))) hInst1)
  have hTopRest := SyntaxTopFormulaTyping.instantiate_input hZ1 (r w) (r z) (r d) (r c) (r t)
    (x 0) (r (fields 0)) hw1 instRest
  have instName := Derives.conjR (.impE (.conjL (SyntaxTopFormulaLogicalEndpoints.instantiate_binary_iff hZ1 0
    (r w) (r z) (r d) (r c) (r t) (x 0) (r (fields 0)) (x 2) (x 3) (r (fields 2)) (r (fields 3))
    hw1 hTopRest (.conjL (.conjR hW)) (.conjL (.conjR hF)))) instRest)
  have result : Derives Δ (.ex ((SyntaxWeakenFreeSyntax.weakened (r w).castSucc (r c).castSucc (r b).castSucc
      (r d).castSucc (r (v 8)).castSucc (Fin.last l)).conj
    (SyntaxTopFormulaSyntax.instantiated (r w).castSucc (r z).castSucc (r d).castSucc (r c).castSucc
      (r t).castSucc (Fin.last l) (r (fields 3)).castSucc))) := by
    apply Derives.exI (x 3)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxWeakenFreeSyntax.weakened_rename,
      SyntaxTopFormulaSyntax.instantiated_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI weakName instName)
  exact of_eq (by simp only [out, Formula.rename, SyntaxWeakenFreeSyntax.weakened_rename,
    SyntaxTopFormulaSyntax.instantiated_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) result

private def nameExecution {m} (w z b c d t Name Open : Fin m) (weak : Fin m) : Formula m :=
  (SyntaxWeakenFreeSyntax.weakened w c b d Name weak).conj
    (SyntaxTopFormulaSyntax.instantiated w z d c t weak Open)

private theorem equal_fresh_name_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b c d t N N' Open Open' : Fin m) (hw : Derives Γ (omega w))
    (eq : Derives Γ (.equal N N'))
    (hN : Derives Γ (.ex (nameExecution w.castSucc z.castSucc b.castSucc c.castSucc d.castSucc
      t.castSucc N.castSucc Open.castSucc (Fin.last m))))
    (hN' : Derives Γ (.ex (nameExecution w.castSucc z.castSucc b.castSucc c.castSucc d.castSucc
      t.castSucc N'.castSucc Open'.castSucc (Fin.last m)))) :
    Derives Γ (.equal Open Open') := by
  let out : Formula m := .equal Open Open'
  refine eliminate_objects hZ 1 (fun r v => nameExecution (r w) (r z) (r b) (r c) (r d) (r t) (r N) (r Open) (v 0))
    hN out ?_
  intro l Δ r v hZ1 lift hL
  have hR : Derives Δ (.ex (nameExecution (r w).castSucc (r z).castSucc (r b).castSucc (r c).castSucc
      (r d).castSucc (r t).castSucc (r N').castSucc (r Open').castSucc (Fin.last l))) :=
    of_eq (by simp only [nameExecution, Formula.rename, SyntaxWeakenFreeSyntax.weakened_rename,
      SyntaxTopFormulaSyntax.instantiated_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) (lift hN')
  refine eliminate_objects hZ1 1 (fun e u => nameExecution (e (r w)) (e (r z)) (e (r b)) (e (r c)) (e (r d))
    (e (r t)) (e (r N')) (e (r Open')) (u 0)) hR (out.rename r) ?_
  intro l' Ξ e u hZ2 move hR
  let g := e ∘ r
  let X := e (v 0)
  let Y := u 0
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Ξ (F.rename g) :=
    of_eq (SourceAlgebra.rename_comp F r e) (move (lift hF))
  have hw2 := of_eq (omega_rename _ g) (carry hw)
  have eq2 : Derives Ξ (.equal (g N) (g N')) := carry eq
  have weakL := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (move (.conjL hL))
  have instL := of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ e) (move (.conjR hL))
  let P := SyntaxWeakenFreeSyntax.weakened (g w).castSucc (g c).castSucc (g b).castSucc (g d).castSucc
    (Fin.last l') X.castSucc
  have weakL' : Derives Ξ (SyntaxWeakenFreeSyntax.weakened (g w) (g c) (g b) (g d) (g N') X) :=
    of_eq (by simp only [P, Formula.instantiate, SyntaxWeakenFreeSyntax.weakened_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P eq2 (of_eq (by simp only [P, Formula.instantiate, SyntaxWeakenFreeSyntax.weakened_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl) weakL))
  have weakEq := SyntaxWeakenFreeUnique.unique hZ2 (g w) (g c) (g b) (g d) (g N') X Y hw2 weakL' (.conjL hR)
  let Q := SyntaxTopFormulaSyntax.instantiated (g w).castSucc (g z).castSucc (g d).castSucc (g c).castSucc
    (g t).castSucc (Fin.last l') (g Open).castSucc
  have instL' : Derives Ξ (SyntaxTopFormulaSyntax.instantiated (g w) (g z) (g d) (g c) (g t) Y (g Open)) :=
    of_eq (by simp only [Q, Formula.instantiate, SyntaxTopFormulaSyntax.instantiated_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst Q weakEq (of_eq (by simp only [Q, Formula.instantiate, SyntaxTopFormulaSyntax.instantiated_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl) instL))
  exact SyntaxTopFormulaUnique.instantiate_unique hZ2 (g w) (g z) (g d) (g c) (g t) Y (g Open) (g Open')
    hw2 instL' (.conjR hR)



private theorem existential_child_source {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A B C f j N Nc : Fin m) (hw : Derives Γ (omega w))
    (h : Derives Γ (ForcingExistChildCode.compiled w a A B C f j N Nc)) :
    Derives Γ ((successor C B).conj (formulaCode w N A f)) := by
  refine eliminate_objects hZ 12 (fun r x =>
    ForcingExistChildCode.data (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Nc) x) h _ ?_
  intro l Δ r x hZ1 lift hData
  have tail := Derives.conjR (.conjR (.conjR (.conjR hData)))
  have shift := Derives.conjL (.conjR (.conjR (.conjR hData)))
  have hQuery := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR tail))))))
  have result : Derives Δ ((successor (r C) (r B)).conj (formulaCode (r w) (r N) (r A) (r f))) :=
    .conjI (.conjL shift) (SyntaxMixedFormulaJudgmentTyping.source_type hZ1 (r w) (x 10) (x 11)
    (r A) (r f) (r C) (r f) (r N) (r Nc) (of_eq (omega_rename _ r) (lift hw)) hQuery)
  exact of_eq (by simp only [Formula.rename, successor_rename, formulaCode_rename]) result

private def targetWitnessData {m}
    (w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O Name Inner Base q s : Fin m)
    (x : Fin 25 → Fin m) : Formula m :=
  let v : Fin 10 → Fin m := fun i => x ((i.castAdd 13).natAdd 2)
  let u : Fin 9 → Fin m := fun i => x (((i.castAdd 4).natAdd 10).natAdd 2)
  let fields : Fin 4 → Fin m := fun i => x (((i.natAdd 9).natAdd 10).natAdd 2)
  (SyntaxWeakenFreeSyntax.weakened w z oldScope b OldTail (x 0)).conj
    ((substituted w Prefix Selected A f z b Tail (x 0)).conj
      ((ForcingReflexiveImages.replacement w f z d Base j (x 1) (v 9)).conj
        ((StructuralListFieldSyntax.field w (v 8) z q).conj
          ((ForcingFreshParentOpening.quantifiedData false w z A f B b c d s Prefix Selected Tail Body (x 0) v u).conj
            (ForcingRawModalBody.nestedData 0 w (u 7) (v 9) B f z d M O Name Inner (u 8) fields)))))

private theorem targetWitnessData_rename {m l}
    (w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O Name Inner Base q s : Fin m)
    (x : Fin 25 → Fin m) (r : Fin m → Fin l) :
    (targetWitnessData w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O Name Inner Base q s x).rename r =
      targetWitnessData (r w) (r z) (r A) (r B) (r f) (r j) (r oldScope) (r b) (r d) (r c) (r Prefix) (r Selected)
        (r Tail) (r Body) (r OldTail) (r M) (r O) (r Name) (r Inner) (r Base) (r q) (r s) (r ∘ x) := by
  simp only [targetWitnessData, Formula.rename, SyntaxWeakenFreeSyntax.weakened_rename,
    substituted_rename, ForcingReflexiveImages.replacement_rename, StructuralListFieldSyntax.field_rename,
    ForcingFreshParentOpening.quantifiedData_rename, ForcingRawModalBody.nestedData_rename, Function.comp_apply]

private def targetWitnessResult {m}
    (w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O Name Inner Base q s MemberLeaf OrderLeaf NameLeaf : Fin m) : Formula m :=
  existsMany 25 ((targetWitnessData (old 25 w) (old 25 z) (old 25 A) (old 25 B) (old 25 f) (old 25 j)
    (old 25 oldScope) (old 25 b) (old 25 d) (old 25 c) (old 25 Prefix) (old 25 Selected) (old 25 Tail) (old 25 Body) (old 25 OldTail)
    (old 25 M) (old 25 O) (old 25 Name) (old 25 Inner) (old 25 Base) (old 25 q) (old 25 s) (slot 25)).conj
      ((Formula.equal (old 25 MemberLeaf) (slot 25 22)).conj
        ((Formula.equal (old 25 OrderLeaf) (slot 25 23)).conj
          (.equal (old 25 NameLeaf) (slot 25 24)))))

private theorem targetWitnessResult_rename {m l}
    (w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O Name Inner Base q s MemberLeaf OrderLeaf NameLeaf : Fin m) (r : Fin m → Fin l) :
    (targetWitnessResult w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O Name Inner Base q s MemberLeaf OrderLeaf NameLeaf).rename r =
      targetWitnessResult (r w) (r z) (r A) (r B) (r f) (r j) (r oldScope) (r b) (r d) (r c) (r Prefix) (r Selected)
        (r Tail) (r Body) (r OldTail) (r M) (r O) (r Name) (r Inner) (r Base) (r q) (r s)
        (r MemberLeaf) (r OrderLeaf) (r NameLeaf) := by
  simp only [targetWitnessResult, existsMany_rename, Formula.rename, targetWitnessData_rename, Function.comp_def, lift_old, lift_slot]

-- Open the original q-tail at the same s as the source witness. The old
-- selected free condition and the q prefix are weakened independently.
private theorem open_target_existential {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A B f j oldScope b d c R Base Prefix Name Selected OldTail Tail Body M O E I p q q' s MemberLeaf OrderLeaf NameLeaf : Fin m)
    (images : Fin 10 → Fin m)
    (hNext : Derives Γ (ForcingWeakenedImages.data w z f z b d R Base images))
    (hOldTail : Derives Γ (ForcingDensityInstantiation.weakenedTailResult w z A f oldScope b Prefix Selected Tail OldTail))
    (hName : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b Name))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w q Name Prefix))
    (hOld : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j p Selected))
    (hp : Derives Γ (SyntaxTermSyntax.term w z b p)) (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hRenameQ : Derives Γ (SyntaxRenameTermSyntax.renamed w (images 2) (images 3) z b z d q q'))
    (hSCode : Derives Γ (SyntaxVariableSyntax.code false w z s))
    (hSTerm : Derives Γ (SyntaxTermSyntax.term w z d s))
    (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hc : Derives Γ (successor c z))
    (hBinder : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w Body Tail))
    (hOuter : Derives Γ (binaryCode 0 w M I Body))
    (hInner : Derives Γ (binaryCode 0 w O E I))
    (matchFields : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 25 → Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (targetWitnessData (r w) (r z) (r A) (r B) (r f) (r j) (r oldScope) (r b) (r d) (r c)
        (r Prefix) (r Selected) (r Tail) (r Body) (r OldTail) (r M) (r O) (r E) (r I) (r (images 9)) (r q') (r s) v) →
      Derives Δ ((Formula.equal (r MemberLeaf) (v 22)).conj ((Formula.equal (r OrderLeaf) (v 23)).conj (.equal (r NameLeaf) (v 24))))) :
    Derives Γ (targetWitnessResult w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O E I (images 9) q' s MemberLeaf OrderLeaf NameLeaf) := by
  let out := targetWitnessResult w z A B f j oldScope b d c Prefix Selected Tail Body OldTail M O E I (images 9) q' s MemberLeaf OrderLeaf NameLeaf
  have hMaps := Derives.conjL (.conjR hNext)
  have hw := Derives.conjL (.conjL hNext)
  have hScope := Derives.conjL (.conjR (.conjL hNext))
  have hIndex : Derives Γ (SyntaxIndexMapSyntax.maps w (images 2) (images 3) z b z d) :=
    .conjI (.conjR (.conjL (.conjR (.conjR hMaps)))) (.conjR (.conjR (.conjR (.conjR hMaps))))
  have hRename := SyntaxRenameTermExistence.for_term hZ w (images 2) (images 3) z b z d p hw hIndex hp
  refine eliminate_objects hZ 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (SyntaxRenameTermSyntax.renamed (r w) (r (images 2)) (r (images 3)) (r z) (r b) (r z) (r d) (r p) (x 0)))
    hRename out ?_
  intro l Δ r ps hZ1 lift hRenameP
  refine eliminate_objects hZ1 1 (fun t x => (SyntaxWeakenFreeSyntax.weakened (t (r w)) (t (r z))
    (t (r oldScope)) (t (r b)) (t (r OldTail)) (x 0)).conj
      (substituted (t (r w)) (t (r Prefix)) (t (r Selected)) (t (r A)) (t (r f))
        (t (r z)) (t (r b)) (t (r Tail)) (x 0)))
    (of_eq (ForcingDensityInstantiation.weakenedTailResult_rename _ _ _ _ _ _ _ _ _ _ r) (lift hOldTail))
    (out.rename r) ?_
  intro l1 Ξ t target hZ2 move hTarget
  let e := t ∘ r
  have carry {F : Formula m} (p0 : Derives Γ F) : Derives Ξ (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r t) (move (lift p0))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hPrefixType := Derives.conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ2
    (e w) (e Prefix) (e Selected) (e A) (e f) (e z) (e b) (e Tail) (target 0) hw2 (.conjR hTarget)))
  have hName2 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hName)
  have hA2 := of_eq (successor_rename _ _ e) (carry hA)
  have hzA := SyntaxIndexLiftOrder.zero_member hZ2 (e w) (e a) (e A) (e z) hw2 (.conjL hName2) hA2 hz2
  apply of_eq (SourceAlgebra.rename_comp out r t).symm
  refine ForcingWeakenedOverwrite.with_selected_existential_images hZ2 (e w) (e z) (e a) (e A) (e f) (e b) (e d)
    (e R) (e Base) (e Prefix) (e Name) (e Selected) (e j) (e p) (t (ps 0)) (e q) (e q') (e ∘ images)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images e) (carry hNext))
    hPrefixType hName2 hz2 hzA (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hq))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hPrefix))
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hRenameQ))
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ t) (move (.conjR hRenameP)))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hOld)) (out.rename e) ?_
  intro l2 Ω u v hZ3 extend hImages hReplace hField
  let g := u ∘ e
  have move3 {F : Formula m} (p0 : Derives Γ F) : Derives Ω (F.rename g) :=
    of_eq (SourceAlgebra.rename_comp F e u) (extend (carry p0))
  apply of_eq (SourceAlgebra.rename_comp out e u).symm
  refine ForcingDensityInstantiation.with_fresh_existential_body_at_images hZ3
    (g w) (g z) (g A) (g B) (g f) (g b) (g c) (g d) (g s) (g Prefix) (g Selected)
    (g Tail) (g Body) (u (target 0)) (g M) (g O) (g E) (g I) v
    (of_eq (omega_rename _ g) (move3 hw)) (of_eq (empty_rename _ g) (move3 hz))
    (of_eq (successor_rename _ _ g) (move3 hB)) (of_eq (successor_rename _ _ g) (move3 hc))
    (of_eq (successor_rename _ _ g) (move3 hScope))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ g) (move3 hSCode))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ g) (move3 hSTerm))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ g) (move3 hBinder))
    (of_eq (binaryCode_rename _ _ _ _ _ g) (move3 hOuter))
    (of_eq (binaryCode_rename _ _ _ _ _ g) (move3 hInner))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (extend (.conjR hTarget))) hImages (out.rename g) ?_
  intro l3 Θ h opened fields hZ4 last hOpened hFields
  let k := h ∘ g
  have carry4 {F : Formula l1} (p0 : Derives Ξ F) : Derives Θ (F.rename (h ∘ u)) :=
    of_eq (SourceAlgebra.rename_comp F u h) (last (extend p0))
  apply of_eq (SourceAlgebra.rename_comp out g h).symm
  apply of_eq (targetWitnessResult_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k).symm
  let values : Fin 25 → Fin l3 :=
    Fin.addCases (motive := fun _ => Fin l3) (SyntaxAtomSyntax.two (h (u (target 0))) (h (u (t (ps 0)))))
      (Fin.addCases (motive := fun _ => Fin l3) (h ∘ v) (Fin.addCases (motive := fun _ => Fin l3) opened fields))
  have hPayload := Derives.conjI
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ (h ∘ u)) (carry4 (.conjL hTarget)))
    (.conjI (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ (h ∘ u)) (carry4 (.conjR hTarget)))
      (.conjI (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ h) (last hReplace))
        (.conjI (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ h) (last hField))
          (.conjI hOpened hFields))))
  have hData : Derives Θ (targetWitnessData (k w) (k z) (k A) (k B) (k f) (k j) (k oldScope) (k b)
      (k d) (k c) (k Prefix) (k Selected) (k Tail) (k Body) (k OldTail) (k M) (k O) (k E) (k I)
      (k (images 9)) (k q') (k s) values) := of_eq (by
    simp only [targetWitnessData, values, Fin.addCases_left, Fin.addCases_right, Function.comp_def]
    rfl) hPayload
  have lift4 {F : Formula m} (p0 : Derives Γ F) : Derives Θ (F.rename k) :=
    of_eq (SourceAlgebra.rename_comp F g h) (last (move3 p0))
  have hEq := matchFields k values hZ4 lift4 hData
  apply HornBinderRules.intro_many 25 _ values
  have hAssign : assign 25 values ∘ slot 25 = values := funext (assign_slot 25 values)
  exact of_eq (by simp only [Formula.rename, targetWitnessData_rename, assign_old, assign_slot, hAssign])
    (.conjI hData hEq)

/-- Replay the two successive witness queries in the original existential
density clause. The first witness is the reflexive condition of the second
query and both queries use the same inherited preorder and free table. -/
theorem with_existential_witnesses {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j N Child b c d t L S D E G W H body Parent A1 A2 A3 K R Base Sel OldPre : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 8 → Fin m)
    (sv : Fin 7 → Fin m) (outputs : Fin 4 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hExist : Derives Γ (ForcingRawModalBody.existentialRecord Reln Dom w z a f A B C b c d t L S
      j Child N body Parent images opened cv sv))
    (hQueries : Derives Γ (ForcingRawModalBody.data w (opened 7) (images 9) A f z d
      (cv 2) (cv 3) (sv 4) (sv 5) (opened 8) outputs))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hWeakG : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hProof : Derives Γ (implication test w z b G E))
    (hH : Derives Γ (formulaCode w H z d)) (hW : Derives Γ (formulaCode w W z d))
    (hToW : Derives Γ (implication test w z d H W))
    (pQ : Derives Γ (implication test w z d H (outputs 1)))
    (pOrder : Derives Γ (implication test w z d H (outputs 2)))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hOldPre : Derives Γ (substituted w R Base z f z d (raw 0) OldPre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z d Sel))
    (hBaseUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Sel (images 9)))
    (pOldPre : Derives Γ (implication test w z d H OldPre))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l)
      (Br Fresh Rr Sr Nr Sq Name Extra Local OrderR TailR Bound Pfx TailS : Fin l)
      (ds : Fin 5 → Fin l) (v : Fin 10 → Fin l) (u : Fin 9 → Fin l)
      (Refl Pre U0 : Fin 2 → Fin l) (P : Fin 2 → Fin 3 → Fin l)
      (nextImages : Fin 10 → Fin l) (rows : Fin 48 → Fin l) (layout : Fin 6 → Fin l)
      (secondImages : Fin 10 → Fin l) (secondOpen : Fin 9 → Fin l) (secondFields : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename ρ)) →
      Derives Δ (ForcingFreshParentOpening.quantifiedData false (ρ w) (ρ z) (ρ A) (ρ f) (ρ B)
        (ρ d) (ρ c) Br (P 0 1) Bound (ρ (images 9)) (ds 2) (ds 1) TailR v u) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (ρ w) (ρ z) (ρ d) Br (ρ H) Extra) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (ρ w)
        (SyntaxAtomSyntax.two Extra (u 8)) Local (ρ z) Br) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ d) (ρ H) TailR) →
      Derives Δ (ForcingRawModalBody.globalModalInput test Reln (ρ w) (ρ z) (ρ a) (ρ f) (ρ j)
        Br Fresh Rr Sr Name Sq Nr (ρ A1) (ρ A2) (ρ A3) (ρ K) Extra (ρ ∘ raw)
        nextImages (fun _ => ρ c) Refl Pre U0 P rows layout) →
      Derives Δ (.equal (ForcingMemberRows.leafFields (fun i => rows (i.castAdd 24)) 4) OrderR) →
      Derives Δ (implication test (ρ w) (ρ z) Br Local (layout 3)) →
      Derives Δ (StructuralListSyntax.consCode (ρ w) (P 0 1) Name Pfx) →
      Derives Δ (StructuralListSyntax.consCode (ρ w) (P 0 2) Name (v 8)) →
      Derives Δ (ForcingDensityInstantiation.weakenedTailResult (ρ w) (ρ z) (ρ A) (ρ f)
        (ρ d) Br (v 8) (v 9) (ρ (sv 4)) (ρ (outputs 3))) →
      Derives Δ (ForcingExistTailOpening.scopeResult (ρ w) Pfx Nr (ρ A) (ρ f) (ρ z) Br TailS
        Sr (ρ j) (P 0 1) (ForcingExistTailOpening.shellCodes (ρ (cv 4)) (ρ (cv 5))
          (ρ (cv 6)) (ρ (cv 7)) (ρ ∘ sv))) →
      Derives Δ (ForcingReflexiveImages.replacement (ρ w) (ρ f) (ρ z) Fresh (nextImages 9)
        (ρ j) (P 1 1) (secondImages 9)) →
      Derives Δ (StructuralListFieldSyntax.field (ρ w) (secondImages 8) (ρ z) (P 1 1)) →
      Derives Δ (ForcingFreshParentOpening.quantifiedData false (ρ w) (ρ z) (ρ A) (ρ f) (ρ B)
        Br (ρ c) Fresh (P 1 0) Pfx Nr (ρ (sv 4)) (ρ (sv 3)) TailS secondImages secondOpen) →
      Derives Δ (ForcingRawModalBody.nestedData 0 (ρ w) (secondOpen 7) (secondImages 9) (ρ B) (ρ f)
        (ρ z) Fresh (ρ (cv 4)) (ρ (cv 5)) (ρ (sv 1)) (ρ (sv 2)) (secondOpen 8) secondFields) →
      Derives Δ (let row : Fin 24 → Fin l := fun i => rows (i.addNat 24)
        (Formula.equal (ForcingMemberRows.leafFields row 0) (secondFields 1)).conj
          (Formula.equal (ForcingMemberRows.leafFields row 3) (secondFields 2))) →
      Derives Δ (let freshRow : Fin 24 → Fin l := fun i => rows (i.addNat 24)
        let background := ForcingMemberRows.backgroundFields freshRow 0
        let guards := ForcingMemberRows.leafFields freshRow
        (implication test (ρ w) (ρ z) Fresh background (guards 0)).conj
          (implication test (ρ w) (ρ z) Fresh background (guards 5))) →
      Derives Δ (implication test (ρ w) (ρ z) Br Local TailS) →
      Derives Δ (secondWitnessProofs (ρ w) (ρ z) Br Fresh Local (secondOpen 8) (secondFields 1)
        (secondFields 3) (ForcingMemberRows.leafFields (fun i => rows (i.addNat 24)) 5)) →
      Derives Δ (targetWitnessResult (ρ w) (ρ z) (ρ A) (ρ B) (ρ f) (ρ j) (ρ d) Br Fresh (ρ c)
        (v 8) (v 9) (ρ (sv 4)) (ρ (sv 3)) (ρ (outputs 3)) (ρ (cv 4)) (ρ (cv 5))
        (ρ (sv 1)) (ρ (sv 2)) (nextImages 9) (P 1 2) (P 1 0)
        (ForcingMemberRows.leafFields (fun i => rows (i.addNat 24)) 0)
        (ForcingMemberRows.leafFields (fun i => rows (i.addNat 24)) 5) (secondFields 3)) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  refine ForcingDensityInstantiation.with_existential_density_witness hZ Reln Dom w z a A B C f j N Child
    b c d t L S D E G W H body Parent images opened cv sv outputs hB hExist hQueries hCompiled hQuery
    hWeakG hProof hH hW hToW pQ pOrder out ?_
  intro l Δ s Br r q Name Fr TailR Bound OrderHead OrderCode MemberQ Extra Local density ds v u x
    hZ1 move pTailR hOpen hq hName hQPrefix hQTail hFr hAtR hWeakExtra hMQ hMR hOrder hLocal pExtra pMQ pMR pRleQ pAtR
  let membersQ : Fin 4 → Fin l :=
    Fin.cases (s A) (Fin.cases (s (cv 1)) (SyntaxAtomSyntax.two (s (cv 2)) MemberQ))
  let membersR : Fin 4 → Fin l :=
    Fin.cases (s B) (Fin.cases (density 1) (SyntaxAtomSyntax.two (density 4) (x 1)))
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hc := Derives.conjL (.conjR (.conjR (.conjR hInput)))
  have hr := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hInput))))))
  have hOldPre1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hOldPre)
  have hBase := Derives.conjR (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ1
    (s w) (s R) (s Base) (s z) (s f) (s z) (s d) (s (raw 0)) (s OldPre) hw hOldPre1))
  refine ForcingWeakenedOverwrite.with_base_of_update hZ1 (s w) (s A) (s f) (s z) (s d) Br
    Bound (s Base) (s j) (s Sel) (s (images 9)) v (.conjL (.conjR hOpen)) hBase
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (move hBaseUpdate)) (out.rename s) ?_
  intro l1 Δ1 e baseV sel hZ2 advance hBaseImages hSel1 hUpdate
  let e0 := e ∘ s
  have move1 {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e0) :=
    of_eq (SourceAlgebra.rename_comp F s e) (advance (move h))
  have hw1 := of_eq (omega_rename _ e) (advance hw)
  have hz1 := of_eq (empty_rename _ e) (advance hz)
  have hr1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (advance hr)
  have hFree := Derives.conjR (SyntaxMixedImageCodePairs.term_lists (e0 w) (baseV 6) (baseV 7)
    (e0 A) (e0 f) (e0 z) (e Br) (baseV 8) (baseV 9) (.conjR (.conjR (.conjR (.conjR hBaseImages)))))
  have hRdirect := ForcingReflexiveImages.replacement_after_replacement hZ2 (e0 w) (e0 f) (e0 z)
    (e Br) (baseV 9) (e0 j) sel (e (v 9)) (e r) (e Fr) hw1 hFree hr1 hUpdate
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (advance hFr))
  apply of_eq (SourceAlgebra.rename_comp out s e).symm
  refine ForcingDensityInstantiation.with_raised_preorder hZ2 (e0 w) (e0 z) (e0 A) (e0 f) (e0 d) (e Br)
    (e Bound) (e0 Base) (e0 R) (e0 (raw 0)) (e0 OldPre) (e0 H) (e Extra) baseV hw1 hz1 hBaseImages
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e0) (move1 hOldPre))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (advance hWeakExtra))
    (of_eq (implication_rename test _ _ _ _ _ e0) (move1 pOldPre)) (out.rename e0) ?_
  intro l2 Δ2 g Rr PriorPre hZ3 extend hR hS hPre pPre
  let e1 := g ∘ e
  let e2 := g ∘ e0
  have move2 {F : Formula l} (h : Derives Δ F) : Derives Δ2 (F.rename e1) :=
    of_eq (SourceAlgebra.rename_comp F e g) (extend (advance h))
  have move3 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename e2) :=
    of_eq (SourceAlgebra.rename_comp F e0 g) (extend (move1 h))
  have hw2 := of_eq (omega_rename _ g) (extend hw1)
  have hz2 := of_eq (empty_rename _ g) (extend hz1)
  have hq2 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e1) (move2 hq)
  have hWeak2 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e1) (move2 hWeakExtra)
  have hExtra2 := SyntaxWeakenFreeOutput.target_type (e2 w) (e2 z) (e2 d) (e1 Br) (e2 H) (e1 Extra) hWeak2
  have hRange := Derives.conjR (.conjR (FormulaCodeProperties.guards _ _ _ _ hExtra2))
  have hQdirect := ForcingReflexiveImages.exists_replacement hZ3 (e2 w) (e2 f) (e2 z) (e1 Br) (g (baseV 9))
    (e2 j) (e1 q) hw2 hS hq2
  apply of_eq (SourceAlgebra.rename_comp out e0 g).symm
  refine eliminate_objects hZ3 1 (fun h y => ForcingReflexiveImages.replacement (h (e2 w)) (h (e2 f))
    (h (e2 z)) (h (e1 Br)) (h (g (baseV 9))) (h (e2 j)) (h (e1 q)) (y 0)) hQdirect (out.rename e2) ?_
  intro l3 Δ3 h y hZ4 step hQdirect3
  refine InternalProofTemplates.eliminate_successor hZ4 (h (e2 w)) (h (e1 Br))
    (of_eq (omega_rename _ h) (step hw2)) (step hRange) ((out.rename e2).rename h) ?_
  intro l4 Δ4 i Fresh hZ5 step2 hFresh
  let n := i ∘ h
  let σ := n ∘ e1
  let τ := n ∘ e2
  have carry4 {F : Formula l2} (p : Derives Δ2 F) : Derives Δ4 (F.rename n) :=
    of_eq (SourceAlgebra.rename_comp F h i) (step2 (step p))
  have carry5 {F : Formula l} (p : Derives Δ F) : Derives Δ4 (F.rename σ) :=
    of_eq (SourceAlgebra.rename_comp F e1 n) (carry4 (move2 p))
  have carry6 {F : Formula m} (p : Derives Γ F) : Derives Δ4 (F.rename τ) :=
    of_eq (SourceAlgebra.rename_comp F e2 n) (carry4 (move3 p))
  have hw4 := of_eq (omega_rename _ n) (carry4 hw2)
  have hz4 := of_eq (empty_rename _ n) (carry4 hz2)
  have hExtra4 := of_eq (formulaCode_rename _ _ _ _ n) (carry4 hExtra2)
  have hLocal4 := of_eq (formulaCode_rename _ _ _ _ σ) (carry5 (.conjR hLocal))
  have hPre4 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ n) (carry4 hPre)
  have hPreT := SyntaxMixedFormulaJudgment.target_type (τ w) (n Rr) (n (g (baseV 9))) (τ z) (τ f)
    (τ z) (σ Br) (τ (raw 0)) (n PriorPre) hPre4
  have pExtra4 := of_eq (implication_rename test _ _ _ _ _ σ) (carry5 pExtra)
  have pPre4 := ForcingRelationGuardProof.chain hZ5 test (τ w) (τ z) (σ Br) (σ Local) (σ Extra) (n PriorPre)
    hw4 hz4 hLocal4 hExtra4 hPreT pExtra4 (of_eq (implication_rename test _ _ _ _ _ n) (carry4 pPre))
  have hRdirect4 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ (n ∘ g))
    (of_eq (SourceAlgebra.rename_comp _ g n) (carry4 (extend hRdirect)))
  apply of_eq (SourceAlgebra.rename_comp _ h i).symm
  apply of_eq (SourceAlgebra.rename_comp out e2 n).symm
  have hSelection4 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ (n ∘ g))
    (of_eq (SourceAlgebra.rename_comp _ g n) (carry4 (extend hUpdate)))
  have hSelectionTerm4 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (n ∘ g))
    (of_eq (SourceAlgebra.rename_comp _ g n) (carry4 (extend hSel1)))
  refine with_witness_preorder hZ5 Reln (τ w) (τ z) (τ a) (τ f) (τ j) (σ Br) Fresh
    (n Rr) (n (g (baseV 9))) (σ Name) (i (y 0)) (σ Fr) (τ A1) (τ A2) (τ A3) (τ K) (τ c)
    (σ Extra) (σ q) (σ r) (τ A) (σ OrderHead) (σ OrderCode) (σ (x 2)) (σ (v 9)) (n (g sel))
    (τ ∘ raw) (σ Local) (n PriorPre) (σ ∘ membersQ) (σ ∘ membersR) hw4 hz4
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry6 hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry6 hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry6 hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry6 hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry6 hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry6 hj))
    (of_eq (successor_rename _ _ σ) (carry5 hc)) hFresh
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ n) (carry4 hR))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ n) (carry4 hS))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ σ) (carry5 hName))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ i) (step2 hQdirect3)) hRdirect4
    hSelection4
    hExtra4 (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ n) (carry4 hq2))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ σ) (carry5 hr))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ τ) (carry6 hRaw))
    (of_eq (ForcingGuardOpening.result_rename true (ForcingExistGuardsCode.reverseOrder Reln)
      _ _ _ _ _ _ _ _ _ _ σ) (carry5 hOrder)) hLocal4 hPre4
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ σ) (carry5 hMQ))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ σ) (carry5 hMR)) pExtra4 pPre4
    (of_eq (implication_rename test _ _ _ _ _ σ) (carry5 pMQ))
    (of_eq (implication_rename test _ _ _ _ _ σ) (carry5 pMR))
    (of_eq (implication_rename test _ _ _ _ _ σ) (carry5 pRleQ)) (out.rename τ) ?_
  intro l5 Δ5 δ Refl Pre U0 P nextImages rows layout hZ6 finish er eq hRuntime hPre5 hOrderEq pGlobal
  let r1 := δ ∘ σ
  let r2 := δ ∘ τ
  have lift5 {F : Formula l} (p : Derives Δ F) : Derives Δ5 (F.rename r1) :=
    of_eq (SourceAlgebra.rename_comp F σ δ) (finish (carry5 p))
  have lift6 {F : Formula m} (p : Derives Γ F) : Derives Δ5 (F.rename r2) :=
    of_eq (SourceAlgebra.rename_comp F τ δ) (finish (carry6 p))
  let row : Fin 24 → Fin l5 := fun k => rows (k.castAdd 24)
  have hGlobal := Derives.conjL hRuntime
  have hRows := Derives.conjL (.conjL hGlobal)
  have hRow := Derives.conjL (.conjR hRows)
  have hLayout := Derives.conjR (.conjR (.conjR hGlobal))
  have hw5 := of_eq (omega_rename _ r1) (lift5 hw)
  have hz5 := of_eq (empty_rename _ r1) (lift5 hz)
  let freshRow : Fin 24 → Fin l5 := fun k => rows (k.addNat 24)
  have hFreshRow := Derives.conjL (.conjR (.conjR hRows))
  have hOrderProof := ForcingTransitiveGuardProof.at_background hZ6 test (r2 w) (r2 z) (δ Fresh)
    (r2 c) (Refl 1) (Pre 1) (ForcingMemberRows.backgroundFields freshRow) (ForcingMemberRows.leafFields freshRow)
    (ForcingMemberRows.nativeFields (U0 1) freshRow) (ForcingMemberRows.proofFields freshRow) (P 1)
    (ForcingMemberRows.tailFields freshRow) hw5 hz5 (.conjL (.conjL (.conjR hFreshRow)))
  have hTerm : Derives Δ5 (SyntaxTermSyntax.term (r2 w) (r2 z) (r1 Br) (P 0 1)) := by
    rw [er]
    exact of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r1) (lift5 hr)
  have hUpdate5 : Derives Δ5 (ForcingReflexiveImages.replacement (r2 w) (r2 f) (r2 z) (r1 Br)
      (δ (n (g (baseV 9)))) (r2 j) (P 0 1) (r1 Fr)) := by
    rw [er]
    exact of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ δ) (finish hRdirect4)
  have hParent := Derives.conjL hExist
  have hA := Derives.conjL (.conjR (.conjR (.conjL hParent)))
  have hCompiler := Derives.conjL (.conjR hExist)
  have hShell := Derives.conjL (.conjR (.conjR hExist))
  apply of_eq (SourceAlgebra.rename_comp out τ δ).symm
  refine ForcingDensityGuards.with_existential_at_reflexive hZ6 Reln Dom
    (r2 w) (r2 z) (r2 a) (r2 A) (r2 B) (r2 C) (r2 f) (r1 Br) (r2 j) (r1 Name) (r1 Fr)
    (δ (n (g (baseV 9)))) (r2 K) (r1 Extra) (r2 A1) (r2 A2) (r2 A3) (r2 c) (δ (n Rr))
    (Refl 0) (Pre 0) (r2 Child) (r2 N) (r1 (x 3)) (r1 Local) (r2 ∘ raw)
    (ForcingMemberRows.backgroundFields row) (ForcingMemberRows.leafFields row) layout
    (ForcingMemberRows.nativeFields (U0 0) row) (ForcingMemberRows.proofFields row) (P 0)
    (ForcingMemberRows.tailFields row) (ForcingMemberRows.prefixFields row) (r2 ∘ cv) (r2 ∘ sv)
    hw5 hz5 (of_eq (successor_rename _ _ r2) (lift6 hA)) hTerm
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r2) (lift6 hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r2) (lift6 hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r2) (lift6 hj))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ δ)
      (finish (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ n) (carry4 hS)))) hUpdate5
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r2) (lift6 hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r2) (lift6 hA2)) hRow hPre5
    (.conjL (.conjR (.conjR hGlobal))) hLayout
    (of_eq (ForcingExistCode.data_rename Reln Dom _ _ _ _ _ _ _ _ _ cv r2) (lift6 hCompiler))
    (of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ sv r2) (lift6 hShell))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r1) (lift5 hAtR))
    (of_eq (formulaCode_rename _ _ _ _ r1) (lift5 (.conjR hLocal))) pGlobal
    (of_eq (implication_rename test _ _ _ _ _ r1) (lift5 pAtR)) (out.rename r2) ?_
  intro l6 Δ6 η Pfx TailS hZ7 transport hPfx hTail hPrepared pTailS
  let sMap := η ∘ r2
  let fresh := η (δ Fresh)
  have lift7 {F : Formula m} (p : Derives Γ F) : Derives Δ6 (F.rename sMap) :=
    of_eq (SourceAlgebra.rename_comp F r2 η) (transport (lift6 p))
  have hFreshData := Derives.conjL (.conjR hGlobal)
  have hsCode := Derives.conjL (.conjR hFreshData)
  have hsTerm := Derives.conjL (.conjR (.conjR hFreshData))
  have hsScope := of_eq (successor_rename _ _ (η ∘ δ))
    (of_eq (SourceAlgebra.rename_comp _ δ η) (transport (finish hFresh)))
  apply of_eq (SourceAlgebra.rename_comp out r2 η).symm
  have hw7 := of_eq (omega_rename _ η) (transport hw5)
  have hz7 := of_eq (empty_rename _ η) (transport hz5)
  have hPfxType := Derives.conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ7
    (sMap w) Pfx (η (r1 Fr)) (sMap A) (sMap f) (sMap z) (η (r1 Br)) (sMap (sv 4)) TailS hw7 hTail))
  have hName7 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ (η ∘ r1))
    (of_eq (SourceAlgebra.rename_comp _ r1 η) (transport (lift5 hName)))
  have hzA := SyntaxIndexLiftOrder.zero_member hZ7 (sMap w) (sMap a) (sMap A) (sMap z)
    hw7 (.conjL hName7) (of_eq (successor_rename _ _ sMap) (lift7 hA)) hz7
  have hNext := Derives.conjL (.conjR (.conjR (.conjL hFreshData)))
  have hRShift := Derives.conjL (.conjR (.conjR (.conjR hFreshData)))
  refine ForcingWeakenedOverwrite.with_selected_existential_images hZ7
    (sMap w) (sMap z) (sMap a) (sMap A) (sMap f) (η (r1 Br)) fresh
    (η (δ (n Rr))) (η (δ (n (g (baseV 9))))) Pfx (η (r1 Name)) (η (r1 Fr)) (sMap j)
    (η (P 0 1)) (η (P 1 1)) (η (P 0 1)) (η (P 1 1)) (η ∘ nextImages)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ nextImages η) (transport hNext))
    hPfxType hName7 hz7 hzA (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ η) (transport hTerm)) hPfx
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ η) (transport hRShift))
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ η) (transport hRShift))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ η) (transport hUpdate5))
    (out.rename sMap) ?_
  intro l7 Δ7 toAligned aligned hZ8 align hAligned hSelectedR hRField
  let openMap := toAligned ∘ sMap
  have lift8 {F : Formula m} (p : Derives Γ F) : Derives Δ7 (F.rename openMap) :=
    of_eq (SourceAlgebra.rename_comp F sMap toAligned) (align (lift7 p))
  have hInnerShell := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ sv openMap) (lift8 hShell)
  have hBody := Derives.conjR (.conjR hInnerShell)
  apply of_eq (SourceAlgebra.rename_comp out sMap toAligned).symm
  refine ForcingDensityInstantiation.with_fresh_existential_body_at_images hZ8
    (openMap w) (openMap z) (openMap A) (openMap B) (openMap f) (toAligned (η (r1 Br))) (openMap c) (toAligned fresh) (toAligned (η (P 1 0)))
    (toAligned Pfx) (toAligned (η (r1 Fr))) (openMap (sv 4)) (openMap (sv 3)) (toAligned TailS) (openMap (cv 4)) (openMap (cv 5))
    (openMap (sv 1)) (openMap (sv 2)) aligned
    (of_eq (omega_rename _ toAligned) (align hw7)) (of_eq (empty_rename _ toAligned) (align hz7))
    (of_eq (successor_rename _ _ openMap) (lift8 hB))
    (of_eq (successor_rename _ _ (toAligned ∘ η ∘ r1))
      (of_eq (by simp only [SourceAlgebra.rename_comp]; rfl) (align (transport (lift5 hc)))))
    (of_eq (successor_rename _ _ toAligned) (align hsScope))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ (toAligned ∘ η))
      (of_eq (SourceAlgebra.rename_comp _ η toAligned) (align (transport hsCode))))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (toAligned ∘ η))
      (of_eq (SourceAlgebra.rename_comp _ η toAligned) (align (transport hsTerm))))
    (.conjL (.conjL (.conjR (.conjR hBody)))) (.conjL (.conjL (.conjR hBody))) (.conjL (.conjL hBody))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ toAligned) (align hTail)) hAligned (out.rename openMap) ?_
  intro l8 Δ8 ν secondOpen secondFields hZ9 last hSecondOpen hSecondFields
  let secondImages := ν ∘ aligned
  let secondLift := ν ∘ toAligned
  let secondMap := secondLift ∘ η
  let ρ := secondMap ∘ r2
  let ε := secondMap ∘ r1
  have carrySecond {F : Formula l6} (p : Derives Δ6 F) : Derives Δ8 (F.rename secondLift) :=
    of_eq (SourceAlgebra.rename_comp F toAligned ν) (last (align p))
  have carryRuntime {F : Formula l5} (p : Derives Δ5 F) : Derives Δ8 (F.rename secondMap) :=
    of_eq (SourceAlgebra.rename_comp F η secondLift) (carrySecond (transport p))
  have lift9 {F : Formula m} (p : Derives Γ F) : Derives Δ8 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r2 secondMap) (carryRuntime (lift6 p))
  have open1 {F : Formula l} (p : Derives Δ F) : Derives Δ8 (F.rename ε) :=
    of_eq (SourceAlgebra.rename_comp F r1 secondMap) (carryRuntime (lift5 p))
  have hOpen8 := of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _
    v u ε) (open1 hOpen)
  have er8 : (secondMap ∘ P 0) 1 = ε r := congrArg secondMap er
  rw [← er8] at hOpen8
  have hQPrefix9 := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ε) (open1 hQPrefix)
  have eq9 : (secondMap ∘ P 0) 2 = ε q := congrArg secondMap eq
  rw [← eq9] at hQPrefix9
  have hRuntime9 := of_eq (ForcingRawModalBody.globalModalInput_rename test Reln (r2 w) (r2 z) (r2 a) (r2 f) (r2 j)
    (r1 Br) (δ Fresh) (δ (n Rr)) (δ (n (g (baseV 9)))) (r1 Name) (δ (i (y 0))) (r1 Fr)
    (r2 A1) (r2 A2) (r2 A3) (r2 K) (r1 Extra) (r2 ∘ raw) nextImages (fun _ => r2 c) Refl Pre U0 P rows layout secondMap)
    (carryRuntime hRuntime)
  have hSelected9 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ν) (last hSelectedR)
  have hRField9 := of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ ν) (last hRField)
  have hNext9 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ nextImages secondMap) (carryRuntime hNext)
  have hLists := SyntaxMixedImageCodePairs.term_lists (ρ w) (secondMap (nextImages 6)) (secondMap (nextImages 7))
    (ρ z) (ρ f) (ρ z) (secondMap (δ Fresh)) (secondMap (nextImages 8)) (secondMap (nextImages 9))
    (.conjR (.conjR (.conjR (.conjR hNext9))))
  have hRows9 := Derives.conjL (.conjL (.conjL hRuntime9))
  have hGuards := second_witness_guards hZ9 Reln Dom 0 rfl (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ C) (ρ f) (ρ j)
    (ρ Child) (ρ N) (ε Br) (ρ c) (secondMap (δ Fresh)) (secondLift Pfx) (ε Fr) (secondLift TailS)
    (ρ A1) (ρ A2) (ρ A3) (ρ K) (secondMap (nextImages 8)) (secondMap (nextImages 9))
    (secondMap (Refl 1)) (secondMap (Pre 1)) (secondMap (U0 1)) (secondMap (P 1 1)) (ρ ∘ raw) (secondMap ∘ P 1)
    (secondMap ∘ freshRow) (ρ ∘ cv) (ρ ∘ sv) secondImages secondOpen secondFields
    (open1 (.conjL hName)) (of_eq (successor_rename _ _ ρ) (lift9 hA))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift9 hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift9 hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift9 hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift9 hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift9 hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift9 hj))
    (.conjL hLists) (.conjR hLists) (.conjL (.conjR (.conjR hRows9))) hSelected9 hRField9
    (of_eq (ForcingExistCode.data_rename Reln Dom _ _ _ _ _ _ _ _ _ cv ρ) (lift9 hCompiler))
    hSecondOpen hSecondFields
  let openedRow := secondMap ∘ freshRow
  let fresh := secondMap (δ Fresh)
  let H5 := ForcingMemberRows.leafFields openedRow 5
  let localProofsFormula := secondWitnessProofs (ρ w) (ρ z) (ε Br) fresh (ε Local)
    (secondOpen 8) (secondFields 1) (secondFields 3) H5
  have hOrder9 : Derives Δ8 (implication test (ρ w) (ρ z) fresh
      (ForcingMemberRows.backgroundFields openedRow 0) H5) :=
    of_eq (by simp only [implication_rename]; rfl) (carryRuntime (.conjR hOrderProof))
  have pGlobal9 := of_eq (implication_rename test _ _ _ _ _ secondMap) (carryRuntime pGlobal)
  have hLocal9 := of_eq (formulaCode_rename _ _ _ _ ε) (open1 (.conjR hLocal))
  have hSecondBody := Derives.conjL (.conjR (.conjR (.conjR (.conjR
    (.conjR (.conjR (.conjR (.conjR hSecondOpen))))))))
  have hSecondOuter := Derives.conjL hSecondFields
  have hSecondInner := Derives.conjR hSecondFields
  have queryType (X Y : Fin l8) (h : Derives Δ8 (substituted (ρ w) (secondOpen 7)
      (secondImages 9) (ρ B) (ρ f) (ρ z) fresh X Y)) : Derives Δ8 (formulaCode (ρ w) Y (ρ z) fresh) :=
    SyntaxMixedFormulaJudgment.target_type (ρ w) (secondOpen 7) (secondImages 9) (ρ B) (ρ f) (ρ z) fresh X Y h
  have hProofs : Derives Δ8 localProofsFormula := by
    refine with_second_witness_transitivity hZ9 Reln (ρ w) (ρ z) (ρ A1) (ρ A2) (ρ A3) (ρ f) (ε Br) fresh
      (secondMap (δ (n Rr))) (secondMap (δ (n (g (baseV 9))))) (ρ K) (ε Extra) (ε Local)
      (secondOpen 8) (secondFields 1) (secondFields 0) (secondFields 2) (secondFields 3)
      (ρ ∘ raw) (secondMap ∘ nextImages) (fun _ => ρ c) (secondMap ∘ Refl) (secondMap ∘ Pre) (secondMap ∘ U0)
      (fun t => secondMap ∘ P t) (secondMap ∘ rows) (secondMap ∘ layout) (.conjL hRuntime9)
      hLocal9 (queryType (ρ (sv 3)) (secondOpen 8) hSecondBody)
      (queryType (ρ (cv 4)) (secondFields 1) (.conjL (.conjR hSecondOuter)))
      (queryType (ρ (sv 2)) (secondFields 0) (.conjR (.conjR hSecondOuter)))
      (queryType (ρ (cv 5)) (secondFields 2) (.conjL (.conjR hSecondInner)))
      (queryType (ρ (sv 1)) (secondFields 3) (.conjR (.conjR hSecondInner)))
      (.conjL hSecondOuter) (.conjL hSecondInner) hGuards hOrder9 pGlobal9 localProofsFormula ?_
    intro l9 Δ9 r Weak LocalS hZ10 move hWeak hLocalS pMember pName pTrans
    apply of_eq (secondWitnessProofs_rename _ _ _ _ _ _ _ _ _ r).symm
    apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two Weak LocalS)
    exact of_eq (by simp only [secondWitnessData_rename, assign_old, assign_slot]; rfl)
      (.conjI hWeak (.conjI hLocalS (.conjI pMember (.conjI pName pTrans))))
  have hQTail9 := of_eq (ForcingDensityInstantiation.weakenedTailResult_rename _ _ _ _ _ _ _ _ _ _ ε) (open1 hQTail)
  have hQTerm9 : Derives Δ8 (SyntaxTermSyntax.term (ρ w) (ρ z) (ε Br) ((secondMap ∘ P 0) 2)) := by
    rw [eq9]
    exact of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ε) (open1 hq)
  have hQShift := Derives.conjL (.conjR (.conjR (.conjR (.conjR hFreshData))))
  have hSelected9Q := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ (secondMap ∘ δ))
    (of_eq (SourceAlgebra.rename_comp _ δ secondMap) (carryRuntime (finish hSelection4)))
  have hSelectedTerm9 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (secondMap ∘ δ))
    (of_eq (SourceAlgebra.rename_comp _ δ secondMap) (carryRuntime (finish hSelectionTerm4)))
  have hShell9 := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ sv ρ) (lift9 hShell)
  have hBody9 := Derives.conjR (.conjR hShell9)
  have hTargetQ := open_target_existential hZ9 (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ j) (ρ d) (ε Br)
    fresh (ρ c) (secondMap (δ (n Rr))) (secondMap (δ (n (g (baseV 9)))))
    (ε (v 8)) (ε Name) (ε (v 9)) (ρ (outputs 3)) (ρ (sv 4)) (ρ (sv 3)) (ρ (cv 4)) (ρ (cv 5))
    (ρ (sv 1)) (ρ (sv 2)) (secondMap (δ (n (g sel)))) (secondMap (P 0 2)) (secondMap (P 1 2))
    (secondMap (P 1 0)) (ForcingMemberRows.leafFields openedRow 0) H5 (secondFields 3)
    (secondMap ∘ nextImages) hNext9 hQTail9
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ε) (open1 hName)) hQPrefix9
    hSelected9Q hSelectedTerm9 hQTerm9
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ secondMap) (carryRuntime hQShift))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ secondMap) (carryRuntime hsCode))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ secondMap) (carryRuntime hsTerm))
    (of_eq (empty_rename _ secondMap) (carryRuntime hz5))
    (of_eq (successor_rename _ _ ρ) (lift9 hA)) (of_eq (successor_rename _ _ ρ) (lift9 hB))
    (of_eq (successor_rename _ _ ε) (open1 hc))
    (.conjL (.conjL (.conjR (.conjR hBody9)))) (.conjL (.conjL (.conjR hBody9))) (.conjL (.conjL hBody9)) (by
      intro lQ ΔQ qmap data hZQ qmove hData
      let e := qmap ∘ ρ
      let eRow := qmap ∘ secondMap
      let qv : Fin 10 → Fin lQ := fun i => data ((i.castAdd 13).natAdd 2)
      let qo : Fin 9 → Fin lQ := fun i => data (((i.castAdd 4).natAdd 10).natAdd 2)
      let qf : Fin 4 → Fin lQ := fun i => data (((i.natAdd 9).natAdd 10).natAdd 2)
      have liftQ {F : Formula m} (p : Derives Γ F) : Derives ΔQ (F.rename e) :=
        of_eq (SourceAlgebra.rename_comp F ρ qmap) (qmove (lift9 p))
      have hRowQ := of_eq (ForcingMemberRows.rowData_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _
        (ρ ∘ raw) (secondMap ∘ P 1) openedRow qmap)
        (qmove (.conjL (.conjR (.conjR hRows9))))
      have hGuardsQ := second_witness_guards hZQ Reln Dom 2 rfl (e w) (e z) (e a) (e A) (e B) (e C) (e f) (e j)
        (e Child) (e N) (qmap (ε Br)) (e c) (qmap fresh) (qmap (ε (v 8))) (qmap (ε (v 9))) (data 0)
        (e A1) (e A2) (e A3) (e K) (eRow (nextImages 8)) (eRow (nextImages 9))
        (eRow (Refl 1)) (eRow (Pre 1)) (eRow (U0 1)) (data 1) (e ∘ raw) (eRow ∘ P 1)
        (qmap ∘ openedRow) (e ∘ cv) (e ∘ sv) qv qo qf (qmove (open1 (.conjL hName)))
        (of_eq (successor_rename _ _ e) (liftQ hA))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (liftQ hA1))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (liftQ hA2))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (liftQ hA3))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (liftQ hf))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (liftQ hK))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (liftQ hj))
        (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ qmap) (qmove (.conjL hLists)))
        (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ qmap) (qmove (.conjR hLists)))
        hRowQ (.conjL (.conjR (.conjR hData))) (.conjL (.conjR (.conjR (.conjR hData))))
        (of_eq (ForcingExistCode.data_rename Reln Dom _ _ _ _ _ _ _ _ _ cv e) (liftQ hCompiler))
        (.conjL (.conjR (.conjR (.conjR (.conjR hData))))) (.conjR (.conjR (.conjR (.conjR (.conjR hData)))))
      refine .conjI (.conjL hGuardsQ) (.conjI (.conjR hGuardsQ) ?_)
      let base := secondMap (δ (n (g (baseV 9))))
      let sourcePrefix := secondLift Pfx
      let sourceTail := secondLift TailS
      let sourceBound := ε Fr
      let targetPrefix := ε (v 8)
      let targetBound := ε (v 9)
      let br := ε Br
      let rr := secondMap (P 0 1)
      let qq := secondMap (P 0 2)
      let selected := secondMap (δ (n (g sel)))
      let codes := ForcingExistTailOpening.shellCodes (e (cv 4)) (e (cv 5)) (e (cv 6)) (e (cv 7)) (e ∘ sv)
      have hwQ : Derives ΔQ (omega (e w)) :=
        of_eq (omega_rename _ qmap) (qmove (.conjL (.conjL hSecondOpen)))
      have hzQ : Derives ΔQ (empty (e z)) :=
        of_eq (empty_rename _ qmap) (qmove (.conjL (.conjR (.conjL hSecondOpen))))
      have hShellQ := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ sv e) (liftQ hShell)
      have hTargetOld := ForcingExistTailOpening.prepare_shell hZQ (e w) (e a) (e A) (e B) (e C) (e f)
        (e (cv 2)) (e (cv 3)) (e (cv 4)) (e (cv 5)) (e (cv 6)) (e (cv 7)) (e N)
        (qmap targetPrefix) (qmap targetBound) (e z) (qmap br) (data 0) (qmap base) (e j) (qmap selected)
        (e ∘ sv) hwQ hzQ (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ qmap) (qmove hSelected9Q))
        hShellQ (.conjL (.conjR hData))
      have hSourceOld := of_eq (ForcingExistTailOpening.scopeResult_rename _ _ _ _ _ _ _ _ _ _ _
        (ForcingExistTailOpening.shellCodes (sMap (cv 4)) (sMap (cv 5)) (sMap (cv 6)) (sMap (cv 7)) (sMap ∘ sv))
        (qmap ∘ secondLift))
        (of_eq (SourceAlgebra.rename_comp _ secondLift qmap) (qmove (carrySecond hPrepared)))
      let outQ := Formula.equal (qmap (secondFields 3)) (qf 3)
      refine eliminate_objects hZQ 16 (fun α a =>
        ForcingExistTailOpening.scopeData (α (e w)) (α (qmap sourcePrefix)) (α (qmap sourceBound))
          (α (e A)) (α (e f)) (α (e z)) (α (qmap br)) (α (qmap sourceTail)) (α (qmap base))
          (α (e j)) (α (qmap rr)) (α ∘ codes) a) hSourceOld outQ ?_
      intro lR ΔR α ar hZR pushR hSource
      have hTargetR := of_eq (ForcingExistTailOpening.scopeResult_rename _ _ _ _ _ _ _ _ _ _ _ codes α) (pushR hTargetOld)
      refine eliminate_objects hZR 16 (fun β b =>
        ForcingExistTailOpening.scopeData (β (α (e w))) (β (α (qmap targetPrefix))) (β (α (qmap targetBound)))
          (β (α (e A))) (β (α (e f))) (β (α (e z))) (β (α (qmap br))) (β (α (data 0))) (β (α (qmap base)))
          (β (α (e j))) (β (α (qmap selected))) (β ∘ α ∘ codes) b) hTargetR (outQ.rename α) ?_
      intro lB ΔB β bt hZB pushB hTarget
      let moveB := β ∘ α
      let g := moveB ∘ e
      let up := moveB ∘ qmap
      have carry {F : Formula lQ} (hp : Derives ΔQ F) : Derives ΔB (F.rename moveB) :=
        of_eq (SourceAlgebra.rename_comp F α β) (pushB (pushR hp))
      have main {F : Formula m} (hp : Derives Γ F) : Derives ΔB (F.rename g) :=
        of_eq (SourceAlgebra.rename_comp F e moveB) (carry (liftQ hp))
      have fromSecond {F : Formula l8} (hp : Derives Δ8 F) : Derives ΔB (F.rename up) :=
        of_eq (SourceAlgebra.rename_comp F qmap moveB) (carry (qmove hp))
      have hwB := of_eq (omega_rename _ moveB) (carry hwQ)
      have hzB := of_eq (empty_rename _ moveB) (carry hzQ)
      have hComp := of_eq (ForcingExistCode.data_rename Reln Dom _ _ _ _ _ _ _ _ _ cv g) (main hCompiler)
      have hHead := Derives.conjL hComp
      have eZero := OmegaUniversal.empty_unique (g (cv 0)) (g z) (ZFContext.arithmetic hZB).base.extensionality (.conjL hHead) hzB
      have hX := SyntaxVariableImagePoint.code_subst_index true (g w) (g (cv 0)) (g (cv 1)) (g z) eZero (.conjL (.conjR hHead))
      have hRight := Derives.conjR (.conjR (.conjR (.conjR (.conjR hComp))))
      have hChild := Derives.conjL (.conjR hRight)
      have hChildSource := existential_child_source hZB (g w) (g a) (g A) (g B) (g C) (g f) (g j)
        (g Child) (g (cv 7)) hwB hChild
      have hSourceB := of_eq (ForcingExistTailOpening.scopeData_rename _ _ _ _ _ _ _ _ _ _ _ (α ∘ codes) ar β) (pushB hSource)
      have hRterm := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (up ∘ secondMap))
        (of_eq (SourceAlgebra.rename_comp _ secondMap up) (fromSecond (carryRuntime hTerm)))
      have hQterm := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ up) (fromSecond hQTerm9)
      have hRp := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ (up ∘ secondLift))
        (of_eq (SourceAlgebra.rename_comp _ secondLift up) (fromSecond (carrySecond hPfx)))
      have hQp := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ up) (fromSecond hQPrefix9)
      have hNameB := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ (up ∘ ε))
        (of_eq (SourceAlgebra.rename_comp _ ε up) (fromSecond (open1 hName)))
      have hOldEq := ForcingExistTailComparison.name_from_opened_tails hZB Dom (g w) (g z) (g a) (g A) (g B) (g C)
        (g f) (up br) (up (ε Name)) (up sourcePrefix) (up rr) (up targetPrefix) (up qq) (up base)
        (g K) (g j) (up rr) (up selected) (g (cv 1)) (g Child)
        (up sourceBound) (up sourceTail) (up targetBound) (moveB (data 0))
        (moveB ∘ codes) (β ∘ ar) bt hwB hzB
        (of_eq (successor_rename _ _ g) (main hA)) (of_eq (successor_rename _ _ g) (main hB))
        (.conjL hChildSource) hNameB hRterm hQterm hRp hQp (.conjR hChildSource) hSourceB hTarget
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (main hK))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (main hj))
        (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (main hf))
        hX (.conjL hRight) hChild
      have hShellB := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ sv g) (main hShell)
      have hBodyB := Derives.conjR (.conjR hShellB)
      have outer := Derives.conjL (.conjL (.conjR hBodyB))
      have inner := Derives.conjL (.conjL hBodyB)
      have hSourceExec := name_through_fresh_opening hZB (g w) (g z) (g A) (g B) (g f) (up br) (g c) (up fresh)
        (up (secondMap (P 1 0))) (up sourcePrefix) (up sourceBound) (g (sv 4)) (g (sv 3)) (up sourceTail)
        (g (cv 4)) (g (cv 5)) (g (sv 1)) (g (sv 2)) (up base) (g j) (up rr)
        (moveB ∘ codes) (β ∘ ar) (up ∘ secondImages) (up ∘ secondOpen) (up ∘ secondFields) hSourceB
        (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ secondImages secondOpen up)
          (fromSecond hSecondOpen))
        (of_eq (ForcingRawModalBody.nestedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ secondFields up) (fromSecond hSecondFields))
        outer inner
      have hTargetData := Derives.conjR (.conjR (.conjR (.conjR hData)))
      have hTargetExec := name_through_fresh_opening hZB (g w) (g z) (g A) (g B) (g f) (up br) (g c) (up fresh)
        (up (secondMap (P 1 0))) (up targetPrefix) (up targetBound) (g (sv 4)) (g (sv 3)) (moveB (data 0))
        (g (cv 4)) (g (cv 5)) (g (sv 1)) (g (sv 2)) (up base) (g j) (up selected)
        (moveB ∘ codes) bt (moveB ∘ qv) (moveB ∘ qo) (moveB ∘ qf) hTarget
        (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ qv qo moveB)
          (carry (.conjL hTargetData)))
        (of_eq (ForcingRawModalBody.nestedData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ qf moveB) (carry (.conjR hTargetData)))
        outer inner
      exact equal_fresh_name_codes hZB (g w) (g z) (up br) (g c) (up fresh) (up (secondMap (P 1 0)))
        (β (ar 8)) (bt 8) (up (secondFields 3)) (moveB (qf 3)) hwB hOldEq hSourceExec hTargetExec)
  apply of_eq (SourceAlgebra.rename_comp out openMap ν).symm
  exact use ρ (ε Br) (secondMap (δ Fresh)) (secondMap (δ (n Rr))) (secondMap (δ (n (g (baseV 9))))) (ε Fr) (secondMap (δ (i (y 0))))
    (ε Name) (ε Extra) (ε Local) (ε (x 2)) (ε TailR) (ε Bound) (secondLift Pfx) (secondLift TailS)
    (ε ∘ ds) (ε ∘ v) (ε ∘ u) (secondMap ∘ Refl) (secondMap ∘ Pre) (secondMap ∘ U0) (fun t => secondMap ∘ P t)
    (secondMap ∘ nextImages) (secondMap ∘ rows) (secondMap ∘ layout) secondImages secondOpen secondFields hZ9 lift9 hOpen8
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ε) (open1 hWeakExtra))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]; rfl)
      (open1 hLocal))
    (of_eq (implication_rename test _ _ _ _ _ ε) (open1 pTailR))
    hRuntime9
    (of_eq (by rfl) (carryRuntime hOrderEq))
    pGlobal9
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ secondLift) (carrySecond hPfx))
    hQPrefix9 hQTail9
    (of_eq (ForcingExistTailOpening.scopeResult_rename _ _ _ _ _ _ _ _ _ _ _
      (ForcingExistTailOpening.shellCodes (sMap (cv 4)) (sMap (cv 5)) (sMap (cv 6)) (sMap (cv 7)) (sMap ∘ sv)) secondLift)
      (carrySecond hPrepared))
    hSelected9 hRField9 hSecondOpen hSecondFields hGuards
    (of_eq (by simp only [Formula.rename, implication_rename]; rfl) (carryRuntime hOrderProof))
    (of_eq (implication_rename test _ _ _ _ _ secondLift) (carrySecond pTailS)) hProofs hTargetQ


-- Eliminate the actual old existential once its opened body proves the
-- actual weakening of the result.
private theorem discharge_opened_witness {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f alpha b A B t R S n x Parent G Extra Local Result Raised : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (h : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f alpha b A B t R S n x Parent v u))
    (hG : Derives Γ (formulaCode w G z b))
    (hExtra : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B G Extra))
    (hLocal : Derives Γ (binaryCode 0 w Extra (u 8) Local))
    (hRaised : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b B Result Raised))
    (pParent : Derives Γ (implication test w z b G Parent))
    (pResult : Derives Γ (implication test w z B Local Raised)) :
    Derives Γ (implication test w z b G Result) := by
  have hi := Derives.conjL h
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have hA := Derives.conjL (.conjR (.conjR (.conjR hi)))
  have hQ := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h))))))))
  have ha := Derives.conjR (.conjR hQ)
  have habs := ForcingFreshBackground.derive hZ w z b A B Result Raised
    (.conjI hw (.conjI hz (.conjI hA hRaised)))
  exact ForcingDensityGuards.witness_discharge hZ w z b A B G Extra (u 8) (u 4) Parent Local Result Raised hw hz hG
    hExtra ha (.conjL hQ) hLocal (SyntaxWeakenFreeOutput.source_type hZ w z b B Result Raised hw hRaised)
    (SyntaxTopFormulaTyping.abstract_target_type w z b A B Raised Result habs)
    (SyntaxWeakenFreeOutput.target_type w z b B Result Raised hRaised) habs pParent pResult

-- Rebuild the literal pair of target conjunctions and introduce the
-- existential with the same condition as the actual source witness.
private theorem introduce_target_witness {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z A B f br c Fresh s Prefix Selected Tail Body Parent M O Name Inner LocalS : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (fields : Fin 4 → Fin m)
    (hOpen : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z A f B br c Fresh s Prefix Selected Tail Body Parent v u))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (u 7) (v 9) B f z Fresh M O Name Inner (u 8) fields))
    (hExists : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w (u 5) (u 6)))
    (hLocalS : Derives Γ (formulaCode w LocalS z Fresh))
    (pMember : Derives Γ (implication test w z Fresh LocalS (fields 1)))
    (pOrder : Derives Γ (implication test w z Fresh LocalS (fields 2)))
    (pName : Derives Γ (implication test w z Fresh LocalS (fields 3))) :
    Derives Γ (implication test w z Fresh LocalS (u 6)) := by
  have hi := Derives.conjL hOpen
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have outer := Derives.conjL hFields
  have inner := Derives.conjR hFields
  have typed (Raw Output : Fin m) (p : Derives Γ (substituted w (u 7) (v 9) B f z Fresh Raw Output)) :
      Derives Γ (formulaCode w Output z Fresh) :=
    SyntaxMixedFormulaJudgment.target_type w (u 7) (v 9) B f z Fresh Raw Output p
  have pRest := ForcingProofContext.join hZ test w z Fresh LocalS (fields 2) (fields 3) (fields 0) hw hz hLocalS
    (typed O (fields 2) (.conjL (.conjR inner))) (typed Name (fields 3) (.conjR (.conjR inner))) (.conjL inner) pOrder pName
  have pBody := ForcingProofContext.join hZ test w z Fresh LocalS (fields 1) (fields 0) (u 8) hw hz hLocalS
    (typed M (fields 1) (.conjL (.conjR outer))) (typed Inner (fields 0) (.conjR (.conjR outer))) (.conjL outer) pMember pRest
  have hQ := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen))))))))
  have hInverse := Derives.conjL (.conjR hQ)
  have hInstance := Derives.conjR (.conjR (.conjR (.conjR (.conjR hInverse))))
  exact ForcingDensityGuards.introduce_from_instance hZ w z Fresh c s LocalS (u 8) (u 5) (u 6)
    hw hz hLocalS hInstance hExists pBody


/-- At the actual outer condition, derive the original target existential
by reusing the second source witness and eliminating both source existentials. -/
theorem existential_at_condition {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j N Child b c d t L S D E G W H body Parent A1 A2 A3 K R Base Sel OldPre : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 8 → Fin m)
    (sv : Fin 7 → Fin m) (outputs : Fin 4 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hExist : Derives Γ (ForcingRawModalBody.existentialRecord Reln Dom w z a f A B C b c d t L S
      j Child N body Parent images opened cv sv))
    (hQueries : Derives Γ (ForcingRawModalBody.data w (opened 7) (images 9) A f z d
      (cv 2) (cv 3) (sv 4) (sv 5) (opened 8) outputs))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hWeakG : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hProof : Derives Γ (implication test w z b G E))
    (hH : Derives Γ (formulaCode w H z d)) (hW : Derives Γ (formulaCode w W z d))
    (hToW : Derives Γ (implication test w z d H W))
    (pQ : Derives Γ (implication test w z d H (outputs 1)))
    (pOrder : Derives Γ (implication test w z d H (outputs 2)))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hOldPre : Derives Γ (substituted w R Base z f z d (raw 0) OldPre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z d Sel))
    (hBaseUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Sel (images 9)))
    (pOldPre : Derives Γ (implication test w z d H OldPre)) :
    Derives Γ (implication test w z d H (outputs 3)) := by
  let out := implication test w z d H (outputs 3)
  refine with_existential_witnesses hZ Reln Dom w z a A B C f j N Child b c d t L S D E G W H body Parent
    A1 A2 A3 K R Base Sel OldPre images opened cv sv outputs raw hB hExist hQueries hCompiled hQuery
    hWeakG hProof hH hW hToW pQ pOrder hA1 hA2 hA3 hf hK hj hRaw hOldPre hSel hBaseUpdate pOldPre out ?_
  intro l Δ ρ Br Fresh Rr Sr Nr Sq Name Extra Local OrderR TailR Bound Pfx TailS ds v u Refl Pre U0 P
    nextImages rows layout secondImages secondOpen secondFields hZ1 lift hFirst hExtra hLocal pTailR
    _ _ _ _ _ _ _ _ _ hSecond _ hSourceGuard _ pTailS hProofs hTarget
  let row : Fin 24 → Fin l := fun i => rows (i.addNat 24)
  let member := ForcingMemberRows.leafFields row 0
  let order := ForcingMemberRows.leafFields row 5
  let goal := implication test (ρ w) (ρ z) (ρ d) (ρ H) (ρ (outputs 3))
  apply of_eq (implication_rename _ _ _ _ _ _ ρ).symm
  refine eliminate_objects hZ1 2 (fun r x => secondWitnessData (r (ρ w)) (r (ρ z)) (r Br) (r Fresh)
    (r Local) (r (secondOpen 8)) (r (secondFields 1)) (r (secondFields 3)) (r order) (x 0) (x 1))
    hProofs goal ?_
  intro l1 Ξ r x hZ2 move hSecondProofs
  have hTarget1 := of_eq (targetWitnessResult_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (move hTarget)
  refine eliminate_objects hZ2 25 (fun e y =>
    (targetWitnessData (e (r (ρ w))) (e (r (ρ z))) (e (r (ρ A))) (e (r (ρ B))) (e (r (ρ f))) (e (r (ρ j)))
      (e (r (ρ d))) (e (r Br)) (e (r Fresh)) (e (r (ρ c))) (e (r (v 8))) (e (r (v 9)))
      (e (r (ρ (sv 4)))) (e (r (ρ (sv 3)))) (e (r (ρ (outputs 3)))) (e (r (ρ (cv 4)))) (e (r (ρ (cv 5))))
      (e (r (ρ (sv 1)))) (e (r (ρ (sv 2)))) (e (r (nextImages 9))) (e (r (P 1 2))) (e (r (P 1 0))) y).conj
      ((Formula.equal (e (r member)) (y 22)).conj
        ((Formula.equal (e (r order)) (y 23)).conj (.equal (e (r (secondFields 3))) (y 24)))))
    hTarget1 (goal.rename r) ?_
  intro l2 Θ e y hZ3 extend hTarget2
  let k := e ∘ r
  let g := k ∘ ρ
  have carry {F : Formula l} (p : Derives Δ F) : Derives Θ (F.rename k) :=
    of_eq (SourceAlgebra.rename_comp F r e) (extend (move p))
  have original {F : Formula m} (p : Derives Γ F) : Derives Θ (F.rename g) :=
    of_eq (SourceAlgebra.rename_comp F ρ k) (carry (lift p))
  let qv : Fin 10 → Fin l2 := fun i => y ((i.castAdd 13).natAdd 2)
  let qo : Fin 9 → Fin l2 := fun i => y (((i.castAdd 4).natAdd 10).natAdd 2)
  let qf : Fin 4 → Fin l2 := fun i => y (((i.natAdd 9).natAdd 10).natAdd 2)
  let localS := e (x 1)
  have hQData := Derives.conjL hTarget2
  have hQWeak := Derives.conjL hQData
  have hQ := Derives.conjR (.conjR (.conjR (.conjR hQData)))
  have hQOpen := Derives.conjL hQ
  have hQFields := Derives.conjR hQ
  have eqs := Derives.conjR hTarget2
  have hProof := of_eq (secondWitnessData_rename _ _ _ _ _ _ _ _ _ _ _ e) (extend hSecondProofs)
  have localST := Derives.conjR (.conjL (.conjR hProof))
  have sourceMemberEq : Derives Θ (.equal (k member) (k (secondFields 1))) := carry (.conjL hSourceGuard)
  have eMember := eq_trans (eq_symm sourceMemberEq) (.conjL eqs)
  have pM := witness_proof_output (g w) (g z) (k Fresh) localS (k (secondFields 1)) (qf 1)
    eMember (.conjL (.conjR (.conjR hProof)))
  have pO := witness_proof_output (g w) (g z) (k Fresh) localS (k order) (qf 2)
    (.conjL (.conjR eqs)) (.conjR (.conjR (.conjR (.conjR hProof))))
  have pN := witness_proof_output (g w) (g z) (k Fresh) localS (k (secondFields 3)) (qf 3)
    (.conjR (.conjR eqs)) (.conjL (.conjR (.conjR (.conjR hProof))))
  have raisedQ := ForcingFreshParentOpening.weakened_quantified hZ3 false (g w) (g z) (g A) (g f) (g B)
    (k Br) (g c) (k Fresh) (k (P 1 0)) (k (v 8)) (k (v 9)) (g (sv 4)) (g (sv 3)) (y 0) qv qo hQOpen
  have pQFresh := introduce_target_witness hZ3 (g w) (g z) (g A) (g B) (g f)
    (k Br) (g c) (k Fresh) (k (P 1 0)) (k (v 8)) (k (v 9)) (g (sv 4)) (g (sv 3)) (y 0)
    (g (cv 4)) (g (cv 5)) (g (sv 1)) (g (sv 2)) localS qv qo qf
    hQOpen hQFields (.conjR raisedQ) localST pM pO pN
  have hLocal1 := of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]; rfl)
    (carry hLocal)
  have pQBr := discharge_opened_witness hZ3 (g w) (g z) (g A) (g f) (g B)
    (k Br) (g c) (k Fresh) (k (P 1 0)) (k Pfx) (k Nr) (g (sv 4)) (g (sv 3)) (k TailS)
    (k Local) (e (x 0)) localS (y 0) (qo 6) (k ∘ secondImages) (k ∘ secondOpen)
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _
      secondImages secondOpen k) (carry hSecond))
    (.conjR hLocal1) (.conjL hProof) (.conjL (.conjL (.conjR hProof))) (.conjL raisedQ)
    (of_eq (implication_rename _ _ _ _ _ _ k) (carry pTailS)) pQFresh
  have pQOuter := discharge_opened_witness hZ3 (g w) (g z) (g A) (g f) (g B)
    (g d) (g c) (k Br) (k (P 0 1)) (k Bound) (g (images 9)) (k (ds 2)) (k (ds 1)) (k TailR)
    (g H) (k Extra) (k Local) (g (outputs 3)) (y 0) (k ∘ v) (k ∘ u)
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ v u k) (carry hFirst))
    (of_eq (formulaCode_rename _ _ _ _ g) (original hH))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ k) (carry hExtra)) (.conjL hLocal1) hQWeak
    (of_eq (implication_rename _ _ _ _ _ _ k) (carry pTailR)) pQBr
  exact of_eq (by simp only [goal, implication_rename]; rfl) pQOuter


private theorem curry_into {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A C D Y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hD : Derives Γ (formulaCode w D z b))
    (hC : Derives Γ (binaryCode 0 w G A C)) (hY : Derives Γ (binaryCode 2 w A D Y))
    (hp : Derives Γ (implication test w z b C D)) : Derives Γ (implication test w z b G Y) := by
  have hResult := InternalProofCurry.from_implication hZ test w z b G A C D hw hz hG hA hD hC hp
  refine eliminate_objects hZ 1 (fun r x =>
    (binaryCode 2 (r w) (r A) (r D) (x 0)).conj (implication test (r w) (r z) (r b) (r G) (x 0)))
    hResult (implication test w z b G Y) ?_
  intro l Δ r x hZ1 lift h
  have he := SyntaxConstructors.unique hZ1 2 7 (r w) (SyntaxAtomSyntax.two (r A) (r D)) (x 0) (r Y)
    (of_eq (omega_rename _ _) (lift hw)) (.conjL h)
    (of_eq (binaryCode_rename _ _ _ _ _ _) (lift hY))
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (witness_proof_output (r w) (r z) (r b) (r G) (x 0) (r Y) he (.conjR h))

private theorem with_outer_guard_context {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z d W M O : Fin m) (hw : Derives Γ (omega w))
    (hW : Derives Γ (formulaCode w W z d)) (hM : Derives Γ (formulaCode w M z d))
    (hO : Derives Γ (formulaCode w O z d)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H0 H1 : Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (r W) (r M)) H0 (r z) (r d)) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two H0 (r O)) H1 (r z) (r d)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r x => (Formula.mem (x 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (r W) (r M)) (x 0) (r z) (r d)))
    (ForcingProofContext.and_exists hZ w z d W M hw hW hM) out ?_
  intro l Δ r x hZ1 lift hx
  have hw1 := of_eq (omega_rename _ _) (lift hw)
  have hO1 := of_eq (formulaCode_rename _ _ _ _ _) (lift hO)
  refine eliminate_objects hZ1 1 (fun s y => (Formula.mem (y 0) (s (r w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (s (r w)) (SyntaxAtomSyntax.two (s (x 0)) (s (r O)))
      (y 0) (s (r z)) (s (r d))))
    (ForcingProofContext.and_exists hZ1 (r w) (r z) (r d) (x 0) (r O) hw1 (.conjR (.conjR hx)) hO1)
    (out.rename r) ?_
  intro l1 Δ1 s y hZ2 move hy
  let R := s ∘ r
  have carry {P : Formula m} (h : Derives Γ P) : Derives Δ1 (P.rename R) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ _) (carry hw)
  have hx2 := of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename]; rfl)
    (move (.conjR hx))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use R (s (x 0)) (y 0) hZ2 carry hx2 (.conjR hy))

private theorem with_outer_density_context {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z d W M O Y : Fin m) (hw : Derives Γ (omega w))
    (hW : Derives Γ (formulaCode w W z d)) (hM : Derives Γ (formulaCode w M z d))
    (hO : Derives Γ (formulaCode w O z d)) (hYOriginal : Derives Γ (formulaCode w Y z d)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (H0 H1 H : Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (r W) (r M)) H0 (r z) (r d)) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two H0 (r O)) H1 (r z) (r d)) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two H1 (r Y)) H (r z) (r d)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_outer_guard_context hZ w z d W M O hw hW hM hO out ?_
  intro l Δ1 R H0 H1 hZ2 carry hX hY
  have hw2 := of_eq (omega_rename _ R) (carry hw)
  have hY2 := of_eq (formulaCode_rename _ _ _ _ R) (carry hYOriginal)
  refine eliminate_objects hZ2 1 (fun t u => (Formula.mem (u 0) (t (R w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (t (R w)) (SyntaxAtomSyntax.two (t H1) (t (R Y)))
      (u 0) (t (R z)) (t (R d))))
    (ForcingProofContext.and_exists hZ2 (R w) (R z) (R d) H1 (R Y) hw2 (.conjR hY) hY2)
    (out.rename R) ?_
  intro l2 Δ2 t u hZ3 move2 hu
  let T := t ∘ R
  have carry2 {P : Formula m} (h : Derives Γ P) : Derives Δ2 (P.rename T) :=
    of_eq (SourceAlgebra.rename_comp P R t) (move2 (carry h))
  exact of_eq (SourceAlgebra.rename_comp out R t).symm
    (use T (t H0) (t H1) (u 0) hZ3 carry2
      (of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename]; rfl) (move2 hX))
      (of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename]; rfl) (move2 hY)) (.conjR hu))


private theorem close_guarded_universal {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f A b c d t L S N Body Parent G W M O Tail Inner H0 H1 : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m)
    (hOpening : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S N Body Parent images opened))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hM : Derives Γ (formulaCode w M z d)) (hO : Derives Γ (formulaCode w O z d))
    (hTail : Derives Γ (formulaCode w Tail z d)) (hInner : Derives Γ (formulaCode w Inner z d))
    (hAnd0 : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two W M) H0 z d))
    (hAnd1 : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two H0 O) H1 z d))
    (hOuterCode : Derives Γ (binaryCode 2 w M Inner (opened 8)))
    (hInnerCode : Derives Γ (binaryCode 2 w O Tail Inner))
    (pTail : Derives Γ (implication test w z d H1 Tail)) :
    Derives Γ (implication test w z b G Parent) := by
  have hi := Derives.conjL hOpening
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have hc := Derives.conjL (.conjR (.conjR (.conjR hi)))
  have hG := SyntaxWeakenFreeOutput.source_type hZ w z b d G W hw hWeak
  have hW := SyntaxWeakenFreeOutput.target_type w z b d G W hWeak
  have hWAbs := ForcingFreshBackground.derive hZ w z b c d G W (.conjI hw (.conjI hz (.conjI hc hWeak)))
  have hRest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpening)))))))
  have hAllCode := Derives.conjL (.conjR hRest)
  have hAbs := Derives.conjR (.conjR (.conjR hRest))
  have hBody := SyntaxTopFormulaTyping.abstract_source_type hZ w z b c d (opened 8) (opened 4) hw hAbs
  have hBound := SyntaxTopFormulaTyping.abstract_target_type w z b c d (opened 8) (opened 4) hAbs
  have pInner := curry_into hZ w z d H0 O H1 Tail Inner hw hz (.conjR hAnd0) hO hTail
    (.conjL hAnd1) hInnerCode pTail
  have pBody := curry_into hZ w z d W M H0 Inner (opened 8) hw hz hW hM hInner
    (.conjL hAnd0) hOuterCode pInner
  have pAll := ForcingProofUniversal.generalize_body hZ test w z b c d G W M Inner (opened 8) (opened 4)
    hw hz hG hWAbs (.conjI hOuterCode (.conjI hBody (.conjI pBody (.conjI hAbs hBound))))
  refine eliminate_objects hZ 1 (fun r x =>
    (SyntaxLogicalSyntax.singleCode 9 (r w) (r (opened 4)) (x 0)).conj
      (implication test (r w) (r z) (r b) (r G) (x 0))) pAll (implication test w z b G Parent) ?_
  intro l Δ r x hZ1 lift hX
  have eq := SyntaxLogicalFields.single_unique hZ1 9 (r w) (r (opened 4)) (x 0) (r Parent)
    (of_eq (omega_rename _ r) (lift hw)) (.conjL hX)
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (lift hAllCode))
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (witness_proof_output (r w) (r z) (r b) (r G) (x 0) (r Parent) eq (.conjR hX))



-- Reconstruct an actual existential instance in a background containing its
-- two guards and its final conjunct, and apply its raised rejection there.
private theorem falsum_at_guarded_instance {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z d c t W M O F Mid Pos Bound E Reject Bot H0 H1 H : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hW : Derives Γ (formulaCode w W z d)) (hM : Derives Γ (formulaCode w M z d))
    (hO : Derives Γ (formulaCode w O z d)) (hF : Derives Γ (formulaCode w F z d))
    (hE : Derives Γ (formulaCode w E z d)) (hBot : Derives Γ (formulaCode w Bot z d))
    (hRejectT : Derives Γ (formulaCode w Reject z d))
    (hAnd0 : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two W M) H0 z d))
    (hAnd1 : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two H0 O) H1 z d))
    (hAnd : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two H1 F) H z d))
    (hMid : Derives Γ (binaryCode 0 w O F Mid)) (hPos : Derives Γ (binaryCode 0 w M Mid Pos))
    (hInst : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z d c t Bound Pos))
    (hEx : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w Bound E))
    (hReject : Derives Γ (binaryCode 2 w E Bot Reject))
    (pReject : Derives Γ (implication test w z d W Reject)) :
    Derives Γ (implication test w z d H Bot) := by
  have hH0 := Derives.conjR hAnd0
  have hH1 := Derives.conjR hAnd1
  have hH := Derives.conjR hAnd
  have pH1 := ForcingRelationGuardProof.project hZ test false w z d H1 F H hw hz hH1 hF hH (.conjL hAnd)
  have pF := ForcingRelationGuardProof.project hZ test true w z d H1 F H hw hz hH1 hF hH (.conjL hAnd)
  have p1H0 := ForcingRelationGuardProof.project hZ test false w z d H0 O H1 hw hz hH0 hO hH1 (.conjL hAnd1)
  have p1O := ForcingRelationGuardProof.project hZ test true w z d H0 O H1 hw hz hH0 hO hH1 (.conjL hAnd1)
  have p0W := ForcingRelationGuardProof.project hZ test false w z d W M H0 hw hz hW hM hH0 (.conjL hAnd0)
  have p0M := ForcingRelationGuardProof.project hZ test true w z d W M H0 hw hz hW hM hH0 (.conjL hAnd0)
  have pH0 := ForcingRelationGuardProof.chain hZ test w z d H H1 H0 hw hz hH hH1 hH0 pH1 p1H0
  have pO := ForcingRelationGuardProof.chain hZ test w z d H H1 O hw hz hH hH1 hO pH1 p1O
  have pM := ForcingRelationGuardProof.chain hZ test w z d H H0 M hw hz hH hH0 hM pH0 p0M
  have pW := ForcingRelationGuardProof.chain hZ test w z d H H0 W hw hz hH hH0 hW pH0 p0W
  have pLocalReject := ForcingRelationGuardProof.chain hZ test w z d H W Reject hw hz hH hW hRejectT pW pReject
  exact ForcingDensityGuards.falsum_from_rejected_instance hZ
    w z d c t H M O F Mid Pos Bound E Reject Bot hw hz hH hM hO hF hE hBot
    hMid hPos hInst hEx hReject pM pO pF pLocalReject

/-- If the actual density tail is rejected under the widened background,
the same opened r proves the negative forcing universal at q. The positive
instance must use the member, order and forcing codes from the same opening. -/
private theorem negative_from_rejected_tail {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f j N C b c d t L S G W body Parent F Bot Mid Pos Bound E Reject : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (hNeg : Derives Γ (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes))
    (hQueries : Derives Γ (ForcingRawModalBody.data w (negOpen 7) (images 9) A f z d
      (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut))
    (hOperand : Derives Γ (ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) F Bot))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hMid : Derives Γ (binaryCode 0 w (negOut 2) F Mid))
    (hPos : Derives Γ (binaryCode 0 w (negOut 1) Mid Pos))
    (hInst : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z d c t Bound Pos))
    (hEx : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w Bound E))
    (hE : Derives Γ (formulaCode w E z d))
    (hReject : Derives Γ (binaryCode 2 w E Bot Reject))
    (hRejectT : Derives Γ (formulaCode w Reject z d))
    (pReject : Derives Γ (implication test w z d W Reject)) :
    Derives Γ (implication test w z b G Parent) := by
  have hOpening := Derives.conjL hNeg
  have hInput := Derives.conjL hOpening
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hW := SyntaxWeakenFreeOutput.target_type w z b d G W hWeak
  have query_type (X Y : Fin m) (h : Derives Γ (substituted w (negOpen 7) (images 9) A f z d X Y)) :
      Derives Γ (formulaCode w Y z d) :=
    SyntaxMixedFormulaJudgment.target_type w (negOpen 7) (images 9) A f z d X Y h
  let M := negOut 1
  let O := negOut 2
  let Tail := negOut 3
  let Inner := negOut 0
  have hLeft := Derives.conjL hQueries
  have hRight := Derives.conjR hQueries
  have hM := query_type (negData 3) M (.conjL (.conjR hLeft))
  have hO := query_type (negData 4) O (.conjL (.conjR hRight))
  have hF := query_type (negData 2) F (.conjL (.conjR hOperand))
  have hBot := query_type (negNodes 0) Bot (.conjR (.conjR hOperand))
  have hTail := query_type (negNodes 1) Tail (.conjR (.conjR hRight))
  have hInner := query_type (negNodes 2) Inner (.conjR (.conjR hLeft))
  refine with_outer_density_context hZ w z d W M O F hw hW hM hO hF
    (implication test w z b G Parent) ?_
  intro l Δ r H0 H1 H hZ1 lift hAnd0 hAnd1 hAnd
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have typed {X : Fin m} (h : Derives Γ (formulaCode w X z d)) :
      Derives Δ (formulaCode (r w) (r X) (r z) (r d)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have pBot := falsum_at_guarded_instance hZ1 (r w) (r z) (r d) (r c) (r t)
    (r W) (r M) (r O) (r F) (r Mid) (r Pos) (r Bound) (r E) (r Reject) (r Bot) H0 H1 H
    hw1 hz1 (typed hW) (typed hM) (typed hO) (typed hF) (typed hE) (typed hBot) (typed hRejectT)
    hAnd0 hAnd1 hAnd
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hMid))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hPos))
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ r) (lift hInst))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (lift hEx))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hReject))
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pReject))
  have pTail := curry_into hZ1 (r w) (r z) (r d) H1 (r F) H (r Bot) (r Tail)
    hw1 hz1 (.conjR hAnd1) (typed hF) (typed hBot) (.conjL hAnd)
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL hOperand))) pBot
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (close_guarded_universal hZ1 (r w) (r z) (r a) (r f) (r A) (r b) (r c) (r d)
      (r t) (r L) (r S) (r N) (r body) (r Parent) (r G) (r W) (r M) (r O) (r Tail) (r Inner)
      H0 H1 (r ∘ images) (r ∘ negOpen)
      (of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images negOpen r) (lift hOpening))
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak))
      (typed hM) (typed hO) (typed hTail) (typed hInner) hAnd0 hAnd1
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL hLeft)))
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL hRight))) pTail)



-- Raise the exact coded rejection of an existential across the opening's
-- free-variable shift. Falsum retains its code, and the Root is rebuilt.
private theorem with_raised_existential_rejection {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b d G W E E' Reject Bot I J : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hd : Derives Γ (successor d b))
    (hId : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z I))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b d J))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hEx : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d E E'))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hReject : Derives Γ (binaryCode 2 w E Bot Reject))
    (pReject : Derives Γ (implication test w z b G Reject)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Rejection : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (formulaCode (r w) (r Bot) (r z) (r d)) →
      Derives Δ (binaryCode 2 (r w) (r E') (r Bot) Rejection) →
      Derives Δ (formulaCode (r w) Rejection (r z) (r d)) →
      Derives Δ (implication test (r w) (r z) (r d) (r W) Rejection) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hG := SyntaxWeakenFreeOutput.source_type hZ w z b d G W hw hWeak
  have guards := Derives.conjR (FormulaCodeProperties.guards w G z b hG)
  have hb := Derives.conjR guards
  have hzN := Derives.conjL guards
  have hEt := SyntaxWeakenFreeOutput.target_type w z b d E E' hEx
  have hCtx := Derives.conjR (FormulaCodeProperties.guards w E' z d hEt)
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z d Bot hw hBot)) hCtx
  have hBotWeak := WeakenFreeProgramCorrectness.reverse hZ w z b d Bot Bot hw
    (InternalFalseRoot.weaken_falsum hZ w z b d Bot hw hz hb hd hBot)
  have he := FormulaCodeConstruct.exists_of_fiber 2 7 w (SyntaxAtomSyntax.two E' Bot) z d
    (FormulaCodeConstructors.binary2 hZ w z d E' Bot hw (.conjI hCtx (.conjI hEt hBotT)))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 7 (r w) (SyntaxAtomSyntax.two (r E') (r Bot)) (v 0) (r z) (r d)))
    he out ?_
  intro l Δ r v hZ1 lift h
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hd1 := of_eq (successor_rename _ _ r) (lift hd)
  have hReject1 : Derives Δ (binaryCode 2 (r w) (r E') (r Bot) (v 0)) := .conjL (.conjR h)
  have raised := Derives.impE (.conjR (SyntaxWeakenFreeLogicalInternal.binary_iff hZ1 2
    (r w) (r z) (r b) (r d) (r Reject) (v 0) (r E) (r Bot) (r E') (r Bot) hw1 (lift hzN) (lift hb) hd1
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hReject)) hReject1))
    (.conjI (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hEx))
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hBotWeak)))
  have pReject1 := ForcingOldParentInstance.raise_implication hZ1 test
    (r w) (r z) (r b) (r d) (r G) (r Reject) (r W) (v 0) (r I) (r J)
    hw1 (of_eq (empty_rename _ r) (lift hz)) hd1
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift hId))
    (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ r) (lift hShift))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak)) raised
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pReject))
  exact use r (v 0) hZ1 lift (of_eq (formulaCode_rename _ _ _ _ r) (lift hBotT))
    hReject1 (.conjR (.conjR h)) pReject1

/-- Open the actual density existential and the actual negative universal at
the same fresh condition. Once their three field queries agree, generate the
weakening of the rejection using the existing code constructors and raise the
original Root proof. The resulting universal is the original negative query. -/
theorem negative_from_density_openings {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f j N C b c d t L S G W body Parent F Bot
      da dA DL DS E EB TailM TailO TailF TailMid OldE Reject : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m)
    (hNeg : Derives Γ (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes))
    (hQueries : Derives Γ (ForcingRawModalBody.data w (negOpen 7) (images 9) A f z d
      (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut))
    (hOperand : Derives Γ (ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) F Bot))
    (hPos : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z da f dA b c d t DL DS
      E EB OldE posImages posOpen))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (posOpen 7) (posImages 9) dA f z d
      TailM TailO TailF TailMid (posOpen 8) posOut))
    (hEqM : Derives Γ (.equal (posOut 1) (negOut 1)))
    (hEqO : Derives Γ (.equal (posOut 2) (negOut 2)))
    (hEqF : Derives Γ (.equal (posOut 3) F))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hReject : Derives Γ (binaryCode 2 w OldE Bot Reject))
    (pReject : Derives Γ (implication test w z b G Reject)) :
    Derives Γ (implication test w z b G Parent) := by
  have hOpening := Derives.conjL hNeg
  have hi := Derives.conjL hOpening
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have hd := Derives.conjL (.conjR (.conjR (.conjR (.conjR hi))))
  have hMaps := Derives.conjL (.conjR (.conjL (.conjR hOpening)))
  have hId := Derives.conjL hMaps
  have hShift := Derives.conjL (.conjR hMaps)
  have hQuant := ForcingFreshParentOpening.weakened_quantified hZ false w z da f dA b c d t DL DS
    E EB OldE posImages posOpen hPos
  have hRest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hPos))))))))
  have hInverse := Derives.conjL (.conjR hRest)
  have hInst := Derives.conjR (.conjR (.conjR (.conjR (.conjR hInverse))))
  have hMid := SyntaxRenameLogicalSubst.binary_y 0 w (negOut 2) (posOut 3) (posOut 0) F hEqF
    (SyntaxRenameLogicalSubst.binary_x 0 w (posOut 2) (posOut 3) (posOut 0) (negOut 2) hEqO
      (.conjL (.conjR hFields)))
  have hBody := SyntaxRenameLogicalSubst.binary_x 0 w (posOut 1) (posOut 0) (posOpen 8) (negOut 1)
    hEqM (.conjL (.conjL hFields))
  have hEt := SyntaxWeakenFreeOutput.target_type w z b d OldE (posOpen 6) (.conjL hQuant)
  have hBotQuery := Derives.conjR (.conjR hOperand)
  have hBotRaw := Derives.conjL (.conjL (.conjL (.conjR (.conjR hNeg))))
  have hBotEq := SyntaxMixedFormulaNullary.unique hZ false w (negOpen 7) (images 9) A f z d
    (negNodes 0) Bot hw hBotRaw hBotQuery
  have hBotCtor : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot) := by
    let P := SyntaxAtomSyntax.zeroScalar w.castSucc (Fin.last m)
    exact of_eq (by simp only [P, SyntaxAtomSyntax.zeroScalar, Formula.instantiate,
      SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq])
      (.eqSubst P (eq_symm hBotEq) (of_eq (by simp only [P, SyntaxAtomSyntax.zeroScalar, Formula.instantiate,
        SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]) hBotRaw))
  refine with_raised_existential_rejection hZ w z b d G W OldE (posOpen 6) Reject Bot (images 0) (images 1)
    hw hz hd hId hShift hWeak (.conjL hQuant) hBotCtor hReject pReject (implication test w z b G Parent) ?_
  intro l Δ r Rejection hZ1 lift _ hReject1 hRejectT pReject1
  have weakG := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak)
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (negative_from_rejected_tail hZ1 Reln (r w) (r z) (r a) (r A) (r f) (r j) (r N) (r C)
      (r b) (r c) (r d) (r t) (r L) (r S) (r G) (r W) (r body) (r Parent) (r F) (r Bot)
      (r (posOut 0)) (r (posOpen 8)) (r (posOpen 5)) (r (posOpen 6)) Rejection
      (r ∘ images) (r ∘ negOpen) (r ∘ negData) (r ∘ negNodes) (r ∘ negOut)
      (of_eq (ForcingRawModalBody.negativeRecord_rename Reln w z a f A b c d t L S j C N body Parent
        images negOpen negData negNodes r) (lift hNeg))
      (of_eq (ForcingRawModalBody.data_rename _ _ _ _ _ _ _ _ _ _ _ _ negOut r) (lift hQueries))
      (of_eq (ForcingFormulaDiagram.binaryData_rename 2 _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hOperand)) weakG
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hMid))
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hBody))
      (of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ r) (lift hInst))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (lift (.conjR hQuant)))
      (of_eq (formulaCode_rename _ _ _ _ r) (lift hEt)) hReject1 hRejectT pReject1)


-- The density compiler has two raw bound slots. Remove the inherited q
-- prefix and cancel the actual r rebind in both executions.
private theorem with_matching_density_operand {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j N C b c d t L S body Parent F Bot
      DL DS E EB TailMid OldE D q q' : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m)
    (density : Fin 7 → Fin m)
    (hA : Derives Γ (successor A a))
    (hNeg : Derives Γ (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes))
    (hQueries : Derives Γ (ForcingRawModalBody.data w (negOpen 7) (images 9) A f z d
      (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut))
    (hOperand : Derives Γ (ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) F Bot))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hPos : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z A f B b c d t DL DS
      E EB OldE posImages posOpen))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (posOpen 7) (posImages 9) B f z d
      (density 4) (density 5) (density 6) TailMid (posOpen 8) posOut))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hOldPrefix : Derives Γ (StructuralListSyntax.consCode w q L DL))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (posImages 9) j q' (images 9)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Q K Fr : Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r d) Q) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r a) (r z) (r d) K) →
      Derives Δ (StructuralListSyntax.consCode (r w) Q K (r (posImages 8))) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r d) (r (posImages 9)) (r j) (r t) Fr) →
      Derives Δ (.equal (r (posOut 3)) (r F)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have hOpening := Derives.conjL hNeg
  have hInput := Derives.conjL hOpening
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hInput))))))
  have hCons := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpening)))))))
  have hRecord := Derives.conjR hNeg
  have hCompiler := Derives.conjL hRecord
  have hRebound := Derives.conjL (.conjR hCompiler)
  have hShell := Derives.conjL (.conjR hRecord)
  have hBot := Derives.conjL (.conjL hShell)
  have hTail := Derives.conjL (.conjL (.conjR hShell))
  have hTailQuery := Derives.conjR (.conjR (.conjR hQueries))
  have hNegImages := Derives.conjL (.conjR hOpening)
  have hPosImages := Derives.conjL (.conjR hPos)
  have hPosF := Derives.conjR (.conjR (.conjR hFields))
  refine ForcingDensityInstantiation.with_direct_witness_query hZ Reln w z a A B f j C D b c d t DL DS
    E EB OldE (posOut 3) density posImages posOpen hA hDensity hPos hPosF out ?_
  intro l Δ r Q K Fr hZ1 lift hQ hK hPrefix hFr hDirect
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hEqK := ForcingWeakenedImages.bound_tail_agrees hZ1 (r w) (r a) (r A) (r f)
    (r z) (r b) (r d) (r L) (r S) (r DL) (r DS) (r q) Q K (r ∘ images) (r ∘ posImages)
    (of_eq (successor_rename _ _ r) (lift hA))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hq)) hQ hK
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hOldPrefix)) hPrefix
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images r) (lift hNegImages))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ posImages r) (lift hPosImages))
  have hDirect' := SyntaxMixedFormulaJudgmentSubst.subst_r (r w) K Fr (r a) (r f) (r z) (r d)
    (r C) (r (posOut 3)) (r (images 8)) (eq_symm hEqK) hDirect
  have hBot1 : Derives Δ (SyntaxNodeSyntax.constructor 0 0 (r w) Fin.elim0 (r (negNodes 0))) :=
    of_eq (by simp only [SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.zero_map]) (lift hBot)
  have canonical := ForcingRawNegTail.canonical_code hZ1 (r w) (r z) (r a) (r A) (r f) (r d)
    (r (images 8)) (r (negOpen 7)) (r (images 9)) (r (posImages 9)) (r j) (r t) (r q') Fr
    (r C) (r (negData 2)) (r (negNodes 0)) (r (negNodes 1)) (r (negOut 3)) (r (posOut 3)) (r (negNodes 0))
    hw1 (of_eq (empty_rename _ r) (lift hz)) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hCons))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected)) hFr
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRebound))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hTail)) hBot1
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hTailQuery)) hDirect' hBot1
  have eq := Derives.conjL (SyntaxLogicalFields.binary_fields hZ1 2 (r w) (r (posOut 3)) (r (negNodes 0))
    (r F) (r Bot) (r (negOut 3)) hw1 canonical (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL hOperand))))
  exact use r Q K Fr hZ1 lift hQ hK hPrefix hFr eq


private theorem selected_witness_agrees {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b d L S Base q q' Q K : Fin m) (images : Fin 10 → Fin m)
    (hz : Derives Γ (empty z)) (hA : Derives Γ (successor A a))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b L))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hQ : Derives Γ (SyntaxTermSyntax.term w z d Q))
    (hK : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z d K))
    (hOld : Derives Γ (StructuralListSyntax.consCode w q L Base))
    (hNew : Derives Γ (StructuralListSyntax.consCode w Q K (images 8)))
    (hImages : Derives Γ (ForcingWeakenedImages.data w A f z b d Base S images))
    (hRenamed : Derives Γ (SyntaxRenameTermSyntax.renamed w (images 2) (images 3) z b z d q q')) :
    Derives Γ (.equal q' Q) := by
  have hw := Derives.conjL (.conjL hImages)
  have hi := SyntaxIndexLiftOrder.zero_member hZ w a A z hw (.conjL hL) hA hz
  have hOldField := StructuralListFieldCons.zero_value hZ w q L Base z hw
    (SyntaxTerms.range hZ w z b q hw hq) (.conjL (.conjL (.conjR (.conjR hL)))) hOld hz
  let rows : Fin 6 → Fin m := Fin.cases (images 4) (Fin.cases (images 5) (Fin.cases (images 6)
    (Fin.cases (images 7) (SyntaxAtomSyntax.two (images 8) (images 9)))))
  have hImage := ForcingReindexedImages.field_iff hZ true w A f z b z d Base S (images 2) (images 3)
    z q q' rows (.conjR (.conjR hImages)) (.conjI hi hOldField)
  have hImageField : Derives Γ (StructuralListFieldSyntax.field w (images 8) z q') :=
    .conjR (.impE (.conjR hImage) hRenamed)
  have hNewField := StructuralListFieldCons.zero_value hZ w Q K (images 8) z hw
    (SyntaxTerms.range hZ w z d Q hw hQ) (.conjL (.conjL (.conjR (.conjR hK)))) hNew hz
  exact StructuralListFieldValues.unique hZ w (images 8) z q' Q hw
    (OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz) hImageField hNewField

private theorem selected_table_at_equal_witness {m} {Γ : Context m}
    (w f z d Base j q Q Selected : Fin m) (eq : Derives Γ (.equal q Q))
    (h : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j q Selected)) :
    Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Q Selected) := by
  let P := ForcingReflexiveImages.replacement w.castSucc f.castSucc z.castSucc d.castSucc
    Base.castSucc j.castSucc (Fin.last m) Selected.castSucc
  have at_point (x : Fin m) : P.instantiate x = ForcingReflexiveImages.replacement w f z d Base j x Selected := by
    simp only [P, Formula.instantiate, ForcingReflexiveImages.replacement_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (at_point Q) (.eqSubst P eq (of_eq (at_point q).symm h))

/-- Obtain the original negative universal from the two actual fresh openings.
The three query equalities are generated on the inherited bound table and the
actual free table with q in the selected column. -/
theorem negative_from_paired_density_openings {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S G W body Parent F Bot
      DL DS E EB TailMid OldE D q q' Reject : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m)
    (density : Fin 7 → Fin m)
    (hA : Derives Γ (successor A a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes))
    (hNegFields : Derives Γ (ForcingRawModalBody.guardData Reln w (negOpen 7) (images 9) A f z d t
      (negData 1) (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut))
    (hOperand : Derives Γ (ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) F Bot))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hPos : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z A f B b c d t DL DS
      E EB OldE posImages posOpen))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (posOpen 7) (posImages 9) B f z d
      (density 4) (density 5) (density 6) TailMid (posOpen 8) posOut))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hOldPrefix : Derives Γ (StructuralListSyntax.consCode w q L DL))
    (hRenamedQ : Derives Γ (SyntaxRenameTermSyntax.renamed w (posImages 2) (posImages 3) z b z d q q'))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (posImages 9) j q' (images 9)))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hReject : Derives Γ (binaryCode 2 w OldE Bot Reject))
    (pReject : Derives Γ (implication test w z b G Reject)) :
    Derives Γ (implication test w z b G Parent) := by
  have hNegOpen := Derives.conjL hNeg
  have hInput := Derives.conjL hNegOpen
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hInput))))))
  have hL := Derives.conjL (.conjR (.conjR (.conjL (.conjL (.conjR hNegOpen)))))
  have hPosImages := Derives.conjL (.conjR hPos)
  have hBase := Derives.conjR (SyntaxMixedImageCodePairs.term_lists w (posImages 6) (posImages 7)
    A f z d (posImages 8) (posImages 9) (.conjR (.conjR (.conjR (.conjR hPosImages)))))
  let out := implication test w z b G Parent
  refine with_matching_density_operand hZ Reln w z a A B f j N C b c d t L S body Parent F Bot
    DL DS E EB TailMid OldE D q q' images negOpen negData negNodes negOut posImages posOpen posOut density
    hA hNeg (.conjL hNegFields) hOperand hDensity hPos hFields hq hOldPrefix hSelected out ?_
  intro l Δ r Q K Fr hZ1 lift hQ hK hPrefix hFr hEqF
  have hA1 := of_eq (successor_rename _ _ r) (lift hA)
  have hPos1 := of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _
    posImages posOpen r) (lift hPos)
  have hFields1 := of_eq (ForcingRawModalBody.nestedData_rename 0 _ _ _ _ _ _ _ _ _ _ _ _ posOut r) (lift hFields)
  have eq := selected_witness_agrees hZ1 (r w) (r z) (r a) (r A) (r f) (r b) (r d)
    (r L) (r DS) (r DL) (r q) (r q') Q K (r ∘ posImages)
    (of_eq (empty_rename _ r) (lift hz)) hA1
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hL))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hq)) hQ hK
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hOldPrefix)) hPrefix
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ posImages r) (lift hPosImages))
    (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (lift hRenamedQ))
  have hSelected1 := selected_table_at_equal_witness (r w) (r f) (r z) (r d) (r (posImages 9))
    (r j) (r q') Q (r (images 9)) eq (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected))
  refine ForcingDensityInstantiation.with_opened_witness_guards hZ1 Reln (r w) (r z) (r a) (r A) (r B)
    (r f) (r j) (r C) (r D) (r b) (r c) (r d) (r t) (r DL) (r DS) (r E) (r EB) (r OldE) Q K Fr
    (r ∘ density) (r ∘ posImages) (r ∘ posOpen) (r ∘ posOut) (r TailMid) hA1
    (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ r) (lift hDensity))
    hPos1 hFields1 hQ hK hPrefix hFr (out.rename r) ?_
  intro l' Δ' s head Order hZ2 move hMember hOrder
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ' (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hz2 := of_eq (empty_rename _ ρ) (carry hz)
  have hf2 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hf)
  have hj2 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hj)
  have selected := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (move hSelected1)
  have neg := of_eq (ForcingRawModalBody.guardData_rename Reln w (negOpen 7) (images 9) A f z d t
    (negData 1) (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut ρ) (carry hNegFields)
  have eqM := ForcingDensityGuards.rejected_density_members_agree hZ2 Reln (ρ w) (ρ z) (ρ f) (ρ d)
    (ρ (posImages 9)) (ρ (images 9)) (ρ j) (ρ i) (ρ t) (s Q) (ρ A) (ρ B)
    (ρ (density 1)) (ρ (negData 1)) (ρ (density 4)) (ρ (negData 3)) (ρ (posOut 1)) (ρ (negOut 1))
    hw2 hz2 hf2 hj2 (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hi)) selected hMember (.conjL (.conjR neg))
  have eqO := ForcingDensityGuards.rejected_density_orders_agree hZ2 Reln (ρ w) (ρ z) (ρ f) (ρ d)
    (ρ (posImages 9)) (ρ (images 9)) (s Fr) (ρ j) (ρ t) (s Q) (ρ A) (ρ A)
    head (ρ (negData 1)) Order (ρ (negData 4)) (ρ (posOut 2)) (ρ (negOut 2)) hw2 hz2 hf2 hj2
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (carry hBase))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (carry ht))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move hQ)) selected
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (move hFr))
    hOrder (.conjR (.conjR neg))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  exact of_eq (implication_rename test _ _ _ _ _ ρ).symm
    (negative_from_density_openings hZ2 Reln (ρ w) (ρ z) (ρ a) (ρ A) (ρ f) (ρ j)
      (ρ N) (ρ C) (ρ b) (ρ c) (ρ d) (ρ t) (ρ L) (ρ S) (ρ G) (ρ W) (ρ body) (ρ Parent)
      (ρ F) (ρ Bot) (ρ A) (ρ B) (ρ DL) (ρ DS) (ρ E) (ρ EB) (ρ (density 4)) (ρ (density 5))
      (ρ (density 6)) (ρ TailMid) (ρ OldE) (ρ Reject)
      (ρ ∘ images) (ρ ∘ negOpen) (ρ ∘ negData) (ρ ∘ negNodes) (ρ ∘ negOut)
      (ρ ∘ posImages) (ρ ∘ posOpen) (ρ ∘ posOut)
      (of_eq (ForcingRawModalBody.negativeRecord_rename Reln w z a f A b c d t L S j C N body Parent
        images negOpen negData negNodes ρ) (carry hNeg))
      (.conjL neg) (of_eq (ForcingFormulaDiagram.binaryData_rename 2 _ _ _ _ _ _ _ _ _ _ _ _ ρ) (carry hOperand))
      (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _
        posImages posOpen ρ) (carry hPos))
      (of_eq (ForcingRawModalBody.nestedData_rename 0 _ _ _ _ _ _ _ _ _ _ _ _ posOut ρ) (carry hFields))
      eqM eqO (move hEqF)
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ρ) (carry hWeak))
      (of_eq (binaryCode_rename _ _ _ _ _ ρ) (carry hReject))
      (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pReject)))



-- Read the actual negative compiler, member/order output and operand at the
-- selected fresh condition. This is shared by density and rejected density.
private theorem with_negative_opened_queries {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A f j N C b c d t L S body Parent : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m)
    (hOpening : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S N body Parent images negOpen))
    (hNegCode : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (cv : Fin 5 → Fin l) (sv q : Fin 4 → Fin l)
      (F Bot : Fin l), ZFContext.Evidence Δ → (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename ρ)) →
      Derives Δ (ForcingRawModalBody.negativeRecord Reln (ρ w) (ρ z) (ρ a) (ρ f) (ρ A)
        (ρ b) (ρ c) (ρ d) (ρ t) (ρ L) (ρ S) (ρ j) (ρ C) (ρ N) (ρ body) (ρ Parent)
        (ρ ∘ images) (ρ ∘ negOpen) cv sv) →
      Derives Δ (ForcingRawModalBody.guardData Reln (ρ w) (ρ (negOpen 7)) (ρ (images 9))
        (ρ A) (ρ f) (ρ z) (ρ d) (ρ t) (cv 1) (cv 3) (cv 4) (sv 1) (sv 2) (ρ (negOpen 8)) q) →
      Derives Δ (ForcingFormulaDiagram.binaryData 2 (ρ w) (ρ (negOpen 7)) (ρ (images 9))
        (ρ A) (ρ f) (ρ z) (ρ d) (cv 2) (sv 0) (q 3) F Bot) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  have hNegative := ForcingRawModalBody.from_negative hZ Reln w z a f A b c d t L S j C N body
    Parent images negOpen hOpening hNegCode
  refine eliminate_objects hZ 5 (fun r cv => ForcingRawModalBody.negativeAt Reln
    (r w) (r z) (r a) (r f) (r A) (r b) (r c) (r d) (r t) (r L) (r S) (r j) (r C) (r N) (r body)
    (r Parent) (r ∘ images) (r ∘ negOpen) cv) hNegative out ?_
  intro l Δ r cv hZ1 lift hAt
  refine eliminate_objects hZ1 4 (fun s sv => let e := s ∘ r
    ForcingRawModalBody.negativeRecord Reln (e w) (e z) (e a) (e f) (e A) (e b) (e c) (e d)
      (e t) (e L) (e S) (e j) (e C) (e N) (e body) (e Parent) (e ∘ images) (e ∘ negOpen) (s ∘ cv) sv)
    hAt (out.rename r) ?_
  intro l1 Δ1 s sv hZ2 move hRecord
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hGuarded := Derives.conjR (.conjR (.conjR hRecord))
  have hShell := Derives.conjL (.conjR (.conjR hRecord))
  have hTailCode : Derives Δ1 (binaryCode 2 (e w) (s (cv 2)) (sv 0) (sv 1)) :=
    .conjL (.conjL (.conjR hShell))
  apply of_eq (SourceAlgebra.rename_comp out r s).symm
  refine eliminate_objects hZ2 4 (fun u q => let i := u ∘ e
    ForcingRawModalBody.guardData Reln (i w) (i (negOpen 7)) (i (images 9)) (i A) (i f) (i z)
      (i d) (i t) (u (s (cv 1))) (u (s (cv 3))) (u (s (cv 4))) (u (sv 1)) (u (sv 2))
      (i (negOpen 8)) q) hGuarded (out.rename e) ?_
  intro l2 Δ2 u q hZ3 move2 hGuard
  let i := u ∘ e
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename i) :=
    of_eq (SourceAlgebra.rename_comp F e u) (move2 (carry h))
  have hw := of_eq (omega_rename _ _) (carry2 (.conjL (.conjL hOpening)))
  have hQueries := Derives.conjL hGuard
  have hTailQuery := Derives.conjR (.conjR (.conjR hQueries))
  have hOperands := ForcingFormulaDiagram.binary_output hZ3 2 (i w) (i (negOpen 7)) (i (images 9))
    (i A) (i f) (i z) (i d) (u (sv 1)) (u (s (cv 2))) (u (sv 0)) (q 3) hw
    (of_eq (binaryCode_rename _ _ _ _ _ u) (move2 hTailCode)) hTailQuery
  apply of_eq (SourceAlgebra.rename_comp out e u).symm
  refine eliminate_objects hZ3 2 (fun v x => let ρ := v ∘ i
    ForcingFormulaDiagram.binaryData 2 (ρ w) (ρ (negOpen 7)) (ρ (images 9)) (ρ A) (ρ f) (ρ z) (ρ d)
      (v (u (s (cv 2)))) (v (u (sv 0))) (v (q 3)) (x 0) (x 1)) hOperands (out.rename i) ?_
  intro l3 Δ3 v x hZ4 move3 hOperand
  let ρ := v ∘ i
  have carry3 {F : Formula m} (h : Derives Γ F) : Derives Δ3 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F i v) (move3 (carry2 h))
  have hRecord3 := of_eq
    (ForcingRawModalBody.negativeRecord_rename Reln (e w) (e z) (e a) (e f) (e A) (e b) (e c)
      (e d) (e t) (e L) (e S) (e j) (e C) (e N) (e body) (e Parent) (e ∘ images) (e ∘ negOpen)
      (s ∘ cv) sv (v ∘ u))
    (of_eq (SourceAlgebra.rename_comp _ u v) (move3 (move2 hRecord)))
  have hGuard3 := of_eq (ForcingRawModalBody.guardData_rename Reln (i w) (i (negOpen 7))
    (i (images 9)) (i A) (i f) (i z) (i d) (i t) (u (s (cv 1))) (u (s (cv 3))) (u (s (cv 4)))
    (u (sv 1)) (u (sv 2)) (i (negOpen 8)) q v) (move3 hGuard)
  exact of_eq (SourceAlgebra.rename_comp out i v).symm
    (use ρ (v ∘ u ∘ s ∘ cv) (v ∘ u ∘ sv) (v ∘ q) (x 0) (x 1) hZ4 carry3 hRecord3 hGuard3 hOperand)



-- The witness statement in the pinned exists_force_neg: there is a q in
-- the carrier below p at which the original negative compilation holds.
private def counterexampleData {m}
    (w a A f j N z b L S M O : Fin m) (v : Fin 5 → Fin m) : Formula m :=
  (ForcingConditionRebind.compiled w a f A j N (v 0)).conj
    ((binaryCode 0 w O (v 0) (v 1)).conj
      ((binaryCode 0 w M (v 1) (v 2)).conj
        ((SyntaxLogicalSyntax.singleCode 10 w (v 2) (v 3)).conj
          (substituted w L S a f z b (v 3) (v 4)))))

private theorem with_coded_binary {m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (imp : Bool) (w a f P Q : Fin m)
    (hw : Derives Γ (omega w))
    (hP : Derives Γ (formulaCode w P a f)) (hQ : Derives Γ (formulaCode w Q a f))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (C : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode (if imp then 2 else 0) (r w) (r P) (r Q) C) →
      Derives Δ (formulaCode (r w) C (r a) (r f)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let tag := SyntaxLogicalSyntax.binaryTag (if imp then 2 else 0)
  let xs := SyntaxAtomSyntax.two P Q
  have hCtx := Derives.conjR (FormulaCodeProperties.guards w P a f hP)
  have hFiber : Derives Γ (FormulaCodeConstructSyntax.typedFiber 2 tag w xs a f) := by
    cases imp
    · exact FormulaCodeConstructors.binary0 hZ w a f P Q hw (.conjI hCtx (.conjI hP hQ))
    · exact FormulaCodeConstructors.binary2 hZ w a f P Q hw (.conjI hCtx (.conjI hP hQ))
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 tag (r w) (fun i => r (xs i)) (v 0) (r a) (r f)))
    (FormulaCodeConstruct.exists_of_fiber 2 tag w xs a f hFiber) out ?_
  intro l Δ r v hZ1 lift hv
  exact use r (v 0) hZ1 lift
    (of_eq (congrArg (fun args => SyntaxNodeSyntax.constructor 2 tag (r w) args (v 0))
      (SyntaxAtomSyntax.two_map P Q r)) (.conjL (.conjR hv))) (.conjR (.conjR hv))

private theorem with_counterexample_shell {m} {Γ : Context m}
    (hZ : ZFContext.Evidence Γ) (w a A f M O N : Fin m) (hw : Derives Γ (omega w))
    (hA : Derives Γ (successor A a)) (ha : Derives Γ (SyntaxTermSyntax.contexts w a f))
    (hM : Derives Γ (formulaCode w M A f)) (hO : Derives Γ (formulaCode w O A f))
    (hN : Derives Γ (formulaCode w N A f)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Mid Body Ex : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode 0 (r w) (r O) (r N) Mid) →
      Derives Δ (binaryCode 0 (r w) (r M) Mid Body) →
      Derives Δ (SyntaxLogicalSyntax.singleCode 10 (r w) Body Ex) →
      Derives Δ (formulaCode (r w) Ex (r a) (r f)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_coded_binary hZ false w A f O N hw hO hN out ?_
  intro l Δ r Mid hZ1 lift hMid htMid
  refine with_coded_binary hZ1 false (r w) (r A) (r f) (r M) Mid
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hM)) htMid (out.rename r) ?_
  intro l1 Δ1 s Body hZ2 move hBody htBody
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hFiber := FormulaCodeConstructors.existential hZ2 (e w) (e a) (e f) Body
    (of_eq (omega_rename _ e) (carry hw))
    (.conjI (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ e) (carry ha))
      (FormulaCodeRecursiveSyntax.intro_advanced (e w) Body (e a) (e f) (e A)
        (of_eq (successor_rename _ _ e) (carry hA)) htBody))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun p x => (Formula.mem (x 0) (p (e w))).conj
    (FormulaCodeConstructSyntax.typedAt 1 10 (p (e w)) (fun _ => p Body) (x 0) (p (e a)) (p (e f))))
    (FormulaCodeConstruct.exists_of_fiber 1 10 (e w) (fun _ => Body) (e a) (e f) hFiber) (out.rename e) ?_
  intro l2 Δ2 p x hZ3 move2 hx
  let ρ := p ∘ e
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e p) (move2 (carry h))
  have hMid' := of_eq (binaryCode_rename 0 (r w) (r O) (r N) Mid (p ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s p) (move2 (move hMid)))
  have hBody' := of_eq (binaryCode_rename 0 (e w) (e M) (s Mid) Body p) (move2 hBody)
  exact of_eq (SourceAlgebra.rename_comp out e p).symm
    (use ρ (p (s Mid)) (p Body) (x 0) hZ3 carry2 hMid' hBody' (.conjL (.conjR hx)) (.conjR (.conjR hx)))

private theorem counterexampleData_rename {m l}
    (w a A f j N z b L S M O : Fin m) (v : Fin 5 → Fin m) (r : Fin m → Fin l) :
    (counterexampleData w a A f j N z b L S M O v).rename r =
      counterexampleData (r w) (r a) (r A) (r f) (r j) (r N) (r z) (r b) (r L) (r S) (r M) (r O) (r ∘ v) := by
  simp only [counterexampleData, Formula.rename, ForcingConditionRebind.compiled_rename,
    binaryCode_rename, SyntaxLogicalSyntax.singleCode_rename, substituted_rename, Function.comp_apply]

private theorem with_counterexample_query {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A B f j C N b L S D E : Fin m) (density : Fin 7 → Fin m)
    (hw : Derives Γ (omega w)) (hA : Derives Γ (successor A a))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 5 → Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (counterexampleData (r w) (r a) (r A) (r f) (r j) (r N) (r z) (r b) (r L) (r S)
        (r (density 2)) (r (density 3)) v) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have hN := ForcingNegCode.compiled_type Reln w a A f j C N hNeg
  have hTables := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w L S a f z b D E hw hQuery)
  have hM := ForcingGuardCode.compiled_type false Reln w A f (density 1) (density 2) (.conjL (.conjR hDensity))
  have hO := ForcingGuardCode.compiled_type true Reln w A f (density 1) (density 3)
    (.conjL (.conjR (.conjR hDensity)))
  refine eliminate_objects hZ 1 (fun r x => ForcingConditionRebind.compiled
    (r w) (r a) (r f) (r A) (r j) (r N) (x 0)) (ForcingConditionRebind.total hZ w a f A j N hw hA hN) out ?_
  intro l Δ r x hZ1 lift hRebind
  have hRebound := ForcingConditionRebind.compiled_type (r w) (r a) (r f) (r A) (r j) (r N) (x 0) hRebind
  have hA1 := of_eq (successor_rename A a r) (lift hA)
  refine with_counterexample_shell hZ1 (r w) (r a) (r A) (r f) (r (density 2)) (r (density 3)) (x 0)
    (of_eq (omega_rename _ r) (lift hw)) hA1
    (of_eq (SyntaxTermSyntax.contexts_rename _ _ _ r) (lift (.conjR (FormulaCodeProperties.guards w N a f hN))))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hM)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hO))
    hRebound (out.rename r) ?_
  intro l1 Δ1 s Mid Body Ex hZ2 move hMid hBody hEx hType
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have he := SyntaxMixedFormulaOutputInduction.actual_exists hZ2 (e w) (e L) (e S) (e a) (e f)
    (e z) (e b) Ex (of_eq (omega_rename _ e) (carry hw))
    (.conjI hType (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (carry hTables)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun p y => substituted (p (e w)) (p (e L)) (p (e S))
    (p (e a)) (p (e f)) (p (e z)) (p (e b)) (p Ex) (y 0)) he (out.rename e) ?_
  intro l2 Δ2 p y hZ3 move2 hSubst
  let ρ := p ∘ e
  let v : Fin 5 → Fin l2 := Fin.cases (p (s (x 0))) (Fin.cases (p Mid)
    (Fin.cases (p Body) (SetLanguage.args2 (p Ex) (y 0))))
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e p) (move2 (carry h))
  have hRebind' := of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ (p ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s p) (move2 (move hRebind)))
  refine of_eq (SourceAlgebra.rename_comp out e p).symm (use ρ v hZ3 carry2 ?_)
  exact .conjI hRebind'
    (.conjI (of_eq (binaryCode_rename 0 _ _ _ _ p) (move2 hMid))
      (.conjI (of_eq (binaryCode_rename 0 _ _ _ _ p) (move2 hBody))
        (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename 10 _ _ _ p) (move2 hEx)) hSubst)))

private def counterexampleAt {m}
    (w z a A f j N b c T t L S M O : Fin m) (images : Fin 10 → Fin m)
    (point : Fin 4 → Fin m) (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m) :
    Formula m :=
  (counterexampleData w a A f j N z b L S M O v).conj
    ((ForcingFreshParentOpening.quantifiedData false w z a f A b c T t L S (v 3) (v 2) (v 4) images u).conj
      ((ForcingRawModalBody.nestedData 0 w (u 7) (images 9) A f z T M O (v 0) (v 1) (u 8) x).conj
        ((Formula.equal (point 1) (x 1)).conj (Formula.equal (point 2) (x 2)))))

private theorem counterexampleAt_rename {m l}
    (w z a A f j N b c T t L S M O : Fin m) (images : Fin 10 → Fin m)
    (point : Fin 4 → Fin m) (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m)
    (r : Fin m → Fin l) :
    (counterexampleAt w z a A f j N b c T t L S M O images point v u x).rename r =
      counterexampleAt (r w) (r z) (r a) (r A) (r f) (r j) (r N) (r b) (r c) (r T) (r t)
        (r L) (r S) (r M) (r O) (r ∘ images) (r ∘ point) (r ∘ v) (r ∘ u) (r ∘ x) := by
  simp only [counterexampleAt, counterexampleData_rename, Formula.rename,
    ForcingFreshParentOpening.quantifiedData_rename, ForcingRawModalBody.nestedData_rename, Function.comp_apply] <;> rfl

private def openedCounterexample {m}
    (w z a A f j N b c T t L S M O : Fin m) (images : Fin 10 → Fin m)
    (point : Fin 4 → Fin m) : Formula m :=
  existsMany 18 (counterexampleAt (old 18 w) (old 18 z) (old 18 a) (old 18 A) (old 18 f)
    (old 18 j) (old 18 N) (old 18 b) (old 18 c) (old 18 T) (old 18 t)
    (old 18 L) (old 18 S) (old 18 M) (old 18 O) (old 18 ∘ images) (old 18 ∘ point)
    (fun i => slot 18 (i.castAdd 13)) (fun i => slot 18 ((i.castAdd 4).natAdd 5))
    (fun i => slot 18 ((i.natAdd 9).natAdd 5)))

private theorem openedCounterexample_rename {m l}
    (w z a A f j N b c T t L S M O : Fin m) (images : Fin 10 → Fin m)
    (point : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (openedCounterexample w z a A f j N b c T t L S M O images point).rename r =
      openedCounterexample (r w) (r z) (r a) (r A) (r f) (r j) (r N) (r b) (r c) (r T) (r t)
        (r L) (r S) (r M) (r O) (r ∘ images) (r ∘ point) := by
  simp only [openedCounterexample, existsMany_rename, counterexampleAt_rename,
    Function.comp_def, lift_old, lift_slot]

/-- At the very same opened density condition q, generate and open the
counterexample existential. Its member and order fields equal the original
outer density guards because the two openings use the same actual tables. -/
theorem counterexample_at_density_condition {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A B f j C N b c T t L S D E : Fin m) (density : Fin 7 → Fin m)
    (nodes : Fin 5 → Fin m) (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hOpen : Derives Γ (ForcingFreshParentOpening.data w z a f A b c T t L S D (nodes 4) E images p))
    (hPoint : Derives Γ (ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z T
      (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point)) :
    Derives Γ (openedCounterexample w z a A f j N b c T t L S (density 2) (density 3) images point) := by
  let out := openedCounterexample w z a A f j N b c T t L S (density 2) (density 3) images point
  have hIn := Derives.conjL hOpen
  have hw := Derives.conjL hIn
  have hz := Derives.conjL (.conjR hIn)
  have hA := Derives.conjL (.conjR (.conjR hIn))
  have hc := Derives.conjL (.conjR (.conjR (.conjR hIn)))
  have hT0 := Derives.conjR (.conjR (.conjR (.conjR hIn)))
  have hT := Derives.conjL hT0
  have hfresh := Derives.conjL (.conjR hT0)
  have ht := Derives.conjL (.conjR (.conjR hT0))
  have hQuery := Derives.conjR (.conjR (.conjR (.conjR hT0)))
  have hImages := Derives.conjL (.conjR hOpen)
  refine with_counterexample_query hZ Reln w z a A B f j C N b L S D E density hw hA hNeg hDensity hQuery out ?_
  intro l Δ r v hZ1 lift hv
  have hr3 := Derives.conjR (.conjR (.conjR hv))
  refine ForcingDensityInstantiation.with_fresh_existential_body_at_images hZ1
    (r w) (r z) (r a) (r A) (r f) (r b) (r c) (r T) (r t) (r L) (r S)
    (v 3) (v 2) (v 4) (r (density 2)) (r (density 3)) (v 0) (v 1) (r ∘ images)
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (of_eq (successor_rename _ _ r) (lift hA)) (of_eq (successor_rename _ _ r) (lift hc))
    (of_eq (successor_rename _ _ r) (lift hT)) (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hfresh))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht)) (.conjL hr3)
    (.conjL (.conjR (.conjR hv))) (.conjL (.conjR hv)) (.conjR hr3)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images r) (lift hImages)) (out.rename r) ?_
  intro l1 Δ1 s u x hZ2 move hEx hFields
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hOld := of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images p ρ) (carry hOpen)
  have hOldFields := of_eq (ForcingRawModalBody.nestedData_rename 2 _ _ _ _ _ _ _ _ _ _ _ _ point ρ) (carry hPoint)
  have p6 := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOld)))))
  have u6 := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hEx)))))
  have hLists := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ2 (ρ w) (ρ (images 8))
    (ρ (images 9)) (ρ a) (ρ f) (ρ z) (ρ T) (ρ D) (ρ (p 6)) hw2 (.conjL p6))
  have hNat := Derives.conjL (.conjL (.conjR (.conjR (.conjL hLists))))
  have htNat := SyntaxTerms.range hZ2 (ρ w) (ρ z) (ρ T) (ρ t) hw2
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (carry ht))
  have he := StructuralConsUnique.unique hZ2 (ρ w) (ρ t) (ρ (images 8)) (u 7) (ρ (p 7)) hw2 htNat hNat
    (.conjL (.conjR u6)) (.conjL (.conjR p6))
  have same_guard (M X Y : Fin l1)
      (hOld : Derives Δ1 (substituted (ρ w) (ρ (p 7)) (ρ (images 9)) (ρ A) (ρ f) (ρ z) (ρ T) M X))
      (hNew : Derives Δ1 (substituted (ρ w) (u 7) (ρ (images 9)) (ρ A) (ρ f) (ρ z) (ρ T) M Y)) :
      Derives Δ1 (.equal X Y) :=
    SyntaxMixedFormulaOutputInduction.unique hZ2 (ρ w) (ρ (p 7)) (ρ (images 9)) (ρ A) (ρ f)
      (ρ z) (ρ T) M X Y hw2 hOld
      (SyntaxMixedFormulaJudgmentSubst.subst_r (ρ w) (u 7) (ρ (images 9)) (ρ A) (ρ f) (ρ z) (ρ T)
        M Y (ρ (p 7)) he hNew)
  have eqM := same_guard (ρ (density 2)) (ρ (point 1)) (x 1)
    (.conjL (.conjR (.conjL hOldFields))) (.conjL (.conjR (.conjL hFields)))
  have eqO := same_guard (ρ (density 3)) (ρ (point 2)) (x 2)
    (.conjL (.conjR (.conjR hOldFields))) (.conjL (.conjR (.conjR hFields)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (openedCounterexample_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ images point ρ).symm ?_
  apply HornBinderRules.intro_many 18 _ (Fin.addCases (m := 5) (n := 13) (motive := fun _ => Fin l1)
    (s ∘ v) (Fin.addCases (m := 9) (n := 4) (motive := fun _ => Fin l1) u x))
  have hv2 := of_eq (counterexampleData_rename _ _ _ _ _ _ _ _ _ _ _ _ v s) (move hv)
  have result : Derives Δ1 (counterexampleAt (ρ w) (ρ z) (ρ a) (ρ A) (ρ f) (ρ j) (ρ N)
      (ρ b) (ρ c) (ρ T) (ρ t) (ρ L) (ρ S) (ρ (density 2)) (ρ (density 3)) (ρ ∘ images)
      (ρ ∘ point) (s ∘ v) u x) := .conjI hv2 (.conjI hEx (.conjI hFields (.conjI eqM eqO)))
  exact of_eq (by simp only [counterexampleAt_rename, Function.comp_def, assign_old, assign_slot,
    Fin.addCases_left, Fin.addCases_right]) result


private def counterexampleOpeningInput {k m}
    (Reln : Formula (k+2)) (w z a A B f j C N b c T t L S D E : Fin m) (density : Fin 7 → Fin m)
    (nodes : Fin 5 → Fin m) (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m) :
    Formula m :=
  (ForcingNegCode.compiled Reln w a A f j C N).conj
    ((ForcingDensityCode.data Reln w a A B f j C D density).conj
      ((ForcingFreshParentOpening.data w z a f A b c T t L S D (nodes 4) E images p).conj
        (ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z T
          (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point)))

/-- Native ZF proves the existence of the original counterexample query and
its actual opening at the same fresh condition as the density universal. -/
theorem counterexample_opening_kernel_certificate {k m}
    (Reln : Formula (k+2)) (w z a A B f j C N b c T t L S D E : Fin m) (density : Fin 7 → Fin m)
    (nodes : Fin 5 → Fin m) (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((counterexampleOpeningInput Reln w z a A B f j C N b c T t L S D E
        density nodes images p point).imp
        (openedCounterexample w z a A f j N b c T t L S (density 2) (density 3) images point)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := counterexampleOpeningInput Reln w z a A B f j C N b c T t L S D E density nodes images p point
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h : Derives Γ Input := .hyp (Or.inl rfl)
  exact counterexample_at_density_condition (ZFContext.add (ZFContext.source_ZF m) Input)
    Reln w z a A B f j C N b c T t L S D E density nodes images p point
    (.conjL h) (.conjL (.conjR h)) (.conjL (.conjR (.conjR h))) (.conjR (.conjR (.conjR h)))


private def counterexampleRejectionAt {m}
    (w z d W M O Negative Bot H0 H1 : Fin m) : Formula m :=
  (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two W M) H0 z d).conj
    ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two H0 O) H1 z d).conj
      (InternalProofCurry.result test w z d H1 Negative Bot))

private theorem counterexampleRejectionAt_rename {m l}
    (w z d W M O Negative Bot H0 H1 : Fin m) (r : Fin m → Fin l) :
    (counterexampleRejectionAt w z d W M O Negative Bot H0 H1).rename r =
      counterexampleRejectionAt (r w) (r z) (r d) (r W) (r M) (r O) (r Negative) (r Bot) (r H0) (r H1) := by
  simp only [counterexampleRejectionAt, Formula.rename, FormulaCodeConstructSyntax.typedAt_rename,
    SyntaxAtomSyntax.two_map, InternalProofCurry.result_rename]

private def counterexampleRejection {m} (w z d W M O Negative Bot : Fin m) : Formula m :=
  existsMany 2 (counterexampleRejectionAt (old 2 w) (old 2 z) (old 2 d) (old 2 W) (old 2 M)
    (old 2 O) (old 2 Negative) (old 2 Bot) (slot 2 0) (slot 2 1))

private theorem counterexampleRejection_rename {m l}
    (w z d W M O Negative Bot : Fin m) (r : Fin m → Fin l) :
    (counterexampleRejection w z d W M O Negative Bot).rename r =
      counterexampleRejection (r w) (r z) (r d) (r W) (r M) (r O) (r Negative) (r Bot) := by
  simp only [counterexampleRejection, existsMany_rename, counterexampleRejectionAt_rename, lift_old, lift_slot]

/-- The original outer rejection implies that the negative forcing conjunct
at the density condition is rejected under the two actual density guards.
The outer existential proof is rebuilt from that condition's instance. -/
theorem reject_opened_counterexample {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f j N b c d t L S M O G W Reject Bot : Fin m)
    (images : Fin 10 → Fin m) (point : Fin 4 → Fin m) (v : Fin 5 → Fin m)
    (u : Fin 9 → Fin m) (x : Fin 4 → Fin m)
    (hRecord : Derives Γ (counterexampleAt w z a A f j N b c d t L S M O images point v u x))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hReject : Derives Γ (binaryCode 2 w (v 4) Bot Reject))
    (pReject : Derives Γ (implication test w z b G Reject)) :
    Derives Γ (counterexampleRejection w z d W (point 1) (point 2) (x 3) Bot) := by
  have hOpen := Derives.conjL (.conjR hRecord)
  have hFields := Derives.conjL (.conjR (.conjR hRecord))
  have hEq := Derives.conjR (.conjR (.conjR hRecord))
  have hi := Derives.conjL hOpen
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have hd := Derives.conjL (.conjR (.conjR (.conjR (.conjR hi))))
  have hMaps := Derives.conjL (.conjR (.conjL (.conjR hOpen)))
  have hW := SyntaxWeakenFreeOutput.target_type w z b d G W hWeak
  have hQuant := ForcingFreshParentOpening.weakened_quantified hZ false w z a f A b c d t L S
    (v 3) (v 2) (v 4) images u hOpen
  have hEt := SyntaxWeakenFreeOutput.target_type w z b d (v 4) (u 6) (.conjL hQuant)
  have tail := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen))))))))
  have inv := Derives.conjL (.conjR tail)
  have hInst := Derives.conjR (.conjR (.conjR (.conjR (.conjR inv))))
  have query_type (P Q : Fin m)
      (hq : Derives Γ (substituted w (u 7) (images 9) A f z d P Q)) :
      Derives Γ (formulaCode w Q z d) :=
    SyntaxMixedFormulaJudgment.target_type w (u 7) (images 9) A f z d P Q hq
  have eqM := eq_symm (.conjL hEq)
  have eqO := eq_symm (.conjR hEq)
  have hM := FormulaCodeTransport.code_root w (x 1) z d (point 1) eqM
    (query_type M (x 1) (.conjL (.conjR (.conjL hFields))))
  have hO := FormulaCodeTransport.code_root w (x 2) z d (point 2) eqO
    (query_type O (x 2) (.conjL (.conjR (.conjR hFields))))
  have hF := query_type (v 0) (x 3) (.conjR (.conjR (.conjR hFields)))
  have hMid := SyntaxRenameLogicalSubst.binary_x 0 w (x 2) (x 3) (x 0) (point 2) eqO
    (.conjL (.conjR hFields))
  have hBody := SyntaxRenameLogicalSubst.binary_x 0 w (x 1) (x 0) (u 8) (point 1) eqM
    (.conjL (.conjL hFields))
  let out := counterexampleRejection w z d W (point 1) (point 2) (x 3) Bot
  refine with_raised_existential_rejection hZ w z b d G W (v 4) (u 6) Reject Bot (images 0) (images 1)
    hw hz hd (.conjL hMaps) (.conjL (.conjR hMaps)) hWeak (.conjL hQuant) hBot hReject pReject out ?_
  intro l Δ r R hZ1 lift hBot1 hReject1 hRT pR
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hW1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hW)
  have hM1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hM)
  have hO1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hO)
  have hF1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hF)
  refine with_outer_density_context hZ1 (r w) (r z) (r d) (r W) (r (point 1)) (r (point 2)) (r (x 3))
    hw1 hW1 hM1 hO1 hF1 (out.rename r) ?_
  intro l1 Δ1 s H0 H1 H hZ2 move hAnd0 hAnd1 hAnd
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have type {F : Fin m} (h : Derives Γ (formulaCode w F z d)) :
      Derives Δ1 (formulaCode (ρ w) (ρ F) (ρ z) (ρ d)) :=
    of_eq (formulaCode_rename _ _ _ _ ρ) (carry h)
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hz2 := of_eq (empty_rename _ ρ) (carry hz)
  have hBot2 := of_eq (formulaCode_rename _ _ _ _ s) (move hBot1)
  have pBot := falsum_at_guarded_instance hZ2 (ρ w) (ρ z) (ρ d) (ρ c) (ρ t)
    (ρ W) (ρ (point 1)) (ρ (point 2)) (ρ (x 3)) (ρ (x 0)) (ρ (u 8)) (ρ (u 5))
    (ρ (u 6)) (s R) (ρ Bot) H0 H1 H hw2 hz2 (type hW) (type hM) (type hO) (type hF) (type hEt) hBot2
    (of_eq (formulaCode_rename _ _ _ _ s) (move hRT)) hAnd0 hAnd1 hAnd
    (of_eq (binaryCode_rename 0 _ _ _ _ ρ) (carry hMid))
    (of_eq (binaryCode_rename 0 _ _ _ _ ρ) (carry hBody))
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename _ _ _ _ _ _ _ ρ) (carry hInst))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 10 _ _ _ ρ) (carry (.conjR hQuant)))
    (of_eq (binaryCode_rename 2 _ _ _ _ s) (move hReject1))
    (of_eq (implication_rename test _ _ _ _ _ s) (move pR))
  have pLocal := InternalProofCurry.from_implication hZ2 test (ρ w) (ρ z) (ρ d) H1 (ρ (x 3)) H (ρ Bot)
    hw2 hz2 (.conjR hAnd1) (type hF) hBot2 (.conjL hAnd) pBot
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (counterexampleRejection_rename _ _ _ _ _ _ _ _ ρ).symm ?_
  apply HornBinderRules.intro_many 2 _ (SetLanguage.args2 H0 H1)
  exact of_eq (by simp only [counterexampleRejectionAt_rename, assign_old, assign_slot]; rfl)
    (show Derives Δ1 (counterexampleRejectionAt (ρ w) (ρ z) (ρ d) (ρ W) (ρ (point 1))
      (ρ (point 2)) (ρ (x 3)) (ρ Bot) H0 H1) from .conjI hAnd0 (.conjI hAnd1 pLocal))

private def counterexampleRejectionInput {m}
    (w z a A f j N b c d t L S M O G W Reject Bot : Fin m)
    (images : Fin 10 → Fin m) (point : Fin 4 → Fin m) (v : Fin 5 → Fin m)
    (u : Fin 9 → Fin m) (x : Fin 4 → Fin m) : Formula m :=
  (counterexampleAt w z a A f j N b c d t L S M O images point v u x).conj
    ((SyntaxWeakenFreeSyntax.weakened w z b d G W).conj
      ((SyntaxAtomSyntax.zeroScalar w Bot).conj
        ((binaryCode 2 w (v 4) Bot Reject).conj (implication test w z b G Reject))))

/-- Native ZF replays the outer counterexample rejection to a local
rejection at the same member and order guard queries. -/
theorem counterexample_rejection_kernel_certificate {m}
    (w z a A f j N b c d t L S M O G W Reject Bot : Fin m)
    (images : Fin 10 → Fin m) (point : Fin 4 → Fin m) (v : Fin 5 → Fin m)
    (u : Fin 9 → Fin m) (x : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((counterexampleRejectionInput w z a A f j N b c d t L S M O G W Reject Bot
        images point v u x).imp (counterexampleRejection w z d W (point 1) (point 2) (x 3) Bot)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := counterexampleRejectionInput w z a A f j N b c d t L S M O G W Reject Bot images point v u x
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h : Derives Γ Input := .hyp (Or.inl rfl)
  have hRest := Derives.conjR h
  have hCodes := Derives.conjR hRest
  have hRejection := Derives.conjR hCodes
  exact reject_opened_counterexample (ZFContext.add (ZFContext.source_ZF m) Input)
    w z a A f j N b c d t L S M O G W Reject Bot images point v u x
    (.conjL h) (.conjL hRest) (.conjL hCodes) (.conjL hRejection) (.conjR hRejection)

private theorem negative_from_selected_density_opening {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S G body Parent Bot DL DS E EB TailMid OldE D q q' Reject : Fin m)
    (images posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m)
    (density : Fin 7 → Fin m)
    (hInput : Derives Γ (ForcingFreshParentOpening.input w z a f A b c d t L S N body Parent))
    (hImages : Derives Γ (ForcingWeakenedImages.data w a f z b d L S images))
    (hNegCode : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hPos : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z A f B b c d t DL DS
      E EB OldE posImages posOpen))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (posOpen 7) (posImages 9) B f z d
      (density 4) (density 5) (density 6) TailMid (posOpen 8) posOut))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hOldPrefix : Derives Γ (StructuralListSyntax.consCode w q L DL))
    (hRenamedQ : Derives Γ (SyntaxRenameTermSyntax.renamed w (posImages 2) (posImages 3) z b z d q q'))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (posImages 9) j q' (images 9)))
    (hG : Derives Γ (formulaCode w G z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hReject : Derives Γ (binaryCode 2 w OldE Bot Reject))
    (pReject : Derives Γ (implication test w z b G Reject)) :
    Derives Γ (implication test w z b G Parent) := by
  let out := implication test w z b G Parent
  have hw := Derives.conjL hInput
  have hA := Derives.conjL (.conjR (.conjR hInput))
  have hd := Derives.conjL (.conjR (.conjR (.conjR (.conjR hInput))))
  have hWeak := SyntaxWeakenFreeOutput.exists_output hZ w z b d G hw (.conjI hG hd)
  refine eliminate_objects hZ 1 (fun r y => SyntaxWeakenFreeSyntax.weakened (r w) (r z) (r b) (r d) (r G) (y 0))
    hWeak out ?_
  intro l Δ r y hZ1 lift hW
  have hOpen := ForcingFreshParentOpening.produce_at_images hZ1 (r w) (r z) (r a) (r f) (r A) (r b)
    (r c) (r d) (r t) (r L) (r S) (r N) (r body) (r Parent) (r ∘ images)
    (of_eq (ForcingFreshParentOpening.input_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hInput))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images r) (lift hImages))
  refine eliminate_objects hZ1 9 (fun s u => let e := s ∘ r
    ForcingFreshParentOpening.data (e w) (e z) (e a) (e f) (e A) (e b) (e c) (e d) (e t)
      (e L) (e S) (e N) (e body) (e Parent) (e ∘ images) u) hOpen (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hOpening
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_negative_opened_queries hZ2 Reln (e w) (e z) (e a) (e A) (e f) (e j)
    (e N) (e C) (e b) (e c) (e d) (e t) (e L) (e S) (e body) (e Parent) (e ∘ images) u hOpening
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ e) (carry hNegCode)) (out.rename e) ?_
  intro l2 Δ2 v cv sv queries F Bot' hZ3 move2 hRecord hGuards hOperand
  let ρ := v ∘ e
  have lift2 {P : Formula m} (h : Derives Γ P) : Derives Δ2 (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P e v) (move2 (carry h))
  have hw2 := of_eq (omega_rename w ρ) (lift2 hw)
  have hRawBot : Derives Δ2 (SyntaxAtomSyntax.zeroScalar (ρ w) (sv 0)) :=
    .conjL (.conjL (.conjL (.conjR (.conjR hRecord))))
  have hBotOutput := SyntaxMixedFormulaNullary.unique hZ3 false (ρ w) (v (u 7)) (ρ (images 9))
    (ρ A) (ρ f) (ρ z) (ρ d) (sv 0) Bot' hw2 hRawBot (.conjR (.conjR hOperand))
  have hBotEqual := SyntaxConstructors.unique hZ3 0 0 (ρ w) Fin.elim0 (sv 0) (ρ Bot) hw2 hRawBot
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename w Bot ρ) (lift2 hBot))
  have eq := eq_trans hBotOutput hBotEqual
  have hOperandAtBot : Derives Δ2 (ForcingFormulaDiagram.binaryData 2 (ρ w) (v (u 7)) (ρ (images 9))
      (ρ A) (ρ f) (ρ z) (ρ d) (cv 2) (sv 0) (queries 3) F (ρ Bot)) :=
    .conjI (SyntaxRenameLogicalSubst.binary_y 2 (ρ w) F Bot' (queries 3) (ρ Bot) eq (.conjL hOperand))
      (.conjI (.conjL (.conjR hOperand)) (SyntaxMixedFormulaJudgmentSubst.subst_q (ρ w) (v (u 7))
        (ρ (images 9)) (ρ A) (ρ f) (ρ z) (ρ d) (sv 0) Bot' (ρ Bot) eq (.conjR (.conjR hOperand))))
  have hW2 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ (v ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s v) (move2 (move hW)))
  refine of_eq (SourceAlgebra.rename_comp out e v).symm ?_
  exact of_eq (implication_rename test _ _ _ _ _ ρ).symm
    (negative_from_paired_density_openings hZ3 Reln (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ j) (ρ i)
      (ρ N) (ρ C) (ρ b) (ρ c) (ρ d) (ρ t) (ρ L) (ρ S) (ρ G) (v (s (y 0))) (ρ body) (ρ Parent) F (ρ Bot)
      (ρ DL) (ρ DS) (ρ E) (ρ EB) (ρ TailMid) (ρ OldE) (ρ D) (ρ q) (ρ q') (ρ Reject)
      (ρ ∘ images) (v ∘ u) cv sv queries (ρ ∘ posImages) (ρ ∘ posOpen) (ρ ∘ posOut) (ρ ∘ density)
      (of_eq (successor_rename _ _ ρ) (lift2 hA))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 hf))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 hi)) hRecord hGuards hOperandAtBot
      (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ ρ) (lift2 hDensity))
      (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _
        posImages posOpen ρ) (lift2 hPos))
      (of_eq (ForcingRawModalBody.nestedData_rename 0 _ _ _ _ _ _ _ _ _ _ _ _ posOut ρ) (lift2 hFields))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (lift2 hq))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (lift2 hOldPrefix))
      (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ ρ) (lift2 hRenamedQ))
      (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (lift2 hSelected))
      hW2 (of_eq (binaryCode_rename _ _ _ _ _ ρ) (lift2 hReject))
      (of_eq (implication_rename test _ _ _ _ _ ρ) (lift2 pReject)))

/-- Open the actual rejected density existential at its fresh condition and
use that same condition in the original negative compiler. The selected
condition is updated using the old query's actual replacement. -/
theorem negative_from_rejected_density_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (w z a A B f j i N C b c L S G Parent Bot DL DS OldE D q Reject : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hc : Derives Γ (successor c z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hNegQuery : Derives Γ (substituted w L S a f z b N Parent))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hShell : Derives Γ (ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes))
    (hTailQuery : Derives Γ (substituted w DL DS A f z b (nodes 2) OldE))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z b L))
    (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hOldPrefix : Derives Γ (StructuralListSyntax.consCode w q L DL))
    (hUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b DS j q S))
    (hG : Derives Γ (formulaCode w G z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hReject : Derives Γ (binaryCode 2 w OldE Bot Reject))
    (pReject : Derives Γ (implication test w z b G Reject)) :
    Derives Γ (implication test w z b G Parent) := by
  let out := implication test w z b G Parent
  have hBody := ForcingNegCode.body_output Reln w a A f j C N hNeg
  refine eliminate_objects hZ 1 (fun r x => (SyntaxLogicalSyntax.singleCode 9 (r w) (x 0) (r N)).conj
    (formulaCode (r w) (x 0) (r A) (r f))) hBody out ?_
  intro l Δ r x hZ1 lift hBodyData
  refine ForcingDensityInstantiation.with_fresh_witness_records hZ1
    (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r c) (r DL) (r DS) (r D) (r OldE)
    (r (density 2)) (r (density 3)) (r (density 4)) (r (density 5)) (r (density 6)) (r ∘ nodes)
    (of_eq (omega_rename w r) (lift hw)) (of_eq (empty_rename z r) (lift hz))
    (of_eq (successor_rename B A r) (lift hB)) (of_eq (successor_rename c z r) (lift hc))
    (of_eq (ForcingDensityCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ nodes r) (lift hShell))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hTailQuery)) (out.rename r) ?_
  intro l1 Δ1 s d t posImages posOpen posOut hZ2 move hd hFresh ht hPos hFields
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hInput : Derives Δ1 (ForcingFreshParentOpening.input (e w) (e z) (e a) (e f) (e A)
      (e b) (e c) d t (e L) (e S) (e N) (s (x 0)) (e Parent)) :=
    .conjI (of_eq (omega_rename w e) (carry hw))
      (.conjI (of_eq (empty_rename z e) (carry hz))
        (.conjI (of_eq (successor_rename A a e) (carry hA))
          (.conjI (of_eq (successor_rename c z e) (carry hc)) (.conjI hd (.conjI hFresh (.conjI ht
            (.conjI (of_eq (SyntaxLogicalSyntax.singleCode_rename 9 _ _ _ s) (move (.conjL hBodyData)))
              (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hNegQuery)))))))))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine ForcingWeakenedOverwrite.with_rebased_update hZ2 (e w) (e a) (e A) (e f) (e z) (e b)
    d (e DL) (e DS) (e L) (e j) (e q) (e S) posImages (.conjL (.conjR hPos))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hL))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hq))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hUpdate)) (out.rename e) ?_
  intro l2 Δ2 v q' images hZ3 move2 hRenamed hSelected hImages
  let ρ := v ∘ e
  have lift2 {P : Formula m} (h : Derives Γ P) : Derives Δ2 (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P e v) (move2 (carry h))
  refine of_eq (SourceAlgebra.rename_comp out e v).symm ?_
  exact of_eq (implication_rename test _ _ _ _ _ ρ).symm
    (negative_from_selected_density_opening hZ3 Reln (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f)
      (ρ j) (ρ i) (ρ N) (ρ C) (ρ b) (ρ c) (v d) (v t) (ρ L) (ρ S) (ρ G) (v (s (x 0))) (ρ Parent) (ρ Bot)
      (ρ DL) (ρ DS) (ρ (nodes 2)) (ρ (nodes 1)) (ρ (nodes 0)) (ρ OldE) (ρ D) (ρ q) q' (ρ Reject)
      images (v ∘ posImages) (v ∘ posOpen) (v ∘ posOut) (ρ ∘ density)
      (of_eq (ForcingFreshParentOpening.input_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ v) (move2 hInput)) hImages
      (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (lift2 hNeg))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 hf))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 hi))
      (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ ρ) (lift2 hDensity))
      (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _
        posImages posOpen v) (move2 hPos))
      (of_eq (ForcingRawModalBody.nestedData_rename 0 _ _ _ _ _ _ _ _ _ _ _ _ posOut v) (move2 hFields))
      (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (lift2 hq))
      (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (lift2 hOldPrefix)) hRenamed hSelected
      (of_eq (formulaCode_rename _ _ _ _ ρ) (lift2 hG))
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (lift2 hBot))
      (of_eq (binaryCode_rename _ _ _ _ _ ρ) (lift2 hReject))
      (of_eq (implication_rename test _ _ _ _ _ ρ) (lift2 pReject)))


/-- At the same opened q, the rejected density tail gives the very negative
forcing conjunct that the outer rejection rejects. Compose the two original
proof trees under the common local background to obtain falsum. -/
private theorem counterexample_rejections_contradict {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S M O D W Bot H0 H1 H Base Current Selected DL TailReject : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m)
    (hRecord : Derives Γ (counterexampleAt w z a A f j N b c d t L S M O images point v u x))
    (hLocal : Derives Γ (counterexampleRejectionAt w z d W (point 1) (point 2) (x 3) Bot H0 H1))
    (hB : Derives Γ (successor B A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hShell : Derives Γ (ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes))
    (hTail : Derives Γ (substituted w DL (images 9) A f z d (nodes 2) (point 3)))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t (images 8) DL))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Current (images 9)))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (images 9) j t Selected))
    (hH : Derives Γ (formulaCode w H z d))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hTailReject : Derives Γ (binaryCode 2 w (point 3) Bot TailReject))
    (pH1 : Derives Γ (implication test w z d H H1))
    (pTailReject : Derives Γ (implication test w z d H TailReject)) :
    Derives Γ (implication test w z d H Bot) := by
  have hOpen := Derives.conjL (.conjR hRecord)
  have hFields := Derives.conjL (.conjR (.conjR hRecord))
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hA := Derives.conjL (.conjR (.conjR hInput))
  have hc := Derives.conjL (.conjR (.conjR (.conjR hInput)))
  have hScope := Derives.conjR (.conjR (.conjR (.conjR (.conjR hInput))))
  have ht := Derives.conjL (.conjR hScope)
  have h6 := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen)))))
  have hTyped := SyntaxMixedFormulaOutput.input_of_substituted hZ w (images 8) (images 9) a f z d
    (v 3) (u 6) hw (.conjL h6)
  have hBound := Derives.conjL (.conjR hTyped)
  have hFree := ForcingReflexiveImages.target_type w f z d (images 9) j t Selected hSelected
  have hDirectUpdate := ForcingReflexiveImages.replacement_after_replacement hZ w f z d Base j Current
    (images 9) t Selected hw hBase ht hCurrent hSelected
  have hN := ForcingNegCode.compiled_type Reln w a A f j C N hNeg
  have hDirect := ForcingRawNegTail.query_after_selected_replacement hZ w z a A f d
    (images 8) (u 7) (images 9) Base j t Current Selected N (v 0) (x 3) hw hz ht
    (.conjL (.conjR h6)) hCurrent hDirectUpdate hN (.conjL (.conjL hRecord))
    (.conjR (.conjR (.conjR hFields))) (.conjI hBound hFree)
  have pNegative := negative_from_rejected_density_runtime hZ Reln w z a A B f j i N C d c
    (images 8) Selected H (x 3) Bot DL (images 9) (point 3) D t TailReject density nodes
    hw hz hA hB hc hf hj hi hNeg hDirect hDensity hShell hTail hBound ht hPrefix hSelected hH hBot hTailReject pTailReject
  have hNegT := SyntaxMixedFormulaJudgment.target_type w (images 8) Selected a f z d N (x 3) hDirect
  have hH1 := Derives.conjR (.conjL (.conjR hLocal))
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z d Bot hw hBot))
    (.conjR (FormulaCodeProperties.guards w H z d hH))
  let out := implication test w z d H Bot
  refine eliminate_objects hZ 1 (fun r y => (binaryCode 2 (r w) (r (x 3)) (r Bot) (y 0)).conj
    (implication test (r w) (r z) (r d) (r H1) (y 0))) (.conjR (.conjR hLocal)) out ?_
  intro l Δ r y hZ1 lift hRejection
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have htH := of_eq (formulaCode_rename _ _ _ _ r) (lift hH)
  have htN := of_eq (formulaCode_rename _ _ _ _ r) (lift hNegT)
  have htB := of_eq (formulaCode_rename _ _ _ _ r) (lift hBotT)
  have htR := Derives.impE
    (.conjR (FormulaCodeKnownLogical.binary2_iff hZ1 (r w) (r z) (r d) (r (x 3)) (r Bot) (y 0) hw1 (.conjL hRejection)))
    (.conjI (.conjR (FormulaCodeProperties.guards (r w) (r H) (r z) (r d) htH)) (.conjI htN htB))
  have pReject := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) (r H) (r H1) (y 0)
    hw1 hz1 htH (of_eq (formulaCode_rename _ _ _ _ r) (lift hH1)) htR
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pH1)) (.conjR hRejection)
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (ForcingDensityGuards.apply_under_background hZ1 (r w) (r z) (r d) (r H) (r (x 3)) (r Bot) (y 0)
      hw1 hz1 htH htN htB (.conjL hRejection)
      (of_eq (implication_rename test _ _ _ _ _ r) (lift pNegative)) pReject)


private def counterexampleDoubleNegation {m} (w z d H1 Tail Bot : Fin m) : Formula m :=
  .ex ((binaryCode 2 w.castSucc Tail.castSucc Bot.castSucc (Fin.last m)).conj
    (InternalProofCurry.result test w.castSucc z.castSucc d.castSucc H1.castSucc (Fin.last m) Bot.castSucc))

private theorem counterexampleDoubleNegation_rename {m l}
    (w z d H1 Tail Bot : Fin m) (r : Fin m → Fin l) :
    (counterexampleDoubleNegation w z d H1 Tail Bot).rename r =
      counterexampleDoubleNegation (r w) (r z) (r d) (r H1) (r Tail) (r Bot) := by
  simp only [counterexampleDoubleNegation, Formula.rename, Formula.liftRen, Fin.lastCases_castSucc,
    Fin.lastCases_last, binaryCode_rename, InternalProofCurry.result_rename]

/-- Discharge rejection of the actual density tail at q. The proof of its
double negation is generated under the original guarded background. -/
theorem double_negation_of_counterexample_tail {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S M O D W Bot H0 H1 Base Current Selected DL : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m)
    (hRecord : Derives Γ (counterexampleAt w z a A f j N b c d t L S M O images point v u x))
    (hLocal : Derives Γ (counterexampleRejectionAt w z d W (point 1) (point 2) (x 3) Bot H0 H1))
    (hB : Derives Γ (successor B A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hShell : Derives Γ (ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes))
    (hTail : Derives Γ (substituted w DL (images 9) A f z d (nodes 2) (point 3)))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t (images 8) DL))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Current (images 9)))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (images 9) j t Selected))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot)) :
    Derives Γ (counterexampleDoubleNegation w z d H1 (point 3) Bot) := by
  have hInput := Derives.conjL (.conjL (.conjR hRecord))
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hH1 := Derives.conjR (.conjL (.conjR hLocal))
  have ht := SyntaxMixedFormulaJudgment.target_type w DL (images 9) A f z d (nodes 2) (point 3) hTail
  have hCtx := Derives.conjR (FormulaCodeProperties.guards w (point 3) z d ht)
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z d Bot hw hBot)) hCtx
  have he := FormulaCodeConstruct.exists_of_fiber 2 7 w (SyntaxAtomSyntax.two (point 3) Bot) z d
    (FormulaCodeConstructors.binary2 hZ w z d (point 3) Bot hw (.conjI hCtx (.conjI ht hBotT)))
  let out := counterexampleDoubleNegation w z d H1 (point 3) Bot
  refine eliminate_objects hZ 1 (fun r y => (Formula.mem (y 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 7 (r w) (SyntaxAtomSyntax.two (r (point 3)) (r Bot)) (y 0) (r z) (r d)))
    he out ?_
  intro l Δ r y hZ1 lift hy
  refine with_coded_binary hZ1 false (r w) (r z) (r d) (r H1) (y 0)
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hH1))
    (.conjR (.conjR hy)) (out.rename r) ?_
  intro l1 Δ1 s H hZ2 move hAnd hH
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hz2 := of_eq (empty_rename _ ρ) (carry hz)
  have hH1' := of_eq (formulaCode_rename _ _ _ _ ρ) (carry hH1)
  have hR := of_eq (formulaCode_rename _ _ _ _ s) (move (.conjR (.conjR hy)))
  have hRc := of_eq (binaryCode_rename 2 (r w) (r (point 3)) (r Bot) (y 0) s) (move (.conjL (.conjR hy)))
  have pH1 := ForcingRelationGuardProof.project hZ2 test false (ρ w) (ρ z) (ρ d)
    (ρ H1) (s (y 0)) H hw2 hz2 hH1' hR hH hAnd
  have pR := ForcingRelationGuardProof.project hZ2 test true (ρ w) (ρ z) (ρ d)
    (ρ H1) (s (y 0)) H hw2 hz2 hH1' hR hH hAnd
  have pBot := counterexample_rejections_contradict hZ2 Reln (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f)
    (ρ j) (ρ i) (ρ N) (ρ C) (ρ b) (ρ c) (ρ d) (ρ t) (ρ L) (ρ S) (ρ M) (ρ O) (ρ D) (ρ W) (ρ Bot)
    (ρ H0) (ρ H1) H (ρ Base) (ρ Current) (ρ Selected) (ρ DL) (s (y 0))
    (ρ ∘ density) (ρ ∘ nodes) (ρ ∘ images) (ρ ∘ point) (ρ ∘ v) (ρ ∘ u) (ρ ∘ x)
    (of_eq (counterexampleAt_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ images point v u x ρ) (carry hRecord))
    (of_eq (counterexampleRejectionAt_rename _ _ _ _ _ _ _ _ _ _ ρ) (carry hLocal))
    (of_eq (successor_rename _ _ ρ) (carry hB))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hi))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (carry hNeg))
    (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ ρ) (carry hDensity))
    (of_eq (ForcingDensityCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ nodes ρ) (carry hShell))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry hTail))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (carry hPrefix))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry hCurrent))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (carry hBase))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry hSelected)) hH
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot)) hRc pH1 pR
  have pDouble := InternalProofCurry.from_implication hZ2 test (ρ w) (ρ z) (ρ d) (ρ H1) (s (y 0)) H (ρ Bot)
    hw2 hz2 hH1' hR (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hBotT)) hAnd pBot
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (counterexampleDoubleNegation_rename _ _ _ _ _ _ ρ).symm ?_
  apply Derives.exI (s (y 0))
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, binaryCode_rename, InternalProofCurry.result_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl) (.conjI hRc pDouble)

private def counterexampleDoubleNegationInput {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S M O D W Bot H0 H1 Base Current Selected DL : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m) : Formula m :=
    (counterexampleAt w z a A f j N b c d t L S M O images point v u x).conj
    ((counterexampleRejectionAt w z d W (point 1) (point 2) (x 3) Bot H0 H1).conj
    ((successor B A).conj
    ((SyntaxNumeralSyntax.numeral (k+2) f).conj
    ((SyntaxNumeralSyntax.numeral (k+1) j).conj
    ((SyntaxNumeralSyntax.numeral k i).conj
    ((ForcingNegCode.compiled Reln w a A f j C N).conj
    ((ForcingDensityCode.data Reln w a A B f j C D density).conj
    ((ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes).conj
    ((substituted w DL (images 9) A f z d (nodes 2) (point 3)).conj
    ((StructuralListSyntax.consCode w t (images 8) DL).conj
    ((ForcingReflexiveImages.replacement w f z d Base j Current (images 9)).conj
    ((SyntaxMixedImageCodeSyntax.termList w f z d Base).conj
    ((ForcingReflexiveImages.replacement w f z d (images 9) j t Selected).conj
    (SyntaxAtomSyntax.zeroScalar w Bot))))))))))))))

/-- Native ZF builds the original local Root proof of double negation for the
actual density tail at the opened outer condition. -/
theorem counterexample_double_negation_kernel_certificate {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S M O D W Bot H0 H1 Base Current Selected DL : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((counterexampleDoubleNegationInput Reln
        w z a A B f j i N C b c d t L S M O D W Bot H0 H1 Base Current Selected DL density nodes images point v u x).imp
        (counterexampleDoubleNegation w z d H1 (point 3) Bot)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := counterexampleDoubleNegationInput Reln
        w z a A B f j i N C b c d t L S M O D W Bot H0 H1 Base Current Selected DL density nodes images point v u x
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  exact double_negation_of_counterexample_tail (ZFContext.add (ZFContext.source_ZF m) Input) Reln
        w z a A B f j i N C b c d t L S M O D W Bot H0 H1 Base Current Selected DL density nodes images point v u x
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) h14


section ClassicalDensity
open HornExprSyntax
open YesMetaZFC.Automation
open ObjectTreeTemplate (Template)

private def atomTemplate : Template 2 := .hole 1
private def negTemplate : Template 2 := .unary 4 atomTemplate
private def botTemplate : Template 2 := .leaf 0

private theorem binary_template_graph {m} {Γ : Context m} (P Q : Template 2)
    (w X Y I : Fin m) (env : Fin 2 → Fin m)
    (hX : Derives Γ (graph P.expr w env X)) (hY : Derives Γ (graph Q.expr w env Y))
    (hI : Derives Γ (binaryCode 2 w X Y I)) :
    Derives Γ (graph (Template.binary 7 P Q).expr w env I) := by
  let es : Fin 2 → ObjectHorn.Expr 2 := Fin.cases P.expr (fun _ => Q.expr)
  change Derives Γ (graph (ObjectHorn.Expr.node (.literal 7) (List.ofFn es)) w env I)
  exact HornExprForest.constructor_graph 2 7 es w I env (SyntaxAtomSyntax.two X Y)
    (fun i => Fin.cases hX (fun j => Fin.cases hY (fun e => Fin.elim0 e) j) i) hI

-- Only the original unary propositional axioms are used here. The single
-- hole can be any actual internal formula code in the current scope.
private theorem unary_axiom_implication {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (tag : Nat) (P Q : Template 2)
    (hAdmissible : InternalProofTemplates.admissible (.binary 7 P Q))
    (hActual : ObjectLogicalAxiom.prop tag 1 (Template.binary 7 P Q).expr ∈ ObjectLogicalAxiom.shapes)
    (hNoScope : 0 ∉ (Template.binary 7 P Q).expr.variables)
    (w z b A L R : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (formulaCode w A z b))
    (hL : Derives Γ (formulaCode w L z b)) (hR : Derives Γ (formulaCode w R z b))
    (gL : Derives Γ (graph P.expr w (SetLanguage.args2 b A) L))
    (gR : Derives Γ (graph Q.expr w (SetLanguage.args2 b A) R)) :
    Derives Γ (implication test w z b L R) := by
  refine with_coded_binary hZ true w z b L R hw hL hR _ ?_
  intro l Δ r I hZ1 lift hI _
  let env := SetLanguage.args2 (r b) (r A)
  have hA1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hA)
  have guards := FormulaCodeProperties.guards (r w) (r A) (r z) (r b) hA1
  have hn : Derives Δ (environmentNat 2 (r w) env) :=
    .conjI (.conjR (.conjR guards)) (.conjI (.conjL guards) HornRuleSyntax.truth_proved)
  have hTypes : Derives Δ (LogicalStaticQueries.types 1 false (r w) (r z) env) :=
    .conjI hA1 HornRuleSyntax.truth_proved
  have hs : ∀ i, i ∈ (Template.binary 7 P Q).expr.variables →
      Derives Δ (formulaCode (r w) (env i) (r z) (env 0)) := by
    intro i
    exact Fin.cases (fun h => False.elim (hNoScope h)) (fun j => Fin.cases (fun _ => hA1) (fun e => Fin.elim0 e) j) i
  have gL1 : Derives Δ (graph P.expr (r w) env (r L)) :=
    of_eq (by simp only [graph_rename, ProjectionTraceSyntax.args2_map, env]) (lift gL)
  have gR1 : Derives Δ (graph Q.expr (r w) env (r R)) :=
    of_eq (by simp only [graph_rename, ProjectionTraceSyntax.args2_map, env]) (lift gR)
  have hp := InternalProofTemplates.template_axiom hZ1 test tag (.binary 7 P Q) hAdmissible hActual
    (r w) (r z) I env (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (.conjR guards) hn hTypes hs (binary_template_graph P Q (r w) (r L) (r R) I env gL1 gR1 hI)
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  apply Derives.exI I
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
    SyntaxAtomSyntax.two_map, InternalProofConjunction.proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl)
    (.conjI hI hp : Derives Δ ((binaryCode 2 (r w) (r L) (r R) I).conj
      (InternalProofConjunction.proved test (r w) (r z) (r b) I)))

private theorem classical_axiom_at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A N NA : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (formulaCode w A z b)) (hNA : Derives Γ (formulaCode w NA z b))
    (hNeg : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w A N))
    (hNAc : Derives Γ (binaryCode 2 w N A NA)) :
    Derives Γ (implication test w z b NA A) := by
  let env := SetLanguage.args2 b A
  have gA : Derives Γ (graph atomTemplate.expr w env A) :=
    .conjI (.conjL (FormulaCodeProperties.guards w A z b hA)) (.eqRefl A)
  have gN : Derives Γ (graph negTemplate.expr w env N) :=
    HornExprForest.constructor_graph 1 4 (fun _ => atomTemplate.expr) w N env (fun _ => A) (fun _ => gA) hNeg
  exact unary_axiom_implication hZ 4 (.binary 7 negTemplate atomTemplate) atomTemplate
    (by simp [InternalProofTemplates.admissible, atomTemplate, negTemplate])
    (by change ObjectLogicalAxiom.rule4 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]) (by decide) w z b A NA A hw hz hA hNA hA
    (binary_template_graph negTemplate atomTemplate w N A NA env gN gA hNAc) gA

private theorem double_negation_at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A Bot Reject Double N NB : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hN : Derives Γ (formulaCode w N z b)) (hNB : Derives Γ (formulaCode w NB z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hNeg : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w A N))
    (hNBc : Derives Γ (binaryCode 2 w N Bot NB))
    (hRc : Derives Γ (binaryCode 2 w A Bot Reject))
    (hDc : Derives Γ (binaryCode 2 w Reject Bot Double))
    (pDouble : Derives Γ (implication test w z b G Double)) :
    Derives Γ (implication test w z b G A) := by
  let env := SetLanguage.args2 b A
  have guards := FormulaCodeProperties.guards w A z b hA
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot)) (.conjR guards)
  have hR := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b A Bot Reject hw hRc))
    (.conjI (.conjR guards) (.conjI hA hBotT))
  have hD := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b Reject Bot Double hw hDc))
    (.conjI (.conjR guards) (.conjI hR hBotT))
  have gA : Derives Γ (graph atomTemplate.expr w env A) := .conjI (.conjL guards) (.eqRefl A)
  have gN : Derives Γ (graph negTemplate.expr w env N) :=
    HornExprForest.constructor_graph 1 4 (fun _ => atomTemplate.expr) w N env (fun _ => A) (fun _ => gA) hNeg
  have gBot : Derives Γ (graph botTemplate.expr w env Bot) :=
    HornExprForest.constructor_graph 0 0 Fin.elim0 w Bot env Fin.elim0 (fun i => Fin.elim0 i) hBot
  have pBotA := unary_axiom_implication hZ 8 botTemplate atomTemplate
    (by simp [InternalProofTemplates.admissible, atomTemplate, botTemplate])
    (by change ObjectLogicalAxiom.rule8 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]) (by decide) w z b A Bot A hw hz hA hBotT hA gBot gA
  have pANB := unary_axiom_implication hZ 10 atomTemplate (.binary 7 negTemplate botTemplate)
    (by simp [InternalProofTemplates.admissible, atomTemplate, negTemplate, botTemplate])
    (by change ObjectLogicalAxiom.rule10 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]) (by decide) w z b A A NB hw hz hA hA hNB gA
    (binary_template_graph negTemplate botTemplate w N Bot NB env gN gBot hNBc)
  -- Exchange the two hypotheses of rule 10 by projecting from N AND A.
  have pNR : Derives Γ (implication test w z b N Reject) := by
    refine with_coded_binary hZ false w z b N A hw hN hA _ ?_
    intro l Δ r C hZ1 lift hC hCt
    have hw1 := of_eq (omega_rename _ r) (lift hw)
    have hz1 := of_eq (empty_rename _ r) (lift hz)
    have typed {F : Fin m} (h : Derives Γ (formulaCode w F z b)) :
        Derives Δ (formulaCode (r w) (r F) (r z) (r b)) :=
      of_eq (formulaCode_rename _ _ _ _ r) (lift h)
    have pN := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r b)
      (r N) (r A) C hw1 hz1 (typed hN) (typed hA) hCt hC
    have pA := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r b)
      (r N) (r A) C hw1 hz1 (typed hN) (typed hA) hCt hC
    have pNB := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) C (r A) (r NB)
      hw1 hz1 hCt (typed hA) (typed hNB) pA (of_eq (implication_rename test _ _ _ _ _ r) (lift pANB))
    have pBot := ForcingDensityGuards.apply_under_background hZ1 (r w) (r z) (r b) C (r N) (r Bot) (r NB)
      hw1 hz1 hCt (typed hN) (typed hBotT) (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hNBc)) pN pNB
    exact of_eq (implication_rename test _ _ _ _ _ r).symm
      (curry_into hZ1 (r w) (r z) (r b) (r N) (r A) C (r Bot) (r Reject) hw1 hz1
        (typed hN) (typed hA) (typed hBotT) hC (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hRc)) pBot)
  refine with_coded_binary hZ false w z b G N hw hG hN _ ?_
  intro l Δ r H hZ1 lift hH hHt
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have typed {F : Fin m} (h : Derives Γ (formulaCode w F z b)) :
      Derives Δ (formulaCode (r w) (r F) (r z) (r b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have pG := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r b)
    (r G) (r N) H hw1 hz1 (typed hG) (typed hN) hHt hH
  have pN := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r b)
    (r G) (r N) H hw1 hz1 (typed hG) (typed hN) hHt hH
  have pDH := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) H (r G) (r Double)
    hw1 hz1 hHt (typed hG) (typed hD) pG (of_eq (implication_rename test _ _ _ _ _ r) (lift pDouble))
  have pRH := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) H (r N) (r Reject)
    hw1 hz1 hHt (typed hN) (typed hR) pN (of_eq (implication_rename test _ _ _ _ _ r) (lift pNR))
  have pBH := ForcingDensityGuards.apply_under_background hZ1 (r w) (r z) (r b) H (r Reject) (r Bot) (r Double)
    hw1 hz1 hHt (typed hR) (typed hBotT) (of_eq (binaryCode_rename 2 _ _ _ _ r) (lift hDc)) pRH pDH
  have pAH := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) H (r Bot) (r A)
    hw1 hz1 hHt (typed hBotT) (typed hA) pBH (of_eq (implication_rename test _ _ _ _ _ r) (lift pBotA))
  have pCurry := InternalProofCurry.from_implication hZ1 test (r w) (r z) (r b) (r G) (r N) H (r A)
    hw1 hz1 (typed hG) (typed hN) (typed hA) hH pAH
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  refine eliminate_objects hZ1 1 (fun s y => (binaryCode 2 (s (r w)) (s (r N)) (s (r A)) (y 0)).conj
    (implication test (s (r w)) (s (r z)) (s (r b)) (s (r G)) (y 0))) pCurry _ ?_
  intro l1 Δ1 s y hZ2 move hy
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hA2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hA)
  have hN2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hN)
  have hNA := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ2 (e w) (e z) (e b)
    (e N) (e A) (y 0) hw2 (.conjL hy)))
    (.conjI (.conjR (FormulaCodeProperties.guards (e w) (e A) (e z) (e b) hA2)) (.conjI hN2 hA2))
  have pClassical := classical_axiom_at_codes hZ2 (e w) (e z) (e b) (e A) (e N) (y 0) hw2 hz2 hA2 hNA
    (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ e) (carry hNeg)) (.conjL hy)
  exact of_eq (implication_rename test _ _ _ _ _ s).symm
    (ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e b) (e G) (y 0) (e A) hw2 hz2
      (of_eq (formulaCode_rename _ _ _ _ e) (carry hG)) hNA hA2 (.conjR hy) pClassical)

-- Actual native negation is generated from the same code A, with original
-- rules 10, 8 and 4 connecting it to the source implication-to-falsum form.
private theorem eliminate_coded_double_negation {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A Bot Reject Double : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hRc : Derives Γ (binaryCode 2 w A Bot Reject))
    (hDc : Derives Γ (binaryCode 2 w Reject Bot Double))
    (pDouble : Derives Γ (implication test w z b G Double)) :
    Derives Γ (implication test w z b G A) := by
  have ctx := Derives.conjR (FormulaCodeProperties.guards w A z b hA)
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot)) ctx
  have he := FormulaCodeConstruct.exists_of_fiber 1 4 w (fun _ => A) z b
    (FormulaCodeConstructors.negation hZ w z b A hw (.conjI ctx hA))
  let out := implication test w z b G A
  refine eliminate_objects hZ 1 (fun r y => (Formula.mem (y 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 1 4 (r w) (fun _ => r A) (y 0) (r z) (r b))) he out ?_
  intro l Δ r y hZ1 lift hy
  refine with_coded_binary hZ1 true (r w) (r z) (r b) (y 0) (r Bot)
    (of_eq (omega_rename _ r) (lift hw)) (.conjR (.conjR hy))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hBotT)) (out.rename r) ?_
  intro l1 Δ1 s NB hZ2 move hNBc hNB
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  exact of_eq (implication_rename test _ _ _ _ _ ρ).symm
    (double_negation_at_codes hZ2 (ρ w) (ρ z) (ρ b) (ρ G) (ρ A) (ρ Bot) (ρ Reject) (ρ Double)
      (s (y 0)) NB (of_eq (omega_rename _ ρ) (carry hw)) (of_eq (empty_rename _ ρ) (carry hz))
      (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hG)) (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hA))
      (of_eq (formulaCode_rename _ _ _ _ s) (move (.conjR (.conjR hy)))) hNB
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move (.conjL (.conjR hy)))) hNBc
      (of_eq (binaryCode_rename 2 _ _ _ _ ρ) (carry hRc)) (of_eq (binaryCode_rename 2 _ _ _ _ ρ) (carry hDc))
      (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pDouble)))


-- Use the original conditional proof tree with an extra actual rejection
-- hypothesis, then remove that hypothesis by the same classical rules.
private theorem by_coded_contradiction {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G A Bot : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hA : Derives Γ (formulaCode w A z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Reject H : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode 2 (r w) (r A) (r Bot) Reject) →
      Derives Δ (formulaCode (r w) H (r z) (r b)) →
      Derives Δ (implication test (r w) (r z) (r b) H (r G)) →
      Derives Δ (implication test (r w) (r z) (r b) H Reject) →
      Derives Δ (implication test (r w) (r z) (r b) H (r Bot))) :
    Derives Γ (implication test w z b G A) := by
  let out := implication test w z b G A
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot))
    (.conjR (FormulaCodeProperties.guards w A z b hA))
  refine with_coded_binary hZ true w z b A Bot hw hA hBotT out ?_
  intro l Δ r R hZ1 lift hR hRt
  refine with_coded_binary hZ1 false (r w) (r z) (r b) (r G) R
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hG)) hRt (out.rename r) ?_
  intro l1 Δ1 s H hZ2 move hH hHt
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hG2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hG)
  have hB2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hBotT)
  have hR2 := of_eq (formulaCode_rename _ _ _ _ s) (move hRt)
  have hRc2 := of_eq (binaryCode_rename 2 _ _ _ _ s) (move hR)
  have pG := ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e b)
    (e G) (s R) H hw2 hz2 hG2 hR2 hHt hH
  have pR := ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e b)
    (e G) (s R) H hw2 hz2 hG2 hR2 hHt hH
  have pBot := use e (s R) H hZ2 carry hRc2 hHt pG pR
  have pC := InternalProofCurry.from_implication hZ2 test (e w) (e z) (e b) (e G) (s R) H (e Bot)
    hw2 hz2 hG2 hR2 hB2 hH pBot
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ e).symm ?_
  refine eliminate_objects hZ2 1 (fun p x => (binaryCode 2 (p (e w)) (p (s R)) (p (e Bot)) (x 0)).conj
    (implication test (p (e w)) (p (e z)) (p (e b)) (p (e G)) (x 0))) pC _ ?_
  intro l2 Δ2 p x hZ3 move2 hx
  let ρ := p ∘ e
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e p) (move2 (carry h))
  exact of_eq (implication_rename test _ _ _ _ _ p).symm
    (eliminate_coded_double_negation hZ3 (ρ w) (ρ z) (ρ b) (ρ G) (ρ A) (ρ Bot) (p (s R)) (x 0)
      (of_eq (omega_rename _ ρ) (carry2 hw)) (of_eq (empty_rename _ ρ) (carry2 hz))
      (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hG)) (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hA))
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry2 hBot))
      (of_eq (binaryCode_rename 2 _ _ _ _ p) (move2 hRc2)) (.conjL hx) (.conjR hx))

end ClassicalDensity


private theorem close_counterexample_density {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b c d t L S D E G W Bot M O H0 H1 : Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (hOpen : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S D (nodes 4) E images p))
    (hPoint : Derives Γ (ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z d
      M O (nodes 2) (nodes 3) (p 8) point))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hAnd0 : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two W (point 1)) H0 z d))
    (hAnd1 : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two H0 (point 2)) H1 z d))
    (hDouble : Derives Γ (counterexampleDoubleNegation w z d H1 (point 3) Bot)) :
    Derives Γ (implication test w z b G E) := by
  let out := implication test w z b G E
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have type {F Q : Fin m} (h : Derives Γ (substituted w (p 7) (images 9) A f z d F Q)) :
      Derives Γ (formulaCode w Q z d) :=
    SyntaxMixedFormulaJudgment.target_type w (p 7) (images 9) A f z d F Q h
  have left := Derives.conjL hPoint
  have right := Derives.conjR hPoint
  have hMember := type (.conjL (.conjR left))
  have hOrder := type (.conjL (.conjR right))
  have hInner := type (.conjR (.conjR left))
  have hTail := type (.conjR (.conjR right))
  refine eliminate_objects hZ 1 (fun r x => (binaryCode 2 (r w) (r (point 3)) (r Bot) (x 0)).conj
    (InternalProofCurry.result test (r w) (r z) (r d) (r H1) (x 0) (r Bot))) hDouble out ?_
  intro l Δ r x hZ1 lift hx
  refine eliminate_objects hZ1 1 (fun s y => (binaryCode 2 (s (r w)) (s (x 0)) (s (r Bot)) (y 0)).conj
    (implication test (s (r w)) (s (r z)) (s (r d)) (s (r H1)) (y 0))) (.conjR hx) (out.rename r) ?_
  intro l1 Δ1 s y hZ2 move hy
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have typed {F : Fin m} (h : Derives Γ (formulaCode w F z d)) :
      Derives Δ1 (formulaCode (ρ w) (ρ F) (ρ z) (ρ d)) :=
    of_eq (formulaCode_rename _ _ _ _ ρ) (carry h)
  have and0 : Derives Δ1 (FormulaCodeConstructSyntax.typedAt 2 5 (ρ w)
      (SyntaxAtomSyntax.two (ρ W) (ρ (point 1))) (ρ H0) (ρ z) (ρ d)) :=
    of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]) (carry hAnd0)
  have and1 : Derives Δ1 (FormulaCodeConstructSyntax.typedAt 2 5 (ρ w)
      (SyntaxAtomSyntax.two (ρ H0) (ρ (point 2))) (ρ H1) (ρ z) (ρ d)) :=
    of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]) (carry hAnd1)
  have pTail := eliminate_coded_double_negation hZ2 (ρ w) (ρ z) (ρ d) (ρ H1) (ρ (point 3))
    (ρ Bot) (s (x 0)) (y 0) (of_eq (omega_rename _ ρ) (carry hw)) (of_eq (empty_rename _ ρ) (carry hz))
    (.conjR and1) (typed hTail) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot))
    (of_eq (binaryCode_rename 2 _ _ _ _ s) (move (.conjL hx))) (.conjL hy) (.conjR hy)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  exact of_eq (implication_rename test _ _ _ _ _ ρ).symm
    (close_guarded_universal hZ2 (ρ w) (ρ z) (ρ a) (ρ f) (ρ A) (ρ b) (ρ c) (ρ d) (ρ t)
      (ρ L) (ρ S) (ρ D) (ρ (nodes 4)) (ρ E) (ρ G) (ρ W) (ρ (point 1)) (ρ (point 2))
      (ρ (point 3)) (ρ (point 0)) (ρ H0) (ρ H1) (ρ ∘ images) (ρ ∘ p)
      (of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images p ρ) (carry hOpen))
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ρ) (carry hWeak))
      (typed hMember) (typed hOrder) (typed hTail) (typed hInner) and0 and1
      (of_eq (binaryCode_rename 2 _ _ _ _ ρ) (carry (.conjL left)))
      (of_eq (binaryCode_rename 2 _ _ _ _ ρ) (carry (.conjL right))) pTail)

/-- Rejecting the actual outer counterexample yields the actual density
universal in the original Root calculus. The two guards are abstracted
and discharged at the same fresh condition used by both openings. -/
theorem density_from_rejected_counterexample {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G W Bot Base Current Selected Reject : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m)
    (hB : Derives Γ (successor B A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hShell : Derives Γ (ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes))
    (hOpen : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S D (nodes 4) E images p))
    (hPoint : Derives Γ (ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z d
      (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point))
    (hRecord : Derives Γ (counterexampleAt w z a A f j N b c d t L S
      (density 2) (density 3) images point v u x))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Current (images 9)))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (images 9) j t Selected))
    (hReject : Derives Γ (binaryCode 2 w (v 4) Bot Reject))
    (pReject : Derives Γ (implication test w z b G Reject)) :
    Derives Γ (implication test w z b G E) := by
  have hLocal := reject_opened_counterexample hZ w z a A f j N b c d t L S
    (density 2) (density 3) G W Reject Bot images point v u x hRecord hWeak hBot hReject pReject
  let out := implication test w z b G E
  refine eliminate_objects hZ 2 (fun r h => counterexampleRejectionAt (r w) (r z) (r d) (r W)
    (r (point 1)) (r (point 2)) (r (x 3)) (r Bot) (h 0) (h 1)) hLocal out ?_
  intro l Δ r h hZ1 lift hRejectLocal
  have hOpen1 := of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images p r) (lift hOpen)
  have hPoint1 := of_eq (ForcingRawModalBody.nestedData_rename 2 _ _ _ _ _ _ _ _ _ _ _ _ point r) (lift hPoint)
  have hBot1 := of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (lift hBot)
  have h6 := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen1)))))
  have hDouble := double_negation_of_counterexample_tail hZ1 Reln
    (r w) (r z) (r a) (r A) (r B) (r f) (r j) (r i) (r N) (r C) (r b) (r c) (r d) (r t)
    (r L) (r S) (r (density 2)) (r (density 3)) (r D) (r W) (r Bot) (h 0) (h 1)
    (r Base) (r Current) (r Selected) (r (p 7)) (r ∘ density) (r ∘ nodes)
    (r ∘ images) (r ∘ point) (r ∘ v) (r ∘ u) (r ∘ x)
    (of_eq (counterexampleAt_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ images point v u x r) (lift hRecord)) hRejectLocal
    (of_eq (successor_rename _ _ r) (lift hB))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hi))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (lift hNeg))
    (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ r) (lift hDensity))
    (of_eq (ForcingDensityCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ nodes r) (lift hShell))
    (.conjR (.conjR (.conjR hPoint1))) (.conjL (.conjR h6))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hCurrent))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hBase))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected)) hBot1
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (close_counterexample_density hZ1 (r w) (r z) (r a) (r A) (r f) (r b) (r c) (r d) (r t)
      (r L) (r S) (r D) (r E) (r G) (r W) (r Bot) (r (density 2)) (r (density 3)) (h 0) (h 1)
      (r ∘ nodes) (r ∘ images) (r ∘ p) (r ∘ point) hOpen1 hPoint1
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak)) hBot1
      (.conjL hRejectLocal) (.conjL (.conjR hRejectLocal)) hDouble)

private def densityFromRejectedCounterexampleInput {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G W Bot Base Current Selected Reject : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m) : Formula m :=
    (successor B A).conj
    ((SyntaxNumeralSyntax.numeral (k+2) f).conj
    ((SyntaxNumeralSyntax.numeral (k+1) j).conj
    ((SyntaxNumeralSyntax.numeral k i).conj
    ((ForcingNegCode.compiled Reln w a A f j C N).conj
    ((ForcingDensityCode.data Reln w a A B f j C D density).conj
    ((ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes).conj
    ((ForcingFreshParentOpening.data w z a f A b c d t L S D (nodes 4) E images p).conj
    ((ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z d
      (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point).conj
    ((counterexampleAt w z a A f j N b c d t L S
      (density 2) (density 3) images point v u x).conj
    ((SyntaxWeakenFreeSyntax.weakened w z b d G W).conj
    ((SyntaxAtomSyntax.zeroScalar w Bot).conj
    ((SyntaxMixedImageCodeSyntax.termList w f z d Base).conj
    ((ForcingReflexiveImages.replacement w f z d Base j Current (images 9)).conj
    ((ForcingReflexiveImages.replacement w f z d (images 9) j t Selected).conj
    ((binaryCode 2 w (v 4) Bot Reject).conj
    (implication test w z b G Reject))))))))))))))))

/-- Native ZF obtains the actual guarded density universal from the rejected
counterexample using the original classical and quantifier proof rules. -/
theorem density_from_rejected_counterexample_kernel_certificate {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G W Bot Base Current Selected Reject : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((densityFromRejectedCounterexampleInput Reln
        w z a A B f j i N C b c d t L S D E G W Bot Base Current Selected Reject
        density nodes images p point v u x).imp
        (implication test w z b G E)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := densityFromRejectedCounterexampleInput Reln
        w z a A B f j i N C b c d t L S D E G W Bot Base Current Selected Reject
        density nodes images p point v u x
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  have h15 := Derives.conjR h14
  have h16 := Derives.conjR h15
  exact density_from_rejected_counterexample (ZFContext.add (ZFContext.source_ZF m) Input) Reln
        w z a A B f j i N C b c d t L S D E G W Bot Base Current Selected Reject
        density nodes images p point v u x
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) (.conjL h14) (.conjL h15) h16

private def rejectedDensityRuntimeInput {k m}
    (Reln : Formula (k+2)) (w z a A B f j i N C b c L S G Parent Bot DL DS OldE D q Reject : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m) : Formula m :=
    (omega w).conj
    ((empty z).conj
    ((successor A a).conj
    ((successor B A).conj
    ((successor c z).conj
    ((SyntaxNumeralSyntax.numeral (k+2) f).conj
    ((SyntaxNumeralSyntax.numeral (k+1) j).conj
    ((SyntaxNumeralSyntax.numeral k i).conj
    ((ForcingNegCode.compiled Reln w a A f j C N).conj
    ((substituted w L S a f z b N Parent).conj
    ((ForcingDensityCode.data Reln w a A B f j C D density).conj
    ((ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes).conj
    ((substituted w DL DS A f z b (nodes 2) OldE).conj
    ((SyntaxMixedImageCodeSyntax.termList w a z b L).conj
    ((SyntaxTermSyntax.term w z b q).conj
    ((StructuralListSyntax.consCode w q L DL).conj
    ((ForcingReflexiveImages.replacement w f z b DS j q S).conj
    ((formulaCode w G z b).conj
    ((SyntaxAtomSyntax.zeroScalar w Bot).conj
    ((binaryCode 2 w OldE Bot Reject).conj
    (implication test w z b G Reject))))))))))))))))))))

/-- The original negative universal under the rejected density tail, with the
paired openings and selected-condition update generated inside native ZF. -/
theorem rejected_density_runtime_kernel_certificate {k m}
    (Reln : Formula (k+2)) (w z a A B f j i N C b c L S G Parent Bot DL DS OldE D q Reject : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((rejectedDensityRuntimeInput Reln
        w z a A B f j i N C b c L S G Parent Bot DL DS OldE D q Reject density nodes).imp
        (implication test w z b G Parent)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := rejectedDensityRuntimeInput Reln
        w z a A B f j i N C b c L S G Parent Bot DL DS OldE D q Reject density nodes
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  have h15 := Derives.conjR h14
  have h16 := Derives.conjR h15
  have h17 := Derives.conjR h16
  have h18 := Derives.conjR h17
  have h19 := Derives.conjR h18
  have h20 := Derives.conjR h19
  exact negative_from_rejected_density_runtime (ZFContext.add (ZFContext.source_ZF m) Input) Reln
        w z a A B f j i N C b c L S G Parent Bot DL DS OldE D q Reject density nodes
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) (.conjL h14) (.conjL h15) (.conjL h16) (.conjL h17)
    (.conjL h18) (.conjL h19) h20

private def pairedDensityOpeningInput {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S G W body Parent F Bot
      DL DS E EB TailMid OldE D q q' Reject : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m)
    (density : Fin 7 → Fin m) : Formula m :=
    (successor A a).conj
    ((SyntaxNumeralSyntax.numeral (k+2) f).conj
    ((SyntaxNumeralSyntax.numeral (k+1) j).conj
    ((SyntaxNumeralSyntax.numeral k i).conj
    ((ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes).conj
    ((ForcingRawModalBody.guardData Reln w (negOpen 7) (images 9) A f z d t
      (negData 1) (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut).conj
    ((ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) F Bot).conj
    ((ForcingDensityCode.data Reln w a A B f j C D density).conj
    ((ForcingFreshParentOpening.quantifiedData false w z A f B b c d t DL DS
      E EB OldE posImages posOpen).conj
    ((ForcingRawModalBody.nestedData 0 w (posOpen 7) (posImages 9) B f z d
      (density 4) (density 5) (density 6) TailMid (posOpen 8) posOut).conj
    ((SyntaxTermSyntax.term w z b q).conj
    ((StructuralListSyntax.consCode w q L DL).conj
    ((SyntaxRenameTermSyntax.renamed w (posImages 2) (posImages 3) z b z d q q').conj
    ((ForcingReflexiveImages.replacement w f z d (posImages 9) j q' (images 9)).conj
    ((SyntaxWeakenFreeSyntax.weakened w z b d G W).conj
    ((binaryCode 2 w OldE Bot Reject).conj
    (implication test w z b G Reject))))))))))))))))

/-- The original negative universal under the rejected actual density tail,
with agreement of the three opened fields proved from the paired records. -/
theorem paired_density_openings_kernel_certificate {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S G W body Parent F Bot
      DL DS E EB TailMid OldE D q q' Reject : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m)
    (density : Fin 7 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((pairedDensityOpeningInput Reln
        w z a A B f j i N C b c d t L S G W body Parent F Bot DL DS E EB TailMid OldE D q q' Reject
        images negOpen negData negNodes negOut posImages posOpen posOut density).imp
        (implication test w z b G Parent)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := pairedDensityOpeningInput Reln
        w z a A B f j i N C b c d t L S G W body Parent F Bot DL DS E EB TailMid OldE D q q' Reject
        images negOpen negData negNodes negOut posImages posOpen posOut density
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  have h15 := Derives.conjR h14
  have h16 := Derives.conjR h15
  exact negative_from_paired_density_openings (ZFContext.add (ZFContext.source_ZF m) Input) Reln
        w z a A B f j i N C b c d t L S G W body Parent F Bot DL DS E EB TailMid OldE D q q' Reject
        images negOpen negData negNodes negOut posImages posOpen posOut density
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) (.conjL h14) (.conjL h15) h16

private def rejectedDensityOpeningInput {k m}
    (Reln : Formula (k+2))
    (w z a A f j N C b c d t L S G W body Parent F Bot
      da dA DL DS E EB TailM TailO TailF TailMid OldE Reject : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m) : Formula m :=
    (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes).conj
    ((ForcingRawModalBody.data w (negOpen 7) (images 9) A f z d
      (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut).conj
    ((ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) F Bot).conj
    ((ForcingFreshParentOpening.quantifiedData false w z da f dA b c d t DL DS
      E EB OldE posImages posOpen).conj
    ((ForcingRawModalBody.nestedData 0 w (posOpen 7) (posImages 9) dA f z d
      TailM TailO TailF TailMid (posOpen 8) posOut).conj
    ((Formula.equal (posOut 1) (negOut 1)).conj
    ((Formula.equal (posOut 2) (negOut 2)).conj
    ((Formula.equal (posOut 3) F).conj
    ((SyntaxWeakenFreeSyntax.weakened w z b d G W).conj
    ((binaryCode 2 w OldE Bot Reject).conj
    (implication test w z b G Reject))))))))))

/-- Replay the inner negative universal at the actual matched openings in
the ordinary native ZF proof kernel. -/
theorem rejected_density_openings_kernel_certificate {k m}
    (Reln : Formula (k+2))
    (w z a A f j N C b c d t L S G W body Parent F Bot
      da dA DL DS E EB TailM TailO TailF TailMid OldE Reject : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m)
    (posImages : Fin 10 → Fin m) (posOpen : Fin 9 → Fin m) (posOut : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((rejectedDensityOpeningInput Reln
        w z a A f j N C b c d t L S G W body Parent F Bot da dA DL DS E EB TailM TailO TailF TailMid OldE Reject
        images negOpen negData negNodes negOut posImages posOpen posOut).imp
        (implication test w z b G Parent)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := rejectedDensityOpeningInput Reln
    w z a A f j N C b c d t L S G W body Parent F Bot da dA DL DS E EB TailM TailO TailF TailMid OldE Reject
    images negOpen negData negNodes negOut posImages posOpen posOut
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  exact negative_from_density_openings (ZFContext.add (ZFContext.source_ZF m) Input) Reln
    w z a A f j N C b c d t L S G W body Parent F Bot da dA DL DS E EB TailM TailO TailF TailMid OldE Reject
    images negOpen negData negNodes negOut posImages posOpen posOut
    (.conjL h) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4)
    (.conjL h5) (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) h10



-- Consume the original outer member and order guards and close its universal.
private theorem existential_from_opened {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j N Child b c d t L S D E G W body Parent A1 A2 A3 K R Base Sel OldPre : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 8 → Fin m)
    (sv : Fin 7 → Fin m) (outputs : Fin 4 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hExist : Derives Γ (ForcingRawModalBody.existentialRecord Reln Dom w z a f A B C b c d t L S
      j Child N body Parent images opened cv sv))
    (hQueries : Derives Γ (ForcingRawModalBody.data w (opened 7) (images 9) A f z d
      (cv 2) (cv 3) (sv 4) (sv 5) (opened 8) outputs))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hWeakG : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hProof : Derives Γ (implication test w z b G E))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hOldPre : Derives Γ (substituted w R Base z f z d (raw 0) OldPre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z d Sel))
    (hBaseUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Sel (images 9)))
    (pOldPre : Derives Γ (implication test w z d W OldPre)) :
    Derives Γ (implication test w z b G Parent) := by
  have hOpening := Derives.conjL hExist
  have hi := Derives.conjL hOpening
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have hW := SyntaxWeakenFreeOutput.target_type w z b d G W hWeakG
  have hPre := SyntaxMixedFormulaJudgment.target_type w R Base z f z d (raw 0) OldPre hOldPre
  have typed (X Y : Fin m) (p : Derives Γ (substituted w (opened 7) (images 9) A f z d X Y)) :
      Derives Γ (formulaCode w Y z d) :=
    SyntaxMixedFormulaJudgment.target_type w (opened 7) (images 9) A f z d X Y p
  have outer := Derives.conjL hQueries
  have inner := Derives.conjR hQueries
  have hM := typed (cv 2) (outputs 1) (.conjL (.conjR outer))
  have hO := typed (cv 3) (outputs 2) (.conjL (.conjR inner))
  have hTail := typed (sv 4) (outputs 3) (.conjR (.conjR inner))
  have hInner := typed (sv 5) (outputs 0) (.conjR (.conjR outer))
  let out := implication test w z b G Parent
  refine with_outer_guard_context hZ w z d W (outputs 1) (outputs 2) hw hW hM hO out ?_
  intro l Δ r H0 H hZ1 lift hAnd0 hAnd
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have type1 {Y : Fin m} (h : Derives Γ (formulaCode w Y z d)) :
      Derives Δ (formulaCode (r w) (r Y) (r z) (r d)) := of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have hH0 := Derives.conjR hAnd0
  have hH := Derives.conjR hAnd
  have pH0 := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r d)
    H0 (r (outputs 2)) H hw1 hz1 hH0 (type1 hO) hH (.conjL hAnd)
  have pO := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r d)
    H0 (r (outputs 2)) H hw1 hz1 hH0 (type1 hO) hH (.conjL hAnd)
  have p0W := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r d)
    (r W) (r (outputs 1)) H0 hw1 hz1 (type1 hW) (type1 hM) hH0 (.conjL hAnd0)
  have p0M := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r d)
    (r W) (r (outputs 1)) H0 hw1 hz1 (type1 hW) (type1 hM) hH0 (.conjL hAnd0)
  have pW := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H H0 (r W)
    hw1 hz1 hH hH0 (type1 hW) pH0 p0W
  have pM := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H H0 (r (outputs 1))
    hw1 hz1 hH hH0 (type1 hM) pH0 p0M
  have pPre := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H (r W) (r OldPre)
    hw1 hz1 hH (type1 hW) (type1 hPre) pW (of_eq (implication_rename _ _ _ _ _ _ r) (lift pOldPre))
  have hWeak := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeakG)
  have hExist1 := of_eq (ForcingRawModalBody.existentialRecord_rename Reln Dom
    w z a f A B C b c d t L S j Child N body Parent images opened cv sv r) (lift hExist)
  have pTail := existential_at_condition hZ1 Reln Dom (r w) (r z) (r a) (r A) (r B) (r C) (r f) (r j)
    (r N) (r Child) (r b) (r c) (r d) (r t) (r L) (r S) (r D) (r E) (r G) (r W) H (r body) (r Parent)
    (r A1) (r A2) (r A3) (r K) (r R) (r Base) (r Sel) (r OldPre) (r ∘ images) (r ∘ opened)
    (r ∘ cv) (r ∘ sv) (r ∘ outputs) (r ∘ raw) (of_eq (successor_rename _ _ r) (lift hB))
    hExist1 (of_eq (ForcingRawModalBody.data_rename _ _ _ _ _ _ _ _ _ _ _ _ outputs r) (lift hQueries))
    (of_eq (ForcingDensityCode.compiled_rename Reln w a A B f j N D r) (lift hCompiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hQuery)) hWeak
    (of_eq (implication_rename _ _ _ _ _ _ r) (lift hProof)) hH (type1 hW) pW pM pO
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA1)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA3)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hK)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hj))
    (of_eq (ForcingPreorderCode.rawData_rename Reln w z A1 A2 A3 f raw r) (lift hRaw))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hOldPre))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hBaseUpdate)) pPre
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (close_guarded_universal hZ1 (r w) (r z) (r a) (r f) (r A) (r b) (r c) (r d) (r t)
      (r L) (r S) (r N) (r body) (r Parent) (r G) (r W) (r (outputs 1)) (r (outputs 2))
      (r (outputs 3)) (r (outputs 0)) H0 H (r ∘ images) (r ∘ opened) (.conjL hExist1) hWeak
      (type1 hM) (type1 hO) (type1 hTail) (type1 hInner) hAnd0 hAnd
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL outer)))
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL inner))) pTail)


set_option maxHeartbeats 1000000 in
/-- Consume the actual negative compiler and its outer opening. Build the
three local conjunctions and discharge them in reverse order. The outer
universal is the original compiled forcing formula at p. -/
theorem negative_step_from_opened {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f j n N C b c d t L S D E G W body Parent Yq Bot
      A1 A2 A3 K R Base Sel OldPre : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (negData : Fin 5 → Fin m)
    (negNodes negOut : Fin 4 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hNeg : Derives Γ (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes))
    (hNegQueries : Derives Γ (ForcingRawModalBody.data w (negOpen 7) (images 9) A f z d
      (negData 3) (negData 4) (negNodes 1) (negNodes 2) (negOpen 8) negOut))
    (hOperand : Derives Γ (ForcingFormulaDiagram.binaryData 2 w (negOpen 7) (images 9) A f z d
      (negData 2) (negNodes 0) (negOut 3) Yq Bot))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hWeakG : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hProof : Derives Γ (implication test w z b G E))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hSource : Derives Γ (formulaCode w n a z))
    (hChild : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n C))
    (hOldPre : Derives Γ (substituted w R Base z f z d (raw 0) OldPre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z d Sel))
    (hBaseUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Sel (images 9)))
    (pOldPre : Derives Γ (implication test w z d W OldPre)) :
    Derives Γ (implication test w z b G Parent) := by
  have hOpening := Derives.conjL hNeg
  have hInput := Derives.conjL hOpening
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hW := SyntaxWeakenFreeOutput.target_type w z b d G W hWeakG
  have hPre := SyntaxMixedFormulaJudgment.target_type w R Base z f z d (raw 0) OldPre hOldPre
  have query_type (X Y : Fin m) (h : Derives Γ (substituted w (negOpen 7) (images 9) A f z d X Y)) :
      Derives Γ (formulaCode w Y z d) :=
    SyntaxMixedFormulaJudgment.target_type w (negOpen 7) (images 9) A f z d X Y h
  have hLeft := Derives.conjL hNegQueries
  have hRight := Derives.conjR hNegQueries
  have hM := query_type (negData 3) (negOut 1) (.conjL (.conjR hLeft))
  have hO := query_type (negData 4) (negOut 2) (.conjL (.conjR hRight))
  have hY := query_type (negData 2) Yq (.conjL (.conjR hOperand))
  have hBot := query_type (negNodes 0) Bot (.conjR (.conjR hOperand))
  have hInner := query_type (negNodes 2) (negOut 0) (.conjR (.conjR hLeft))
  have hTail := query_type (negNodes 1) (negOut 3) (.conjR (.conjR hRight))
  have hRawBot : Derives Γ (SyntaxNodeSyntax.constructor 0 0 w Fin.elim0 (negNodes 0)) :=
    .conjL (.conjL (.conjL (.conjR (.conjR hNeg))))
  have hBotEq := SyntaxMixedFormulaNullary.unique hZ false w (negOpen 7) (images 9) A f z d (negNodes 0) Bot
    hw hRawBot (.conjR (.conjR hOperand))
  let out := implication test w z b G Parent
  refine with_outer_density_context hZ w z d W (negOut 1) (negOut 2) Yq hw hW hM hO hY out ?_
  intro l Δ r H0 H1 H hZ1 lift hAnd0 hAnd1 hAnd
  have hw1 := of_eq (omega_rename _ _) (lift hw)
  have hz1 := of_eq (empty_rename _ _) (lift hz)
  have typed {Y : Fin m} (h : Derives Γ (formulaCode w Y z d)) :
      Derives Δ (formulaCode (r w) (r Y) (r z) (r d)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have hH0 := Derives.conjR hAnd0
  have hH1 := Derives.conjR hAnd1
  have hH := Derives.conjR hAnd
  have pH1 := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r d) H1 (r Yq) H
    hw1 hz1 hH1 (typed hY) hH (.conjL hAnd)
  have pY := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r d) H1 (r Yq) H
    hw1 hz1 hH1 (typed hY) hH (.conjL hAnd)
  have p1H0 := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r d) H0 (r (negOut 2)) H1
    hw1 hz1 hH0 (typed hO) hH1 (.conjL hAnd1)
  have p1O := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r d) H0 (r (negOut 2)) H1
    hw1 hz1 hH0 (typed hO) hH1 (.conjL hAnd1)
  have pH0 := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H H1 H0
    hw1 hz1 hH hH1 hH0 pH1 p1H0
  have pO := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H H1 (r (negOut 2))
    hw1 hz1 hH hH1 (typed hO) pH1 p1O
  have p0W := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r d)
    (r W) (r (negOut 1)) H0 hw1 hz1 (typed hW) (typed hM) hH0 (.conjL hAnd0)
  have p0M := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r d)
    (r W) (r (negOut 1)) H0 hw1 hz1 (typed hW) (typed hM) hH0 (.conjL hAnd0)
  have pW := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H H0 (r W)
    hw1 hz1 hH hH0 (typed hW) pH0 p0W
  have pM := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H H0 (r (negOut 1))
    hw1 hz1 hH hH0 (typed hM) pH0 p0M
  have pPre := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H (r W) (r OldPre)
    hw1 hz1 hH (typed hW) (typed hPre) pW
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pOldPre))
  have pOuterBot := with_negative_density_transfer hZ1 Reln Dom (r w) (r z) (r a) (r A) (r B) (r f)
    (r j) (r n) (r N) (r C) (r b) (r c) (r d) (r t) (r L) (r S) (r D) (r E) (r G) (r W)
    H (r body) (r Parent) (r Yq) (r Bot) (r A1) (r A2) (r A3) (r K) (r R) (r Base) (r Sel) (r OldPre)
    (r ∘ images) (r ∘ negOpen) (r ∘ negData) (r ∘ negNodes) (r ∘ negOut) (r ∘ raw)
    (of_eq (successor_rename _ _ _) (lift hB))
    (of_eq (ForcingRawModalBody.negativeRecord_rename Reln w z a f A b c d t L S j C N body Parent
      images negOpen negData negNodes r) (lift hNeg))
    (of_eq (ForcingRawModalBody.data_rename _ _ _ _ _ _ _ _ _ _ _ _ negOut r) (lift hNegQueries))
    (of_eq (ForcingFormulaDiagram.binaryData_rename 2 _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hOperand))
    (of_eq (ForcingDensityCode.compiled_rename Reln _ _ _ _ _ _ _ _ r) (lift hCompiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hQuery))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeakG))
    (of_eq (implication_rename test _ _ _ _ _ r) (lift hProof))
    hH (typed hW) pW pM pO
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift hj))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ raw r) (lift hRaw))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hSource))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hChild))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hOldPre))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hBaseUpdate))
    pPre pY
  have pBot := witness_proof_output (r w) (r z) (r d) H (r (negNodes 0)) (r Bot)
    (eq_symm (lift hBotEq)) pOuterBot
  have pTail := curry_into hZ1 (r w) (r z) (r d) H1 (r Yq) H (r Bot) (r (negOut 3))
    hw1 hz1 hH1 (typed hY) (typed hBot) (.conjL hAnd)
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL hOperand))) pBot
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (close_guarded_universal hZ1 (r w) (r z) (r a) (r f) (r A) (r b) (r c) (r d) (r t)
      (r L) (r S) (r N) (r body) (r Parent) (r G) (r W) (r (negOut 1)) (r (negOut 2)) (r (negOut 3))
      (r (negOut 0)) H0 H1 (r ∘ images) (r ∘ negOpen)
      (of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images negOpen r) (lift hOpening))
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeakG))
      (typed hM) (typed hO) (typed hTail) (typed hInner) hAnd0 hAnd1
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL hLeft)))
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift (.conjL hRight))) pTail)


set_option maxHeartbeats 1000000 in
/-- Read the negative shell from the actual compiler and open its three
implications in the fresh parent table. All of the intermediate codes are
bound by the original object-language query relations. -/
theorem negative_step_from_parent_opening {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f j n N C b c d t L S D E G W body Parent
      A1 A2 A3 K R Base Sel OldPre : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hOpening : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S N body Parent
      images negOpen))
    (hNegCode : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hWeakG : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hProof : Derives Γ (implication test w z b G E))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hSource : Derives Γ (formulaCode w n a z))
    (hChild : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n C))
    (hOldPre : Derives Γ (substituted w R Base z f z d (raw 0) OldPre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z d Sel))
    (hBaseUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Sel (images 9)))
    (pOldPre : Derives Γ (implication test w z d W OldPre)) :
    Derives Γ (implication test w z b G Parent) := by
  refine with_negative_opened_queries hZ Reln w z a A f j N C b c d t L S body Parent
    images negOpen hOpening hNegCode (implication test w z b G Parent) ?_
  intro l Δ ρ cv sv q F Bot hZ4 carry3 hRecord3 hGuard hOperand
  apply of_eq (implication_rename test _ _ _ _ _ ρ).symm
  exact negative_step_from_opened hZ4 Reln Dom
    (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ j) (ρ n) (ρ N) (ρ C) (ρ b) (ρ c) (ρ d)
    (ρ t) (ρ L) (ρ S) (ρ D) (ρ E) (ρ G) (ρ W) (ρ body) (ρ Parent) F Bot
    (ρ A1) (ρ A2) (ρ A3) (ρ K) (ρ R) (ρ Base) (ρ Sel) (ρ OldPre)
    (ρ ∘ images) (ρ ∘ negOpen) cv sv q (ρ ∘ raw)
    (of_eq (successor_rename _ _ _) (carry3 hB)) hRecord3 (.conjL hGuard) hOperand
    (of_eq (ForcingDensityCode.compiled_rename Reln _ _ _ _ _ _ _ _ ρ) (carry3 hCompiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry3 hQuery))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ρ) (carry3 hWeakG))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry3 hProof))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry3 hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry3 hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry3 hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry3 hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry3 hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry3 hj))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ raw ρ) (carry3 hRaw))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry3 hSource))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (carry3 hChild))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry3 hOldPre))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (carry3 hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry3 hBaseUpdate))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry3 pOldPre))




private theorem with_raised_density_background {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f j b d L S G R Base Sel RawPre Pre : Fin m) (images : Fin 10 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hImages : Derives Γ (ForcingWeakenedImages.data w a f z b d L S images))
    (hG : Derives Γ (formulaCode w G z b))
    (hPre : Derives Γ (substituted w R Base z f z b RawPre Pre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z b Sel))
    (hUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j Sel S))
    (pPre : Derives Γ (implication test w z b G Pre)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (Bound Base' Sel' Pre' Weak : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename ρ)) →
      Derives Δ (SyntaxWeakenFreeSyntax.weakened (ρ w) (ρ z) (ρ b) (ρ d) (ρ G) Weak) →
      Derives Δ (substituted (ρ w) Bound Base' (ρ z) (ρ f) (ρ z) (ρ d) (ρ RawPre) Pre') →
      Derives Δ (SyntaxTermSyntax.term (ρ w) (ρ z) (ρ d) Sel') →
      Derives Δ (ForcingReflexiveImages.replacement (ρ w) (ρ f) (ρ z) (ρ d) Base' (ρ j) Sel' (ρ (images 9))) →
      Derives Δ (implication test (ρ w) (ρ z) (ρ d) Weak Pre') →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  have hBase := Derives.conjR (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ
    w R Base z f z b RawPre Pre hw hPre))
  have hSucc := Derives.conjL (.conjR (.conjL hImages))
  have hWeak := SyntaxWeakenFreeOutput.exists_output hZ w z b d G hw (.conjI hG hSucc)
  refine ForcingWeakenedOverwrite.with_base_of_update hZ w a f z b d L Base j Sel S
    images hImages hBase hSel hUpdate out ?_
  intro l Δ r base sel hZ1 lift hBaseImages hSel1 hUpdate1
  refine eliminate_objects hZ1 1 (fun s x =>
    SyntaxWeakenFreeSyntax.weakened (s (r w)) (s (r z)) (s (r b)) (s (r d)) (s (r G)) (x 0))
    (of_eq (SyntaxWeakenFreeSyntax.existsOutput_rename _ _ _ _ _ r) (lift hWeak)) (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hWeakG
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  apply of_eq (SourceAlgebra.rename_comp out r s).symm
  refine ForcingDensityInstantiation.with_raised_preorder hZ2 (e w) (e z) (e a) (e f) (e b) (e d)
    (e L) (e Base) (e R) (e RawPre) (e Pre) (e G) (x 0) (s ∘ base)
    (of_eq (omega_rename _ _) (carry hw)) (of_eq (empty_rename _ _) (carry hz))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ base s) (move hBaseImages))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hPre)) hWeakG
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pPre)) (out.rename e) ?_
  intro l2 Δ2 u Bnd Pre1 hZ3 move2 _ _ hPre1 pPre1
  let ρ := u ∘ e
  have lift3 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e u) (move2 (carry h))
  have hUpdate2 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ (u ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s u) (move2 (move hUpdate1)))
  have hSel2 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (u ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s u) (move2 (move hSel1)))
  exact of_eq (SourceAlgebra.rename_comp out e u).symm
    (use ρ Bnd (u (s (base 9))) (u (s sel)) Pre1 (u (x 0)) hZ3 lift3
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ u) (move2 hWeakG)) hPre1 hSel2 hUpdate2 pPre1)


private theorem negative_from_runtime_opening {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B f j n N C b c d t L S D E G body Parent
      A1 A2 A3 K R Base Sel Pre : Fin m)
    (images : Fin 10 → Fin m) (negOpen : Fin 9 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hOpening : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S N body Parent images negOpen))
    (hNegCode : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hG : Derives Γ (formulaCode w G z b))
    (hProof : Derives Γ (implication test w z b G E))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hSource : Derives Γ (formulaCode w n a z))
    (hChild : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n C))
    (hPre : Derives Γ (substituted w R Base z f z b (raw 0) Pre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z b Sel))
    (hUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j Sel S))
    (pPre : Derives Γ (implication test w z b G Pre)) : Derives Γ (implication test w z b G Parent) := by
  let out := implication test w z b G Parent
  have hInput := Derives.conjL hOpening
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hImages := Derives.conjL (.conjR hOpening)
  refine with_raised_density_background hZ w z a f j b d L S G R Base Sel (raw 0) Pre images
    hw hz hImages hG hPre hSel hUpdate pPre out ?_
  intro l Δ ρ Bnd Base1 Sel1 Pre1 Weak hZ3 lift3 hWeakG hPre1 hSel2 hUpdate2 pPre1
  apply of_eq (implication_rename test _ _ _ _ _ ρ).symm
  exact negative_step_from_parent_opening hZ3 Reln Dom (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ j)
    (ρ n) (ρ N) (ρ C) (ρ b) (ρ c) (ρ d) (ρ t) (ρ L) (ρ S) (ρ D) (ρ E) (ρ G) Weak
    (ρ body) (ρ Parent) (ρ A1) (ρ A2) (ρ A3) (ρ K) Bnd Base1 Sel1 Pre1
    (ρ ∘ images) (ρ ∘ negOpen) (ρ ∘ raw)
    (of_eq (successor_rename _ _ ρ) (lift3 hB))
    (of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images negOpen ρ) (lift3 hOpening))
    (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ ρ) (lift3 hNegCode))
    (of_eq (ForcingDensityCode.compiled_rename Reln _ _ _ _ _ _ _ _ ρ) (lift3 hCompiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (lift3 hQuery))
    hWeakG
    (of_eq (implication_rename test _ _ _ _ _ ρ) (lift3 hProof))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift3 hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift3 hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift3 hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift3 hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift3 hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (lift3 hj))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ raw ρ) (lift3 hRaw))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (lift3 hSource))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (lift3 hChild))
    hPre1 hSel2 hUpdate2 pPre1



set_option maxHeartbeats 2600000 in
private theorem negative_density {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B n N Child : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hSource : Derives Γ (formulaCode w n a z))
    (hChild : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n Child))
    (hNegCode : Derives Γ (ForcingNegCode.compiled Reln w a A f j Child N)) :
    Derives Γ (transfer Reln w z a A B f b j T SNew (layout 3) N) := by
  let row : Fin 24 → Fin m := fun i => rows (i.castAdd 24)
  let H := ForcingMemberRows.leafFields row
  let G := layout 3
  let out := transfer Reln w z a A B f b j T SNew G N
  have hGlobal := Derives.conjL hr
  have hRows := Derives.conjL (.conjL hGlobal)
  have hBasis := Derives.conjL hRows
  have hRow := Derives.conjL (.conjR hRows)
  have hFresh := Derives.conjL (.conjR hGlobal)
  have hFreshInput := Derives.conjL hFresh
  have hz := Derives.conjL hFreshInput
  have hc := Derives.conjL (.conjR hFreshInput)
  have hImages := Derives.conjL (.conjR (.conjR hFreshInput))
  have hw := Derives.conjL (.conjL hImages)
  have hBig := Derives.conjL (.conjR (.conjL hImages))
  have hRaw := Derives.conjL (.conjR (.conjR (.conjR hFreshInput)))
  have hVar := Derives.conjL (.conjR hFresh)
  have hTerm := Derives.conjL (.conjR (.conjR hFresh))
  have hPre := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hFreshInput)))))
  have hAux := Derives.conjR hr
  have hj := Derives.conjL (.conjR hAux)
  have hUpdate := Derives.conjR (.conjR (.conjR hAux))
  have hSel := ForcingRelationWeakening.row_term test Reln w z A1 A2 A3 f b (Cr 0) R S (Refl 0)
    (Pre 0) (U0 0) raw (P 0) row hRow 1
  have hOne := Derives.conjL (.conjR hBasis)
  have hTwo := Derives.conjL (.conjR (.conjR hBasis))
  have hK := Derives.conjL (.conjR (.conjR (.conjR hBasis)))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjR hBasis))))
  have hThree := Derives.conjR (.conjL hGlobal)
  have hExtra := Derives.conjL (.conjR (.conjR hGlobal))
  have hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra (Pre 0) H layout) :=
    .conjR (.conjR (.conjR hGlobal))
  have hG := Derives.conjR (.conjL (.conjR (.conjR (.conjR hLayout))))
  have pPre := Derives.conjL (ForcingAtomicMono.layout_proofs hZ w z b Extra (Pre 0) H layout hw hz hExtra hLayout)
  refine intro_transfer hZ Reln w z a A B f b j T SNew G N ?_
  intro l1 Δ1 s D E Parent hZ2 move hCompiled hQuery hParent pD
  let e := s
  have carry {F : Formula m} (d : Derives Γ F) : Derives Δ1 (F.rename e) := move d
  have hNeg2 := of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ s) (move hNegCode)
  let goal := implication test (e w) (e z) (e b) (e G) Parent
  refine eliminate_objects hZ2 1 (fun u x =>
    (SyntaxLogicalSyntax.singleCode 9 (u (e w)) (x 0) (u (e N))).conj
      (formulaCode (u (e w)) (x 0) (u (e A)) (u (e f))))
    (ForcingNegCode.body_output Reln (e w) (e a) (e A) (e f) (e j) (s Child) (e N) hNeg2) goal ?_
  intro l2 Δ2 u x hZ3 move2 hBody
  let i := u ∘ e
  have carry2 {F : Formula m} (d : Derives Γ F) : Derives Δ2 (F.rename i) :=
    of_eq (SourceAlgebra.rename_comp F e u) (move2 (carry d))
  have hOpen := ForcingFreshParentOpening.produce hZ3 (i w) (i z) (i a) (i f) (i A) (i b) (i (Cr 1))
    (i Big) (i (P 1 0)) (i T) (i SNew) (i N) (x 0) (u Parent)
    (.conjI (of_eq (omega_rename _ _) (carry2 hw))
      (.conjI (of_eq (empty_rename _ _) (carry2 hz))
        (.conjI (of_eq (successor_rename _ _ i) (carry2 hA))
          (.conjI (of_eq (successor_rename _ _ i) (carry2 hc))
            (.conjI (of_eq (successor_rename _ _ i) (carry2 hBig))
              (.conjI (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ i) (carry2 hVar))
                (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ i) (carry2 hTerm))
                  (.conjI (.conjL hBody) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (move2 hParent))))))))))
  refine eliminate_objects hZ3 10 (fun σ vv =>
    ForcingFreshParentOpening.atImages (σ (i w)) (σ (i z)) (σ (i a)) (σ (i f)) (σ (i A)) (σ (i b))
      (σ (i (Cr 1))) (σ (i Big)) (σ (i (P 1 0))) (σ (i T)) (σ (i SNew)) (σ (i N)) (σ (x 0))
      (σ (u Parent)) vv) hOpen (goal.rename u) ?_
  intro l3 Δ3 σ vv hZ4 move3 hAt
  let η := σ ∘ i
  have carry3 {F : Formula m} (d : Derives Γ F) : Derives Δ3 (F.rename η) :=
    of_eq (SourceAlgebra.rename_comp F i σ) (move3 (carry2 d))
  refine eliminate_objects hZ4 9 (fun τ uu => let ρ := τ ∘ η
    ForcingFreshParentOpening.data (ρ w) (ρ z) (ρ a) (ρ f) (ρ A) (ρ b) (ρ (Cr 1)) (ρ Big)
      (ρ (P 1 0)) (ρ T) (ρ SNew) (ρ N) (τ (σ (x 0))) (τ (σ (u Parent))) (τ ∘ vv) uu)
    hAt ((goal.rename u).rename σ) ?_
  intro l4 Δ4 τ uu hZ5 move4 hOpening
  let ρ := τ ∘ η
  let μ := τ ∘ σ ∘ u
  have carry4 {F : Formula m} (d : Derives Γ F) : Derives Δ4 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F η τ) (move4 (carry3 d))
  have latest {F : Formula l1} (d : Derives Δ1 F) : Derives Δ4 (F.rename μ) :=
    of_eq (by simp only [μ, SourceAlgebra.rename_comp]; rfl) (move4 (move3 (move2 d)))
  apply of_eq (by simp only [SourceAlgebra.rename_comp]; rfl)
  apply of_eq (implication_rename test _ _ _ _ _ μ).symm
  exact negative_from_runtime_opening hZ5 Reln Dom (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ j)
    (ρ n) (ρ N) (ρ Child) (ρ b) (ρ (Cr 1)) (ρ Big) (ρ (P 1 0)) (ρ T) (ρ SNew)
    (μ D) (μ E) (ρ G) (τ (σ (x 0))) (μ Parent) (ρ A1) (ρ A2) (ρ A3) (ρ K) (ρ R) (ρ S) (ρ (P 0 1)) (ρ (Pre 0))
    (τ ∘ vv) uu (ρ ∘ raw) (of_eq (successor_rename _ _ ρ) (carry4 hB)) hOpening
    (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ ρ) (carry4 hNegCode))
    (of_eq (ForcingDensityCode.compiled_rename Reln _ _ _ _ _ _ _ _ μ) (latest hCompiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ μ) (latest hQuery))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry4 hG))
    (of_eq (implication_rename test _ _ _ _ _ μ) (latest pD))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry4 hOne))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry4 hTwo))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry4 hThree))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry4 hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry4 hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ _) (carry4 hj))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ raw ρ) (carry4 hRaw))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry4 hSource))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (carry4 hChild))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry4 hPre))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (carry4 hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry4 hUpdate))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry4 pPre))

set_option maxHeartbeats 2600000 in
/-- The negative clause of the original density induction. The complete
source compiler record and the common preorder runtime suffice for every
actual density and parent query in the transfer predicate. -/
theorem negative_step_from_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hh : Derives Γ (ForcingCodeRecursion.graph Reln Dom w z f j h n))
    (hNeg : Derives Γ (ForcingCodeStep.negative Reln Dom w z f j a A B C h n N)) :
    Derives Γ (transfer Reln w z a A B f b j T SNew (layout 3) N) := by
  let out := transfer Reln w z a A B f b j T SNew (layout 3) N
  refine eliminate_objects hZ 2 (fun r v =>
    (FormulaCodeRecursiveSyntax.singleFields 4 false (r w) (r a) (r z) (v 0) (r n)).conj
      ((ForcingCodeStep.read (r w) (r h) (v 0) (r a) (r f) (v 1)).conj
        (ForcingNegCode.compiled Reln (r w) (r a) (r A) (r f) (r j) (v 1) (r N)))) hNeg out ?_
  intro l Δ r v hZ1 lift hRecord
  have hChild := ForcingCodeRecursion.read_to_compiled hZ1 Reln Dom (r w) (r z) (r f) (r j) (r h) (r n)
    (r a) (v 0) (v 1) (of_eq (OrdinalSyntax.ordinal_rename _ r) (lift hn)) (.conjL (.conjR (.conjL hRecord)))
    (of_eq (ForcingCodeRecursion.graph_rename Reln Dom _ _ _ _ _ _ r) (lift hh)) (.conjL (.conjR hRecord))
  exact of_eq (transfer_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ r).symm
    (negative_density hZ1 Reln Dom (r w) (r z) (r a) (r f) (r j) (r b) (r Big)
      (r R) (r S) (r T) (r SOld) (r SNew) (r A1) (r A2) (r A3) (r K) (r Extra) (r A) (r B) (v 0) (r N) (v 1)
      (r ∘ raw) (r ∘ images) (r ∘ Cr) (r ∘ Refl) (r ∘ Pre) (r ∘ U0) (fun i => r ∘ P i) (r ∘ rows) (r ∘ layout)
      (of_eq (ForcingRawModalBody.globalModalInput_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        raw images Cr Refl Pre U0 P rows layout r) (lift hr))
      (of_eq (successor_rename _ _ r) (lift hA)) (of_eq (successor_rename _ _ r) (lift hB))
      (.conjR (.conjR (.conjL hRecord))) hChild (.conjR (.conjR hRecord)))

private def negativeInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Formula m :=
  (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
    A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout).conj
    ((successor A a).conj ((successor B A).conj ((OrdinalSyntax.ordinal n).conj
      ((ForcingCodeRecursion.graph Reln Dom w z f j h n).conj
        (ForcingCodeStep.negative Reln Dom w z f j a A B C h n N)))))

def negativeSentence {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Source.Sentence :=
  ((negativeInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N
    raw images Cr Refl Pre U0 P rows layout).imp (transfer Reln w z a A B f b j T SNew (layout 3) N)).close

theorem negative_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (negativeSentence Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra
        A B C h n N raw images Cr Refl Pre U0 P rows layout)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let F := negativeInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N
    raw images Cr Refl Pre U0 P rows layout
  let Γ := Context.add F (Source.SetLanguage.ZF.at m)
  have hF : Derives Γ F := .hyp (Or.inl rfl)
  have hRest := Derives.conjR hF
  exact negative_step_from_runtime (ZFContext.add (ZFContext.source_ZF m) F) Reln Dom
    w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N raw images Cr Refl Pre U0 P rows layout
    (.conjL hF) (.conjL hRest) (.conjL (.conjR hRest)) (.conjL (.conjR (.conjR hRest)))
    (.conjL (.conjR (.conjR (.conjR hRest)))) (.conjR (.conjR (.conjR (.conjR hRest))))



private theorem existential_from_runtime_record {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j N Child b c d t L S D E G Parent A1 A2 A3 K R Base Sel Pre : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 8 → Fin m)
    (sv : Fin 7 → Fin m) (raw : Fin 16 → Fin m)
    (hB : Derives Γ (successor B A))
    (hExist : Derives Γ (ForcingRawModalBody.existentialRecord Reln Dom w z a f A B C b c d t L S
      j Child N (sv 6) Parent images opened cv sv))
    (hCompiled : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j N D))
    (hQuery : Derives Γ (substituted w L S a f z b D E))
    (hG : Derives Γ (formulaCode w G z b))
    (hProof : Derives Γ (implication test w z b G E))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1)) (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2)) (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f)) (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hPre : Derives Γ (substituted w R Base z f z b (raw 0) Pre))
    (hSel : Derives Γ (SyntaxTermSyntax.term w z b Sel))
    (hUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j Sel S))
    (pPre : Derives Γ (implication test w z b G Pre)) :
    Derives Γ (implication test w z b G Parent) := by
  let out := implication test w z b G Parent
  have hOpen := Derives.conjL hExist
  have hw := Derives.conjL (.conjL hOpen)
  have hz := Derives.conjL (.conjR (.conjL hOpen))
  have hImages := Derives.conjL (.conjR hOpen)
  have hShell := Derives.conjL (.conjR (.conjR hExist))
  have spine := Derives.conjR (.conjR (.conjR (.conjR (.conjR hShell))))
  have hBody := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen))))))))
  have hOutputs := ForcingRawModalBody.from_query hZ w (opened 7) (images 9) A f z d
    (cv 2) (cv 3) (sv 4) (sv 5) (sv 6) (opened 8) hw
    (.conjL (.conjL (.conjR spine))) (.conjL (.conjL spine)) hBody
  refine eliminate_objects hZ 4 (fun r x => ForcingRawModalBody.data
    (r w) (r (opened 7)) (r (images 9)) (r A) (r f) (r z) (r d)
    (r (cv 2)) (r (cv 3)) (r (sv 4)) (r (sv 5)) (r (opened 8)) x) hOutputs out ?_
  intro l Δ r x hZ1 lift hOutputs1
  refine with_raised_density_background hZ1 (r w) (r z) (r a) (r f) (r j) (r b) (r d) (r L) (r S) (r G)
    (r R) (r Base) (r Sel) (r (raw 0)) (r Pre) (r ∘ images)
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images r) (lift hImages))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hG))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hPre))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hUpdate))
    (of_eq (implication_rename _ _ _ _ _ _ r) (lift pPre)) (out.rename r) ?_
  intro l1 Ξ e Bound Base' Sel' Pre' Weak hZ2 move hWeak hPre' hSel' hUpdate' pPre'
  let ρ := e ∘ r
  have carry {F : Formula m} (p : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r e) (move (lift p))
  apply of_eq (SourceAlgebra.rename_comp out r e).symm
  apply of_eq (implication_rename _ _ _ _ _ _ ρ).symm
  exact existential_from_opened hZ2 Reln Dom (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ C) (ρ f) (ρ j)
    (ρ N) (ρ Child) (ρ b) (ρ c) (ρ d) (ρ t) (ρ L) (ρ S) (ρ D) (ρ E) (ρ G) Weak (ρ (sv 6)) (ρ Parent)
    (ρ A1) (ρ A2) (ρ A3) (ρ K) Bound Base' Sel' Pre' (ρ ∘ images) (ρ ∘ opened) (ρ ∘ cv) (ρ ∘ sv) (e ∘ x) (ρ ∘ raw)
    (of_eq (successor_rename _ _ ρ) (carry hB))
    (of_eq (ForcingRawModalBody.existentialRecord_rename Reln Dom w z a f A B C b c d t L S j Child N (sv 6) Parent
      images opened cv sv ρ) (carry hExist))
    (of_eq (ForcingRawModalBody.data_rename _ _ _ _ _ _ _ _ _ _ _ _ x e) (move hOutputs1))
    (of_eq (ForcingDensityCode.compiled_rename Reln w a A B f j N D ρ) (carry hCompiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry hQuery)) hWeak
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (carry hProof))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hA1)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hA3)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hK)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hj))
    (of_eq (ForcingPreorderCode.rawData_rename Reln w z A1 A2 A3 f raw ρ) (carry hRaw))
    hPre' hSel' hUpdate' pPre'


set_option maxHeartbeats 3000000 in
/-- The original existential density step at every actual compiler and
forcing output of the common runtime. Both witnesses are eliminated internally. -/
theorem existential_step_from_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A))
    (hEx : Derives Γ (ForcingCodeStep.existential Reln Dom w z f j a A B C h n N)) :
    Derives Γ (transfer Reln w z a A B f b j T SNew (layout 3) N) := by
  let row : Fin 24 → Fin m := fun i => rows (i.castAdd 24)
  let H := ForcingMemberRows.leafFields row
  let G := layout 3
  let out := transfer Reln w z a A B f b j T SNew G N
  have hGlobal := Derives.conjL hr
  have hRows := Derives.conjL (.conjL hGlobal)
  have hBasis := Derives.conjL hRows
  have hRow := Derives.conjL (.conjR hRows)
  have hFresh := Derives.conjL (.conjR hGlobal)
  have hFreshInput := Derives.conjL hFresh
  have hz := Derives.conjL hFreshInput
  have hc := Derives.conjL (.conjR hFreshInput)
  have hImages := Derives.conjL (.conjR (.conjR hFreshInput))
  have hw := Derives.conjL (.conjL hImages)
  have hBig := Derives.conjL (.conjR (.conjL hImages))
  have hRaw := Derives.conjL (.conjR (.conjR (.conjR hFreshInput)))
  have hVar := Derives.conjL (.conjR hFresh)
  have hTerm := Derives.conjL (.conjR (.conjR hFresh))
  have hPre := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hFreshInput)))))
  have hAux := Derives.conjR hr
  have hj := Derives.conjL (.conjR hAux)
  have hUpdate := Derives.conjR (.conjR (.conjR hAux))
  have hSel := ForcingRelationWeakening.row_term test Reln w z A1 A2 A3 f b (Cr 0) R S (Refl 0)
    (Pre 0) (U0 0) raw (P 0) row hRow 1
  have hOne := Derives.conjL (.conjR hBasis)
  have hTwo := Derives.conjL (.conjR (.conjR hBasis))
  have hK := Derives.conjL (.conjR (.conjR (.conjR hBasis)))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjR hBasis))))
  have hThree := Derives.conjR (.conjL hGlobal)
  have hExtra := Derives.conjL (.conjR (.conjR hGlobal))
  have hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra (Pre 0) H layout) :=
    .conjR (.conjR (.conjR hGlobal))
  have hG := Derives.conjR (.conjL (.conjR (.conjR (.conjR hLayout))))
  have pPre := Derives.conjL (ForcingAtomicMono.layout_proofs hZ w z b Extra (Pre 0) H layout hw hz hExtra hLayout)
  refine eliminate_objects hZ 2 (fun r v =>
    (FormulaCodeRecursiveSyntax.singleFields 10 true (r w) (r a) (r z) (v 0) (r n)).conj
      ((ForcingCodeStep.read (r w) (r h) (v 0) (r A) (r f) (v 1)).conj
        (ForcingExistCode.compiled Reln Dom (r w) (r a) (r A) (r B) (r C) (r f) (r j) (v 1) (r N)))) hEx out ?_
  intro l Δ r v hZ1 lift hRecord
  have hEx1 := Derives.conjR (.conjR hRecord)
  apply of_eq (transfer_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ r).symm
  refine intro_transfer hZ1 Reln (r w) (r z) (r a) (r A) (r B) (r f) (r b) (r j) (r T) (r SNew) (r G) (r N) ?_
  intro l1 Δ1 s D E Parent hZ2 move hCompiled hQuery hParent pD
  let e := s ∘ r
  let child := s (v 1)
  let goal := implication test (e w) (e z) (e b) (e G) Parent
  have carry {F : Formula m} (p : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift p))
  have hEx2 := of_eq (ForcingExistCode.compiled_rename Reln Dom _ _ _ _ _ _ _ _ _ s) (move hEx1)
  refine eliminate_objects hZ2 8 (fun q cv =>
    ForcingExistCode.data Reln Dom (q (e w)) (q (e a)) (q (e A)) (q (e B)) (q (e C))
      (q (e f)) (q (e j)) (q child) (q (e N)) cv) (.conjR hEx2) goal ?_
  intro l2 Δ2 q cv hZ3 push hCV
  refine eliminate_objects hZ3 7 (fun u sv =>
    ForcingExistCode.shellData (u (q (e w))) (u (q (e a))) (u (q (e A))) (u (q (e B))) (u (q (e C)))
      (u (q (e f))) (u (cv 2)) (u (cv 3)) (u (cv 4)) (u (cv 5)) (u (cv 6)) (u (cv 7)) (u (q (e N))) sv)
    (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hCV))))))) (goal.rename q) ?_
  intro l3 Δ3 u sv hZ4 raise hShell
  let dmap := u ∘ q
  let g := dmap ∘ e
  have fromD {F : Formula l1} (p : Derives Δ1 F) : Derives Δ3 (F.rename dmap) :=
    of_eq (SourceAlgebra.rename_comp F q u) (raise (push p))
  have bring {F : Formula m} (p : Derives Γ F) : Derives Δ3 (F.rename g) :=
    of_eq (SourceAlgebra.rename_comp F e dmap) (fromD (carry p))
  have hCtor := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hShell)))))))
  have hFresh := ForcingFreshParentOpening.produce hZ4 (g w) (g z) (g a) (g f) (g A) (g b) (g (Cr 1))
    (g Big) (g (P 1 0)) (g T) (g SNew) (g N) (sv 6) (dmap Parent)
    (.conjI (of_eq (omega_rename _ g) (bring hw)) (.conjI (of_eq (empty_rename _ g) (bring hz))
      (.conjI (of_eq (successor_rename _ _ g) (bring hA)) (.conjI (of_eq (successor_rename _ _ g) (bring hc))
        (.conjI (of_eq (successor_rename _ _ g) (bring hBig))
          (.conjI (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ g) (bring hVar))
            (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ g) (bring hTerm))
              (.conjI hCtor (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ dmap) (fromD hParent))))))))))
  apply of_eq (SourceAlgebra.rename_comp goal q u).symm
  refine eliminate_objects hZ4 10 (fun σ vv =>
    ForcingFreshParentOpening.atImages (σ (g w)) (σ (g z)) (σ (g a)) (σ (g f)) (σ (g A)) (σ (g b))
      (σ (g (Cr 1))) (σ (g Big)) (σ (g (P 1 0))) (σ (g T)) (σ (g SNew)) (σ (g N)) (σ (sv 6)) (σ (dmap Parent)) vv)
    hFresh (goal.rename dmap) ?_
  intro l4 Δ4 σ vv hZ5 extend hAt
  let g1 := σ ∘ g
  refine eliminate_objects hZ5 9 (fun τ uu =>
    let ρ := τ ∘ g1
    ForcingFreshParentOpening.data (ρ w) (ρ z) (ρ a) (ρ f) (ρ A) (ρ b) (ρ (Cr 1)) (ρ Big)
      (ρ (P 1 0)) (ρ T) (ρ SNew) (ρ N) (τ (σ (sv 6))) (τ (σ (dmap Parent))) (τ ∘ vv) uu)
    hAt ((goal.rename dmap).rename σ) ?_
  intro l5 Δ5 τ uu hZ6 finish hOpen
  let last := τ ∘ σ
  let ρ := last ∘ g
  let toD := last ∘ dmap
  let cv1 := last ∘ u ∘ cv
  let sv1 := last ∘ sv
  have fromShell {F : Formula l3} (p : Derives Δ3 F) : Derives Δ5 (F.rename last) :=
    of_eq (SourceAlgebra.rename_comp F σ τ) (finish (extend p))
  have final {F : Formula m} (p : Derives Γ F) : Derives Δ5 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F g last) (fromShell (bring p))
  have finalD {F : Formula l1} (p : Derives Δ1 F) : Derives Δ5 (F.rename toD) :=
    of_eq (SourceAlgebra.rename_comp F dmap last) (fromShell (fromD p))
  have hCV1 := of_eq (ForcingExistCode.data_rename Reln Dom _ _ _ _ _ _ _ _ _ cv (last ∘ u))
    (of_eq (SourceAlgebra.rename_comp _ u last) (fromShell (raise hCV)))
  have hShell1 := of_eq (ForcingExistCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ sv last) (fromShell hShell)
  have hExist := ForcingRawModalBody.existential_at_records hZ6 Reln Dom
    (ρ w) (ρ z) (ρ a) (ρ f) (ρ A) (ρ B) (ρ C) (ρ b) (ρ (Cr 1)) (ρ Big) (ρ (P 1 0)) (ρ T) (ρ SNew)
    (ρ j) (toD child) (ρ N) (sv1 6) (toD Parent) (τ ∘ vv) uu cv1 sv1 hOpen hCV1 hShell1
  apply of_eq (by simp only [SourceAlgebra.rename_comp]; rfl)
  apply of_eq (implication_rename _ _ _ _ _ _ toD).symm
  exact existential_from_runtime_record hZ6 Reln Dom (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ C) (ρ f) (ρ j)
    (ρ N) (toD child) (ρ b) (ρ (Cr 1)) (ρ Big) (ρ (P 1 0)) (ρ T) (ρ SNew) (toD D) (toD E) (ρ G)
    (toD Parent) (ρ A1) (ρ A2) (ρ A3) (ρ K) (ρ R) (ρ S) (ρ (P 0 1)) (ρ (Pre 0)) (τ ∘ vv) uu cv1 sv1 (ρ ∘ raw)
    (of_eq (successor_rename _ _ ρ) (final hB)) hExist
    (of_eq (ForcingDensityCode.compiled_rename Reln _ _ _ _ _ _ _ _ toD) (finalD hCompiled))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ toD) (finalD hQuery))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (final hG))
    (of_eq (implication_rename _ _ _ _ _ _ toD) (finalD pD))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (final hOne)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (final hTwo))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (final hThree)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (final hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (final hK)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (final hj))
    (of_eq (ForcingPreorderCode.rawData_rename Reln w z A1 A2 A3 f raw ρ) (final hRaw))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (final hPre))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (final hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (final hUpdate))
    (of_eq (implication_rename _ _ _ _ _ _ ρ) (final pPre))


private def existentialInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Formula m :=
  (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
    A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout).conj
    ((successor A a).conj ((successor B A).conj
      (ForcingCodeStep.existential Reln Dom w z f j a A B C h n N)))

def existentialSentence {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Source.Sentence :=
  ((existentialInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N
    raw images Cr Refl Pre U0 P rows layout).imp (transfer Reln w z a A B f b j T SNew (layout 3) N)).close

theorem existential_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (existentialSentence Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra
        A B C h n N raw images Cr Refl Pre U0 P rows layout)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let F := existentialInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N
    raw images Cr Refl Pre U0 P rows layout
  let Γ := Context.add F (Source.SetLanguage.ZF.at m)
  have hF : Derives Γ F := .hyp (Or.inl rfl)
  have hRest := Derives.conjR hF
  exact existential_step_from_runtime (ZFContext.add (ZFContext.source_ZF m) F) Reln Dom
    w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C h n N raw images Cr Refl Pre U0 P rows layout
    (.conjL hF) (.conjL hRest) (.conjL (.conjR hRest)) (.conjR (.conjR hRest))



-- An independently generated compiler output is transported along the
-- equality supplied by the literal constructor computation law.
private theorem compiled_at_output {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z f j a n Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (ht : Derives Γ (formulaCode w n a z))
    (compare : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (V : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingCodeRecursion.compiled Reln Dom (r w) (r z) (r f) (r j) (r a) (r n) V) →
      Derives Δ (.equal V (r Q))) :
    Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n Q) := by
  refine eliminate_objects hZ 1 (fun r v => ForcingCodeRecursion.compiled Reln Dom
    (r w) (r z) (r f) (r j) (r a) (r n) (v 0)) (ForcingCodeTotal.total hZ Reln Dom w z f j a n hw hz hf hj ht) _ ?_
  intro l Δ r v hZ1 lift h
  let P := ForcingCodeRecursion.compiled Reln Dom (r w).castSucc (r z).castSucc (r f).castSucc
    (r j).castSucc (r a).castSucc (r n).castSucc (Fin.last l)
  have result : Derives Δ (ForcingCodeRecursion.compiled Reln Dom (r w) (r z) (r f) (r j) (r a) (r n) (r Q)) :=
    of_eq (by simp only [P, Formula.instantiate, ForcingCodeRecursion.compiled_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq])
      (.eqSubst P (compare r (v 0) hZ1 lift h)
        (of_eq (by simp only [P, Formula.instantiate, ForcingCodeRecursion.compiled_rename, Fin.lastCases_last,
          Fin.lastCases_castSucc, id_eq]) h))
  exact of_eq (ForcingCodeRecursion.compiled_rename Reln Dom w z f j a n Q r).symm result

-- Construct a source NEG or EX over the actual source child, then show
-- that its compilation is the already recorded normalization output.
private theorem with_unary_source {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (binder : Bool) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z f j a A B C x X Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (ht : Derives Γ (FormulaCodeBranchSyntax.singleTypes binder w a z x))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j (if binder then A else a) x X))
    (hQ : Derives Γ (ForcingCodeUnary.output (if binder then 2 else 0) Reln Dom w a A B C f j X Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (n : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (formulaCode (r w) n (r a) (r z)) →
      Derives Δ (ForcingCodeRecursion.compiled Reln Dom (r w) (r z) (r f) (r j) (r a) n (r Q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let tag := if binder then 10 else 4
  have hFiber : Derives Γ (FormulaCodeConstructSyntax.typedFiber 1 tag w (fun _ => x) a z) := by
    cases binder
    · exact FormulaCodeConstructors.negation hZ w a z x hw ht
    · exact FormulaCodeConstructors.existential hZ w a z x hw ht
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 1 tag (r w) (fun _ => r x) (v 0) (r a) (r z)))
    (FormulaCodeConstruct.exists_of_fiber 1 tag w (fun _ => x) a z hFiber) out ?_
  intro l Δ r v hZ1 lift hT
  have hSource := Derives.conjR (.conjR hT)
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  apply use r (v 0) hZ1 lift hSource
  refine compiled_at_output hZ1 Reln Dom (r w) (r z) (r f) (r j) (r a) (v 0) (r Q)
    hw1 (of_eq (empty_rename _ r) (lift hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hj)) hSource ?_
  intro l1 Ξ s V hZ2 move hV
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hn : Derives Ξ (.mem (s (v 0)) (ρ w)) := move (.conjL hT)
  have hCtor := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ s) (move (.conjL (.conjR hT)))
  have hY := of_eq (ForcingCodeUnary.output_rename _ Reln Dom _ _ _ _ _ _ _ _ _ ρ) (carry hQ)
  have hChild : Derives Ξ (ForcingCodeRecursion.compiled Reln Dom (ρ w) (ρ z) (ρ f) (ρ j)
      (if binder then ρ A else ρ a) (ρ x) (ρ X)) := by
    cases binder <;> exact of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (carry hX)
  have hOut := ForcingCodeUnary.unary hZ2 (if binder then 2 else 0) Reln Dom
    (ρ w) (ρ z) (ρ f) (ρ j) (ρ a) (ρ A) (ρ B) (ρ C) (s (v 0)) V (ρ x) (ρ X) hw2 hn
    (of_eq (successor_rename _ _ ρ) (carry hA)) (of_eq (successor_rename _ _ ρ) (carry hB))
    (of_eq (successor_rename _ _ ρ) (carry hC))
    (by cases binder <;> exact hCtor) hV (by cases binder <;> exact hChild)
  cases binder
  · exact ForcingNegCode.unique hZ2 Reln (ρ w) (ρ a) (ρ A) (ρ f) (ρ j) (ρ X) V (ρ Q) hw2 hOut hY
  · exact ForcingExistCode.unique hZ2 Reln Dom (ρ w) (ρ a) (ρ A) (ρ B) (ρ C) (ρ f) (ρ j) (ρ X) V (ρ Q) hw2 hOut hY

private theorem with_conjoined_source {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z f j a A B C x y X Y Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hx : Derives Γ (formulaCode w x a z)) (hy : Derives Γ (formulaCode w y a z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a x X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a y Y))
    (hQ : Derives Γ (binaryCode 0 w X Y Q)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (n : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (formulaCode (r w) n (r a) (r z)) →
      Derives Δ (ForcingCodeRecursion.compiled Reln Dom (r w) (r z) (r f) (r j) (r a) n (r Q)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r w)).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (r x) (r y)) (v 0) (r a) (r z)))
    (ForcingProofContext.and_exists hZ w a z x y hw hx hy) out ?_
  intro l Δ r v hZ1 lift hT
  have hSource := Derives.conjR (.conjR hT)
  apply use r (v 0) hZ1 lift hSource
  refine compiled_at_output hZ1 Reln Dom (r w) (r z) (r f) (r j) (r a) (v 0) (r Q)
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hj)) hSource ?_
  intro l1 Ξ s V hZ2 move hV
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hn : Derives Ξ (.mem (s (v 0)) (ρ w)) := move (.conjL hT)
  have hCtor : Derives Δ (binaryCode 0 (r w) (r x) (r y) (v 0)) := .conjL (.conjR hT)
  have hOut := ForcingCodeBinary.binary hZ2 0 Reln Dom (ρ w) (ρ z) (ρ f) (ρ j) (ρ a) (ρ A) (ρ B) (ρ C)
    (s (v 0)) V (ρ x) (ρ y) (ρ X) (ρ Y) hw2 hn
    (of_eq (successor_rename _ _ ρ) (carry hA)) (of_eq (successor_rename _ _ ρ) (carry hB))
    (of_eq (successor_rename _ _ ρ) (carry hC))
    (of_eq (binaryCode_rename _ _ _ _ _ s) (move hCtor)) hV
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (carry hX))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (carry hY))
  exact SyntaxLogicalFields.binary_unique hZ2 0 (ρ w) (ρ X) (ρ Y) V (ρ Q) hw2 (.conjL hOut)
    (of_eq (binaryCode_rename _ _ _ _ _ ρ) (carry hQ))



private structure DensityFrame (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  f : Fin m
  j : Fin m
  b : Fin m
  Big : Fin m
  R : Fin m
  S : Fin m
  T : Fin m
  SOld : Fin m
  SNew : Fin m
  A1 : Fin m
  A2 : Fin m
  A3 : Fin m
  K : Fin m
  Extra : Fin m
  A : Fin m
  B : Fin m
  C : Fin m
  raw : Fin 16 → Fin m
  images : Fin 10 → Fin m
  Cr : Fin 2 → Fin m
  Refl : Fin 2 → Fin m
  Pre : Fin 2 → Fin m
  U0 : Fin 2 → Fin m
  P : Fin 2 → Fin 3 → Fin m
  rows : Fin 48 → Fin m
  layout : Fin 6 → Fin m

private def DensityFrame.map {m l} (p : DensityFrame m) (r : Fin m → Fin l) : DensityFrame l :=
  ⟨r p.w,r p.z,r p.a,r p.f,r p.j,r p.b,r p.Big,r p.R,r p.S,r p.T,r p.SOld,r p.SNew,
    r p.A1,r p.A2,r p.A3,r p.K,r p.Extra,r p.A,r p.B,r p.C,r ∘ p.raw,r ∘ p.images,r ∘ p.Cr,
    r ∘ p.Refl,r ∘ p.Pre,r ∘ p.U0,fun i => r ∘ p.P i,r ∘ p.rows,r ∘ p.layout⟩

private def DensityFrame.runtime {k m} (p : DensityFrame m) (Reln : Formula (k+2)) : Formula m :=
  ForcingRawModalBody.globalModalInput test Reln p.w p.z p.a p.f p.j p.b p.Big p.R p.S p.T p.SOld p.SNew
    p.A1 p.A2 p.A3 p.K p.Extra p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P p.rows p.layout

private theorem DensityFrame.runtime_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2)) (r : Fin m → Fin l) :
    (p.runtime Reln).rename r = (p.map r).runtime Reln :=
  ForcingRawModalBody.globalModalInput_rename test Reln p.w p.z p.a p.f p.j p.b p.Big p.R p.S p.T p.SOld p.SNew
    p.A1 p.A2 p.A3 p.K p.Extra p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P p.rows p.layout r

private def DensityFrame.transfer {k m} (p : DensityFrame m) (Reln : Formula (k+2)) (Q : Fin m) : Formula m :=
  _root_.PPAC.Migration.ForcingSourceDensity.transfer Reln p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew (p.layout 3) Q

private theorem DensityFrame.transfer_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2)) (Q : Fin m) (r : Fin m → Fin l) :
    (p.transfer Reln Q).rename r = (p.map r).transfer Reln (r Q) :=
  _root_.PPAC.Migration.ForcingSourceDensity.transfer_rename Reln p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew (p.layout 3) Q r

private structure DensityInputs {k m} (Γ : Context m) (Reln : Formula (k+2)) (p : DensityFrame m) : Prop where
  zf : ZFContext.Evidence Γ
  runtime : Derives Γ (p.runtime Reln)
  omega : Derives Γ (omega p.w)
  zero : Derives Γ (empty p.z)
  background : Derives Γ (formulaCode p.w (p.layout 3) p.z p.b)
  free : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) p.f)
  selected : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) p.j)
  first : Derives Γ (successor p.A p.a)
  second : Derives Γ (successor p.B p.A)
  third : Derives Γ (successor p.C p.B)

private theorem DensityInputs.map {k m l} {Γ : Context m} {Δ : Context l} {Reln : Formula (k+2)}
    {p : DensityFrame m} (h : DensityInputs Γ Reln p) (r : Fin m → Fin l)
    (hZ : ZFContext.Evidence Δ) (lift : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    DensityInputs Δ Reln (p.map r) :=
  ⟨hZ, of_eq (p.runtime_rename Reln r) (lift h.runtime),
    of_eq (omega_rename _ r) (lift h.omega), of_eq (empty_rename _ r) (lift h.zero),
    of_eq (formulaCode_rename _ _ _ _ r) (lift h.background),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.free),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.selected),
    of_eq (successor_rename _ _ r) (lift h.first), of_eq (successor_rename _ _ r) (lift h.second),
    of_eq (successor_rename _ _ r) (lift h.third)⟩

private theorem negative_at_frame {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n X Q : Fin m)
    (ht : Derives Γ (formulaCode p.w n p.a p.z))
    (hc : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a n X))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j X Q)) :
    Derives Γ (p.transfer Reln Q) :=
  negative_density h.zf Reln Dom p.w p.z p.a p.f p.j p.b p.Big p.R p.S p.T p.SOld p.SNew
    p.A1 p.A2 p.A3 p.K p.Extra p.A p.B n Q X p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P p.rows p.layout
    h.runtime h.first h.second ht hc hNeg

private theorem negative_conjunction {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (x y X Y K Q : Fin m)
    (hx : Derives Γ (formulaCode p.w x p.a p.z)) (hy : Derives Γ (formulaCode p.w y p.a p.z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a x X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a y Y))
    (hAnd : Derives Γ (binaryCode 0 p.w X Y K))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j K Q)) :
    Derives Γ (p.transfer Reln Q) := by
  refine with_conjoined_source h.zf Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C x y X Y K
    h.omega h.zero h.free h.selected h.first h.second h.third hx hy hX hY hAnd (p.transfer Reln Q) ?_
  intro l Δ r n hZ lift hType hComp
  exact of_eq (p.transfer_rename Reln Q r).symm
    (negative_at_frame (h.map r hZ lift) Dom n (r K) (r Q) hType hComp
      (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ r) (lift hNeg)))

private theorem implication_from_normalization {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (x y X Y U K Q : Fin m)
    (hx : Derives Γ (formulaCode p.w x p.a p.z)) (hy : Derives Γ (formulaCode p.w y p.a p.z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a x X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a y Y))
    (hInner : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j Y U))
    (hAnd : Derives Γ (binaryCode 0 p.w X U K))
    (hOuter : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j K Q)) :
    Derives Γ (p.transfer Reln Q) := by
  have ty : Derives Γ (FormulaCodeBranchSyntax.singleTypes false p.w p.a p.z y) :=
    .conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ hy)) hy
  refine with_unary_source h.zf false Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C y Y U
    h.omega h.zero h.free h.selected h.first h.second h.third ty hY hInner (p.transfer Reln Q) ?_
  intro l Δ r n hZ lift hType hComp
  exact of_eq (p.transfer_rename Reln Q r).symm
    (negative_conjunction (h.map r hZ lift) Dom (r x) n (r X) (r U) (r K) (r Q)
      (of_eq (formulaCode_rename _ _ _ _ r) (lift hx)) hType
      (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX)) hComp
      (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hAnd))
      (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ r) (lift hOuter)))


private theorem implication_density {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (x y X Y Q : Fin m)
    (hx : Derives Γ (formulaCode p.w x p.a p.z)) (hy : Derives Γ (formulaCode p.w y p.a p.z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a x X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a y Y))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln p.w p.a p.A p.f p.j X Y Q)) :
    Derives Γ (p.transfer Reln Q) := by
  refine eliminate_objects h.zf 2 (fun r v => let q := p.map r
    (ForcingNegCode.compiled Reln q.w q.a q.A q.f q.j (r Y) (v 0)).conj
      ((FormulaCodeConstructSyntax.typedAt 2 5 q.w (SyntaxAtomSyntax.two (r X) (v 0)) (v 1) q.a q.f).conj
        (ForcingNegCode.compiled Reln q.w q.a q.A q.f q.j (v 1) (r Q)))) hImp (p.transfer Reln Q) ?_
  intro l Δ r v hZ lift hd
  exact of_eq (p.transfer_rename Reln Q r).symm
    (implication_from_normalization (h.map r hZ lift) Dom (r x) (r y) (r X) (r Y) (v 0) (v 1) (r Q)
      (of_eq (formulaCode_rename _ _ _ _ r) (lift hx)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hy))
      (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX))
      (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hY))
      (.conjL hd) (.conjL (.conjL (.conjR hd))) (.conjR (.conjR hd)))

private theorem disjunction_density {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (x y X Y Q : Fin m)
    (hx : Derives Γ (formulaCode p.w x p.a p.z)) (hy : Derives Γ (formulaCode p.w y p.a p.z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a x X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a y Y))
    (hOr : Derives Γ (ForcingLogicalCode.binary 1 Reln p.w p.a p.A p.f p.j X Y Q)) :
    Derives Γ (p.transfer Reln Q) := by
  refine eliminate_objects h.zf 3 (fun r v => let q := p.map r
    (ForcingNegCode.compiled Reln q.w q.a q.A q.f q.j (r X) (v 0)).conj
      ((ForcingNegCode.compiled Reln q.w q.a q.A q.f q.j (r Y) (v 1)).conj
        ((FormulaCodeConstructSyntax.typedAt 2 5 q.w (SyntaxAtomSyntax.two (v 0) (v 1)) (v 2) q.a q.f).conj
          (ForcingNegCode.compiled Reln q.w q.a q.A q.f q.j (v 2) (r Q))))) hOr (p.transfer Reln Q) ?_
  intro l Δ r v hZ lift hd
  let q := p.map r
  have h1 := h.map r hZ lift
  have hx1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hx)
  have ty : Derives Δ (FormulaCodeBranchSyntax.singleTypes false q.w q.a q.z (r x)) :=
    .conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ hx1)) hx1
  apply of_eq (p.transfer_rename Reln Q r).symm
  refine with_unary_source hZ false Reln Dom q.w q.z q.f q.j q.a q.A q.B q.C (r x) (r X) (v 0)
    h1.omega h1.zero h1.free h1.selected h1.first h1.second h1.third ty
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX))
    (.conjL hd) (q.transfer Reln (r Q)) ?_
  intro l1 Ξ s n hZ2 move hType hComp
  let ρ := s ∘ r
  have carry {F : Formula m} (hp : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hp))
  have tail := Derives.conjR hd
  exact of_eq (q.transfer_rename Reln (r Q) s).symm
    (implication_from_normalization (h1.map s hZ2 move) Dom n (ρ y) (s (v 0)) (ρ Y) (s (v 1)) (s (v 2)) (ρ Q)
      hType (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hy)) hComp
      (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (carry hY))
      (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ s) (move (.conjL tail)))
      (of_eq (binaryCode_rename _ _ _ _ _ s) (move (.conjL (.conjL (.conjR tail)))))
      (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ s) (move (.conjR (.conjR tail)))))

private theorem biconditional_density {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (x y X Y Q : Fin m)
    (hx : Derives Γ (formulaCode p.w x p.a p.z)) (hy : Derives Γ (formulaCode p.w y p.a p.z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a x X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a y Y))
    (hIff : Derives Γ (ForcingLogicalCode.binary 3 Reln p.w p.a p.A p.f p.j X Y Q)) :
    Derives Γ (p.transfer Reln Q) := by
  refine eliminate_objects h.zf 2 (fun r v => let q := p.map r
    (ForcingLogicalCode.binary 2 Reln q.w q.a q.A q.f q.j (r X) (r Y) (v 0)).conj
      ((ForcingLogicalCode.binary 2 Reln q.w q.a q.A q.f q.j (r Y) (r X) (v 1)).conj
        (FormulaCodeConstructSyntax.typedAt 2 5 q.w (SyntaxAtomSyntax.two (v 0) (v 1)) (r Q) q.a q.f)))
    hIff (p.transfer Reln Q) ?_
  intro l Δ r v hZ lift hd
  let q := p.map r
  have h1 := h.map r hZ lift
  have hx1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hx)
  have hy1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hy)
  have hX1 := of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX)
  have hY1 := of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hY)
  have left := implication_density h1 Dom (r x) (r y) (r X) (r Y) (v 0) hx1 hy1 hX1 hY1 (.conjL hd)
  have right := implication_density h1 Dom (r y) (r x) (r Y) (r X) (v 1) hy1 hx1 hY1 hX1 (.conjL (.conjR hd))
  exact of_eq (p.transfer_rename Reln Q r).symm
    (conjunction hZ Reln q.w q.z q.a q.A q.B q.f q.b q.j q.T q.SNew (q.layout 3) (r Q) (v 0) (v 1)
      h1.omega h1.zero h1.first h1.second h1.background (.conjL (.conjR (.conjR hd))) left right)

private theorem universal_density {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (x X Q : Fin m)
    (hx : Derives Γ (formulaCode p.w x p.A p.z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.A x X))
    (hAll : Derives Γ (ForcingLogicalCode.universal Reln Dom p.w p.a p.A p.B p.C p.f p.j X Q)) :
    Derives Γ (p.transfer Reln Q) := by
  have he := (ZFContext.arithmetic h.zf).base.extensionality
  have hCtx := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ hx)
  have hBn := OmegaStructureAlgebra.successor_member p.w p.B p.A he h.omega (.conjL hCtx) h.second
  have hCn := OmegaStructureAlgebra.successor_member p.w p.C p.B he h.omega hBn h.third
  refine eliminate_objects h.zf 2 (fun r v => let q := p.map r
    (ForcingNegCode.compiled Reln q.w q.A q.B q.f q.j (r X) (v 0)).conj
      ((ForcingExistCode.compiled Reln Dom q.w q.a q.A q.B q.C q.f q.j (v 0) (v 1)).conj
        (ForcingNegCode.compiled Reln q.w q.a q.A q.f q.j (v 1) (r Q)))) hAll (p.transfer Reln Q) ?_
  intro l Δ r v hZ lift hd
  let q := p.map r
  have h1 := h.map r hZ lift
  have hCn1 : Derives Δ (.mem q.C q.w) := lift hCn
  apply of_eq (p.transfer_rename Reln Q r).symm
  refine InternalProofTemplates.eliminate_successor hZ q.w q.C h1.omega hCn1 (q.transfer Reln (r Q)) ?_
  intro l1 Ξ s D hZ2 move hD
  let u := q.map s
  let ρ := s ∘ r
  have h2 := h1.map s hZ2 move
  have carry {F : Formula m} (hp : Derives Γ F) : Derives Ξ (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hp))
  have hx2 := of_eq (formulaCode_rename _ _ _ _ ρ) (carry hx)
  have ty : Derives Ξ (FormulaCodeBranchSyntax.singleTypes false u.w u.A u.z (ρ x)) :=
    .conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ hx2)) hx2
  apply of_eq (q.transfer_rename Reln (r Q) s).symm
  refine with_unary_source hZ2 false Reln Dom u.w u.z u.f u.j u.A u.B u.C D (ρ x) (ρ X) (s (v 0))
    h2.omega h2.zero h2.free h2.selected h2.second h2.third hD ty
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (carry hX))
    (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ s) (move (.conjL hd)))
    (u.transfer Reln (ρ Q)) ?_
  intro l2 Ω t ny hZ3 carry2 hNy hNeg
  let w := u.map t
  let m := t ∘ s
  have h3 := h2.map t hZ3 carry2
  have from1 {F : Formula l} (hp : Derives Δ F) : Derives Ω (F.rename m) :=
    of_eq (SourceAlgebra.rename_comp F s t) (carry2 (move hp))
  have hwTrans := OmegaStructureInduction.omega_transitive w.w (ZFContext.separation hZ3 OmegaStructureSyntax.subsetMatrix) h3.omega
  have hANat := Derives.conjL (.conjR (FormulaCodeProperties.guards _ _ _ _ hNy))
  have hSubset := Derives.impE (OmegaStructureSyntax.transitive_at w.w w.A hwTrans) hANat
  have aNat := Derives.impE (RestrictionSyntax.subset_at w.A w.w w.a hSubset)
    (InsertLogic.new_member w.A w.a w.a h3.first)
  have tyEx : Derives Ω (FormulaCodeBranchSyntax.singleTypes true w.w w.a w.z ny) :=
    .conjI (.conjI aNat (.conjR (.conjR (FormulaCodeProperties.guards _ _ _ _ hNy))))
      (FormulaCodeRecursiveSyntax.intro_advanced _ _ _ _ _ h3.first hNy)
  have hEx := of_eq (ForcingExistCode.compiled_rename Reln Dom _ _ _ _ _ _ _ _ _ m) (from1 (.conjL (.conjR hd)))
  have hOuter := of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ m) (from1 (.conjR (.conjR hd)))
  apply of_eq (u.transfer_rename Reln (ρ Q) t).symm
  refine with_unary_source hZ3 true Reln Dom w.w w.z w.f w.j w.a w.A w.B w.C ny (m (v 0)) (m (v 1))
    h3.omega h3.zero h3.free h3.selected h3.first h3.second h3.third tyEx hNeg hEx (w.transfer Reln (m (r Q))) ?_
  intro l3 Φ e ne hZ4 carry3 hNe hComp
  exact of_eq (w.transfer_rename Reln (m (r Q)) e).symm
    (negative_at_frame (h3.map e hZ4 carry3) Dom ne (e (m (v 1))) (e (m (r Q))) hNe hComp
      (of_eq (ForcingNegCode.compiled_rename Reln _ _ _ _ _ _ _ e) (carry3 hOuter)))



private theorem normalized_binary_step {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (kind : Fin 3) (g n Q : Fin m)
    (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hg : Derives Γ (ForcingCodeRecursion.graph Reln Dom p.w p.z p.f p.j g n))
    (hCase : Derives Γ (ForcingCodeStep.binary kind.succ Reln p.w p.z p.f p.j p.a p.A p.B p.C g n Q)) :
    Derives Γ (p.transfer Reln Q) := by
  refine eliminate_objects h.zf 4 (fun r v => let q := p.map r
    ForcingCodeStep.binaryData kind.succ Reln q.w q.z q.f q.j q.a q.A q.B q.C
      (r g) (r n) (r Q) (v 0) (v 1) (v 2) (v 3)) hCase (p.transfer Reln Q) ?_
  intro l Δ r v hZ lift hd
  let q := p.map r
  have h1 := h.map r hZ lift
  have ho := of_eq (OrdinalSyntax.ordinal_rename _ r) (lift hn)
  have graph := of_eq (ForcingCodeRecursion.graph_rename Reln Dom _ _ _ _ _ _ r) (lift hg)
  have fields := Derives.conjR (.conjL hd)
  have hX := ForcingCodeRecursion.read_to_compiled hZ Reln Dom q.w q.z q.f q.j (r g) (r n) q.a
    (v 0) (v 2) ho (.conjL fields) graph (.conjL (.conjR hd))
  have hY := ForcingCodeRecursion.read_to_compiled hZ Reln Dom q.w q.z q.f q.j (r g) (r n) q.a
    (v 1) (v 3) ho (.conjL (.conjR fields)) graph (.conjL (.conjR (.conjR hd)))
  have hx := Derives.conjL (.conjR (.conjR fields))
  have hy := Derives.conjR (.conjR (.conjR fields))
  have norm := Derives.conjR (.conjR (.conjR hd))
  apply of_eq (p.transfer_rename Reln Q r).symm
  have hc : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact disjunction_density h1 Dom (v 0) (v 1) (v 2) (v 3) (r Q) hx hy hX hY norm
  · exact implication_density h1 Dom (v 0) (v 1) (v 2) (v 3) (r Q) hx hy hX hY norm
  · exact biconditional_density h1 Dom (v 0) (v 1) (v 2) (v 3) (r Q) hx hy hX hY norm

private theorem normalized_universal_step {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (g n Q : Fin m)
    (hn : Derives Γ (OrdinalSyntax.ordinal n))
    (hg : Derives Γ (ForcingCodeRecursion.graph Reln Dom p.w p.z p.f p.j g n))
    (ht : Derives Γ (formulaCode p.w n p.a p.z))
    (hCase : Derives Γ (ForcingCodeStep.universal Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C g n Q)) :
    Derives Γ (p.transfer Reln Q) := by
  refine eliminate_objects h.zf 2 (fun r v => let q := p.map r
    (FormulaCodeRecursiveSyntax.singleFields 9 true q.w q.a q.z (v 0) (r n)).conj
      ((ForcingCodeStep.read q.w (r g) (v 0) q.A q.f (v 1)).conj
        (ForcingLogicalCode.universal Reln Dom q.w q.a q.A q.B q.C q.f q.j (v 1) (r Q))))
    hCase (p.transfer Reln Q) ?_
  intro l Δ r v hZ lift hd
  let q := p.map r
  have h1 := h.map r hZ lift
  have ho := of_eq (OrdinalSyntax.ordinal_rename _ r) (lift hn)
  have graph := of_eq (ForcingCodeRecursion.graph_rename Reln Dom _ _ _ _ _ _ r) (lift hg)
  have hx := Derives.conjR (.impE (.conjL (FormulaCodeKnownLogical.quantified_iff hZ true
    q.w q.a q.z (v 0) (r n) q.A h1.omega (.conjL (.conjL hd)) h1.first))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift ht)))
  have hX := ForcingCodeRecursion.read_to_compiled hZ Reln Dom q.w q.z q.f q.j (r g) (r n) q.A
    (v 0) (v 1) ho (.conjL (.conjR (.conjL hd))) graph (.conjL (.conjR hd))
  exact of_eq (p.transfer_rename Reln Q r).symm
    (universal_density h1 Dom (v 0) (v 1) (r Q) hx hX (.conjR (.conjR hd)))


private def DensityFrame.compiled {k m} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (n Q : Fin m) : Formula m :=
  ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a n Q

private def DensityFrame.property {k m} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (n : Fin m) : Formula m :=
  atSource Reln Dom p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew (p.layout 3) n

private def DensityFrame.lower {k m} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (n : Fin m) : Formula m :=
  below Reln Dom p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew (p.layout 3) n

private theorem DensityFrame.property_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (n : Fin m) (r : Fin m → Fin l) : (p.property Reln Dom n).rename r = (p.map r).property Reln Dom (r n) :=
  atSource_rename Reln Dom p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew (p.layout 3) n r

private theorem DensityFrame.lower_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (n : Fin m) (r : Fin m → Fin l) : (p.lower Reln Dom n).rename r = (p.map r).lower Reln Dom (r n) :=
  below_rename Reln Dom p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew (p.layout 3) n r

private theorem DensityFrame.compiled_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (n Q : Fin m) (r : Fin m → Fin l) : (p.compiled Reln Dom n Q).rename r = (p.map r).compiled Reln Dom (r n) (r Q) :=
  ForcingCodeRecursion.compiled_rename Reln Dom p.w p.z p.f p.j p.a n Q r

private theorem DensityFrame.map_comp {m l d} (p : DensityFrame m) (r : Fin m → Fin l) (s : Fin l → Fin d) :
    (p.map r).map s = p.map (s ∘ r) := by cases p; rfl

private theorem DensityFrame.map_id {m} (p : DensityFrame m) : p.map id = p := by cases p; rfl

private theorem DensityInputs.add {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (F : Formula m) : DensityInputs (Context.add F Γ) Reln p :=
  ⟨ZFContext.add h.zf F, SourceLogic.add h.runtime F, SourceLogic.add h.omega F, SourceLogic.add h.zero F,
    SourceLogic.add h.background F, SourceLogic.add h.free F, SourceLogic.add h.selected F,
    SourceLogic.add h.first F, SourceLogic.add h.second F, SourceLogic.add h.third F⟩

private theorem apply_source_density {k m} {Γ : Context m} (p : DensityFrame m)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (n Q : Fin m)
    (h : Derives Γ (p.property Reln Dom n)) (ht : Derives Γ (formulaCode p.w n p.a p.z))
    (hc : Derives Γ (p.compiled Reln Dom n Q)) : Derives Γ (p.transfer Reln Q) := by
  have hs : Derives Γ ((p.compiled Reln Dom n Q).imp (p.transfer Reln Q)) :=
    of_eq (by simp only [DensityFrame.compiled, DensityFrame.transfer, Formula.instantiate, Formula.rename,
      ForcingCodeRecursion.compiled_rename, transfer_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq])
      (Derives.allE Q (.impE h ht))
  exact .impE hs hc

private theorem density_atom_at {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (equality : Bool) (n Q sym x y : Fin m)
    (ht : Derives Γ (formulaCode p.w n p.a p.z)) (hc : Derives Γ (p.compiled Reln Dom n Q))
    (ha : Derives Γ (ForcingSourceMono.atomAt equality p.w p.a p.z sym x y n)) :
    Derives Γ (p.transfer Reln Q) :=
  apply_source_density p Reln Dom n Q
    (atomic_step_from_runtime h.zf equality Reln Dom p.w p.z p.a p.f p.j p.b p.Big p.R p.S p.T p.SOld p.SNew
      p.A1 p.A2 p.A3 p.K p.Extra p.A p.B p.C n sym x y p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P p.rows p.layout
      h.runtime h.first h.second h.third ha) ht hc

private theorem density_atom {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n Q : Fin m)
    (ht : Derives Γ (formulaCode p.w n p.a p.z)) (hc : Derives Γ (p.compiled Reln Dom n Q))
    (ha : Derives Γ (SyntaxAtomSyntax.atomic p.w p.a p.z n)) :
    Derives Γ (p.transfer Reln Q) := by
  have constant (truth : Bool) :
      Derives Γ ((SyntaxAtomSyntax.nullary truth p.w p.a p.z n).imp (p.transfer Reln Q)) := by
    apply Derives.impI
    let F := SyntaxAtomSyntax.nullary truth p.w p.a p.z n
    have hF : Derives (Context.add F Γ) F := .hyp (Or.inl rfl)
    have h1 := h.add F
    cases truth
    · exact falsum_step_from_runtime h1.zf Reln Dom p.w p.z p.a p.f p.j p.b p.Big p.R p.S p.T p.SOld p.SNew
        p.A1 p.A2 p.A3 p.K p.Extra p.A p.B p.C n Q p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P p.rows p.layout
        h1.runtime h1.first h1.second h1.third (SourceLogic.add ht F) (.conjR hF) (SourceLogic.add hc F)
    · exact truth_step h1.zf Reln Dom p.w p.z p.a p.A p.B p.C p.f p.b p.j p.T p.SNew (p.layout 3) n Q
        h1.omega h1.zero h1.first h1.second h1.third (SourceLogic.add ht F) h1.background
        (.conjR hF) (SourceLogic.add hc F)
  have member : Derives Γ ((SyntaxAtomSyntax.membership p.w p.a p.z n).imp (p.transfer Reln Q)) := by
    apply Derives.impI
    let F := SyntaxAtomSyntax.membership p.w p.a p.z n
    let Δ := Context.add F Γ
    have hF : Derives Δ F := .hyp (Or.inl rfl)
    have h1 := h.add F
    refine eliminate_objects h1.zf 3 (fun r v => SyntaxAtomSyntax.memberAt (r p.w) (r p.a) (r p.z)
      (v 0) (v 1) (v 2) (r n)) (.conjR hF) (p.transfer Reln Q) ?_
    intro l Ξ r v hZ lift hd
    exact of_eq (p.transfer_rename Reln Q r).symm
      (density_atom_at (h1.map r hZ lift) Dom false (r n) (r Q) (v 0) (v 1) (v 2)
        (of_eq (formulaCode_rename _ _ _ _ r) (lift (SourceLogic.add ht F)))
        (of_eq (p.compiled_rename Reln Dom n Q r) (lift (SourceLogic.add hc F))) hd)
  have equality : Derives Γ ((SyntaxAtomSyntax.equality p.w p.a p.z n).imp (p.transfer Reln Q)) := by
    apply Derives.impI
    let F := SyntaxAtomSyntax.equality p.w p.a p.z n
    let Δ := Context.add F Γ
    have hF : Derives Δ F := .hyp (Or.inl rfl)
    have h1 := h.add F
    refine eliminate_objects h1.zf 2 (fun r v => SyntaxAtomSyntax.equalAt (r p.w) (r p.a) (r p.z)
      (v 0) (v 1) (r n)) (.conjR hF) (p.transfer Reln Q) ?_
    intro l Ξ r v hZ lift hd
    exact of_eq (p.transfer_rename Reln Q r).symm
      (density_atom_at (h1.map r hZ lift) Dom true (r n) (r Q) (r p.z) (v 0) (v 1)
        (of_eq (formulaCode_rename _ _ _ _ r) (lift (SourceLogic.add ht F)))
        (of_eq (p.compiled_rename Reln Dom n Q r) (lift (SourceLogic.add hc F))) hd)
  exact .impE (FormulaCodeCaseLogic.disj_imp (FormulaCodeCaseLogic.disj_imp (constant false) (constant true))
    (FormulaCodeCaseLogic.disj_imp member equality)) ha

private theorem density_from_cases {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (g n Q : Fin m)
    (ho : Derives Γ (OrdinalSyntax.ordinal n))
    (hg : Derives Γ (ForcingCodeRecursion.graph Reln Dom p.w p.z p.f p.j g n))
    (hi : Derives Γ (p.lower Reln Dom n))
    (ht : Derives Γ (formulaCode p.w n p.a p.z)) (hQ : Derives Γ (p.compiled Reln Dom n Q))
    (hc : Derives Γ (ForcingCodeStep.cases Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C g n Q)) :
    Derives Γ (p.transfer Reln Q) := by
  let binary := fun kind => ForcingCodeStep.binary kind Reln p.w p.z p.f p.j p.a p.A p.B p.C g n Q
  have atom : Derives Γ (((SyntaxAtomSyntax.atomic p.w p.a p.z n).conj (ForcingAtomCode.compiled Reln p.w p.a p.z n Q)).imp
      (p.transfer Reln Q)) := by
    apply Derives.impI
    exact density_atom (h.add _) Dom n Q (SourceLogic.add ht _) (SourceLogic.add hQ _) (.conjL (.hyp (Or.inl rfl)))
  have neg : Derives Γ ((ForcingCodeStep.negative Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C g n Q).imp
      (p.transfer Reln Q)) := by
    apply Derives.impI
    have h1 := h.add (ForcingCodeStep.negative Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C g n Q)
    exact negative_step_from_runtime h1.zf Reln Dom p.w p.z p.a p.f p.j p.b p.Big p.R p.S p.T p.SOld p.SNew
      p.A1 p.A2 p.A3 p.K p.Extra p.A p.B p.C g n Q p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P p.rows p.layout
      h1.runtime h1.first h1.second (SourceLogic.add ho _) (SourceLogic.add hg _) (.hyp (Or.inl rfl))
  have conj : Derives Γ ((binary 0).imp (p.transfer Reln Q)) := by
    apply Derives.impI
    have h1 := h.add (binary 0)
    exact conjunction_step h1.zf Reln Dom p.w p.z p.a p.A p.B p.C p.f p.b p.j p.T p.SNew (p.layout 3) g n Q
      h1.omega h1.zero h1.first h1.second h1.background (SourceLogic.add ho _) (SourceLogic.add hg _)
      (SourceLogic.add hi _) (.hyp (Or.inl rfl))
  have normalized (kind : Fin 3) : Derives Γ ((binary kind.succ).imp (p.transfer Reln Q)) := by
    apply Derives.impI
    exact normalized_binary_step (h.add _) Dom kind g n Q (SourceLogic.add ho _) (SourceLogic.add hg _) (.hyp (Or.inl rfl))
  have all : Derives Γ ((ForcingCodeStep.universal Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C g n Q).imp
      (p.transfer Reln Q)) := by
    apply Derives.impI
    exact normalized_universal_step (h.add _) Dom g n Q (SourceLogic.add ho _) (SourceLogic.add hg _)
      (SourceLogic.add ht _) (.hyp (Or.inl rfl))
  have ex : Derives Γ ((ForcingCodeStep.existential Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C g n Q).imp
      (p.transfer Reln Q)) := by
    apply Derives.impI
    have h1 := h.add (ForcingCodeStep.existential Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C g n Q)
    exact existential_step_from_runtime h1.zf Reln Dom p.w p.z p.a p.f p.j p.b p.Big p.R p.S p.T p.SOld p.SNew
      p.A1 p.A2 p.A3 p.K p.Extra p.A p.B p.C g n Q p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P p.rows p.layout
      h1.runtime h1.first h1.second (.hyp (Or.inl rfl))
  exact .impE (disj_imp atom (disj_imp neg (disj_imp conj (disj_imp (normalized 0)
    (disj_imp (normalized 1) (disj_imp (normalized 2) (disj_imp all ex))))))) hc

private theorem density_from_compiled {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n Q : Fin m)
    (hi : Derives Γ (p.lower Reln Dom n)) (ht : Derives Γ (formulaCode p.w n p.a p.z))
    (hq : Derives Γ (p.compiled Reln Dom n Q)) : Derives Γ (p.transfer Reln Q) := by
  have ho := NaturalOrderBasic.ordinal h.zf p.w n h.omega (.conjL (FormulaCodeProperties.guards _ _ _ _ ht))
  refine eliminate_objects h.zf 1 (fun r v => ForcingCodeRecursion.graph Reln Dom (r p.w) (r p.z) (r p.f) (r p.j) (v 0) (r n))
    (ForcingCodeRecursion.exists_graph h.zf Reln Dom p.w p.z p.f p.j n ho) (p.transfer Reln Q) ?_
  intro l Δ r v hZ lift hg
  let q := p.map r
  have h1 := h.map r hZ lift
  have ho1 := of_eq (OrdinalSyntax.ordinal_rename _ r) (lift ho)
  have hq1 := of_eq (p.compiled_rename Reln Dom n Q r) (lift hq)
  have step := ForcingCodeUnique.compiled_step hZ Reln Dom q.w q.z q.f q.j (r n) (v 0) q.a q.A q.B q.C
    (r Q) h1.omega ho1 h1.first h1.second h1.third hg hq1
  exact of_eq (p.transfer_rename Reln Q r).symm
    (density_from_cases h1 Dom (v 0) (r n) (r Q) ho1 hg
      (of_eq (p.lower_rename Reln Dom n r) (lift hi))
      (of_eq (formulaCode_rename _ _ _ _ r) (lift ht)) hq1 (.conjR step))

private theorem density_from_below {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n : Fin m)
    (hi : Derives Γ (p.lower Reln Dom n)) : Derives Γ (p.property Reln Dom n) := by
  apply Derives.impI
  let E := formulaCode p.w n p.a p.z
  let Δ := Context.add E Γ
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  apply Derives.allI
  apply Derives.impI
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let Q := Fin.last m
  let p1 := p.map r
  let F := p1.compiled Reln Dom (r n) Q
  let Ξ := Context.add F (Context.image Formula.raise Δ)
  have hF : Derives Ξ F := .hyp (Or.inl rfl)
  have h1 := (h.add E).map r (ZFContext.under (ZFContext.add h.zf E) F) (fun hp => under hp F)
  exact density_from_compiled h1 Dom (r n) Q
    (of_eq (p.lower_rename Reln Dom n r) (under (SourceLogic.add hi E) F))
    (of_eq (formulaCode_rename _ _ _ _ r) (under hE F)) hF

private def density_matrix {k m} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1)) : Formula (m+1) :=
  (p.map Fin.castSucc).property Reln Dom (Fin.last m)

private theorem density_matrix_pred {k m l} (p : DensityFrame m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (r : Fin m → Fin l) (n : Fin l) :
    MinimalPredicates.pred (density_matrix p Reln Dom) r n = (p.map r).property Reln Dom n := by
  simp only [density_matrix, MinimalPredicates.pred, DensityFrame.property_rename, DensityFrame.map_comp,
    Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last]

private theorem density_progressive {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) :
    Derives Γ (BoundedInduction.progressive (density_matrix p Reln Dom) id p.w) := by
  let q := p.map Fin.castSucc
  let n := Fin.last m
  let E := Formula.mem n q.w
  let I := q.lower Reln Dom n
  have equiv : BoundedInduction.progressive (density_matrix p Reln Dom) id p.w =
      .all (E.imp (I.imp (q.property Reln Dom n))) := by
    simp only [BoundedInduction.progressive, BoundedInduction.below, density_matrix_pred,
      DensityFrame.lower, below, DensityFrame.map, Function.comp_def, E, I, q, n] <;> rfl
  apply of_eq equiv.symm
  apply Derives.allI
  apply Derives.impI
  apply Derives.impI
  exact density_from_below
    (h.map Fin.castSucc (ZFContext.add (ZFContext.under h.zf E) I) (fun hp => SourceLogic.add (under hp E) I))
    Dom n (.hyp (Or.inl rfl))


private theorem density_at_frame {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n : Fin m) :
    Derives Γ (p.property Reln Dom n) := by
  have all := BoundedInduction.induction_on_set (density_matrix p Reln Dom) id p.w
    (ZFContext.separation h.zf (density_matrix p Reln Dom).neg) (ZFContext.arithmetic h.zf).base.foundation
    (density_progressive h Dom)
  have hAll : Derives Γ (.all ((Formula.mem (Fin.last m) p.w.castSucc).imp
      ((p.map Fin.castSucc).property Reln Dom (Fin.last m)))) :=
    of_eq (by simp only [BoundedInduction.holds, density_matrix_pred] <;> rfl) all
  have hN : Derives Γ ((Formula.mem n p.w).imp (p.property Reln Dom n)) :=
    of_eq (by
      simp only [Formula.instantiate, Formula.rename, DensityFrame.property_rename, DensityFrame.map_comp,
        Function.comp_def, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
      exact congrArg (fun q : DensityFrame m => (Formula.mem n p.w).imp (q.property Reln Dom n)) p.map_id)
      (Derives.allE n hAll)
  apply Derives.impI
  let T := formulaCode p.w n p.a p.z
  have hT : Derives (Context.add T Γ) T := .hyp (Or.inl rfl)
  exact .impE (.impE (SourceLogic.add hN T) (.conjL (FormulaCodeProperties.guards _ _ _ _ hT))) hT

private theorem DensityInputs.of_runtime {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (hZ : ZFContext.Evidence Γ) (hr : Derives Γ (p.runtime Reln))
    (hA : Derives Γ (successor p.A p.a)) (hB : Derives Γ (successor p.B p.A))
    (hC : Derives Γ (successor p.C p.B)) : DensityInputs Γ Reln p := by
  have global := Derives.conjL hr
  have basis := Derives.conjL (.conjL (.conjL global))
  have fresh := Derives.conjL (.conjL (.conjR global))
  have hw : Derives Γ (OmegaSyntax.omega p.w) := .conjL (.conjL (.conjL (.conjR (.conjR fresh))))
  have hz : Derives Γ (empty p.z) := .conjL fresh
  have layoutProof := Derives.conjR (.conjR (.conjR global))
  have hG := Derives.conjR (.conjL (.conjR (.conjR (.conjR layoutProof))))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjR basis))))
  have hj := Derives.conjL (.conjR (.conjR hr))
  exact ⟨hZ, hr, hw, hz, hG, hf, hj, hA, hB, hC⟩

/-- Original force_of_dense on every internally legal source code and every
actual compiled output at the common runtime. -/
theorem at_code {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B)) :
    Derives Γ (atSource Reln Dom w z a A B f b j T SNew (layout 3) n) := by
  let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
    raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
  exact density_at_frame (DensityInputs.of_runtime (p := p) hZ hr hA hB hC) Dom n

-- Only the two conjunctions depending on Extra change. The inherited
-- preorder, its rows, and the substitutions used by both queries stay fixed.
private def DensityFrame.withExtra {m} (p : DensityFrame m) (E G L : Fin m) : DensityFrame m :=
  { p with
    Extra := E
    layout := Fin.cases (p.layout 0) (Fin.cases (p.layout 1)
      (Fin.cases (p.layout 2) (Fin.cases G (SyntaxAtomSyntax.two (p.layout 4) L)))) }

private theorem DensityInputs.with_extra {k m} {Γ : Context m} {Reln : Formula (k+2)}
    {p : DensityFrame m} (h : DensityInputs Γ Reln p) (E G L : Fin m)
    (hE : Derives Γ (formulaCode p.w E p.z p.b))
    (hG : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 p.w
      (SyntaxAtomSyntax.two E (p.layout 2)) G p.z p.b))
    (hL : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 p.w
      (SyntaxAtomSyntax.two G (p.layout 4)) L p.z p.b)) :
    DensityInputs Γ Reln (p.withExtra E G L) := by
  have glob := Derives.conjL h.runtime
  have r := Derives.conjR glob
  have d := Derives.conjR (.conjR r)
  have h0 := Derives.conjL d
  have h1 := Derives.conjL (.conjR d)
  have h2 := Derives.conjL (.conjR (.conjR d))
  have h4 := Derives.conjL (.conjR (.conjR (.conjR (.conjR d))))
  refine ⟨h.zf, ?_, h.omega, h.zero, .conjR hG, h.free, h.selected, h.first, h.second, h.third⟩
  exact .conjI (.conjI (.conjL glob) (.conjI (.conjL r) (.conjI hE
    (.conjI h0 (.conjI h1 (.conjI h2 (.conjI hG (.conjI h4 hL)))))))) (.conjR h.runtime)

private theorem dense_in_strengthened_context {k m} {Γ : Context m} {Reln : Formula (k+2)}
    {p : DensityFrame m} (h : DensityInputs Γ Reln p) (Dom : Formula (k+1))
    (n X D E F G L : Fin m)
    (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom n X))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln p.w p.a p.A p.B p.f p.j X D))
    (hE : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b D E))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X F))
    (h2 : Derives Γ (formulaCode p.w (p.layout 2) p.z p.b))
    (hG : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 p.w
      (SyntaxAtomSyntax.two E (p.layout 2)) G p.z p.b))
    (hL : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 p.w
      (SyntaxAtomSyntax.two G (p.layout 4)) L p.z p.b)) :
    Derives Γ (implication test p.w p.z p.b G F) := by
  have htE := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hE
  have h' := h.with_extra E G L htE hG hL
  have hd := density_at_frame h' Dom n
  have hall := Derives.impE hd hn
  have step : Derives Γ ((p.compiled Reln Dom n X).imp (transfer Reln
      p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew G X)) := by
    apply of_eq ?_ (Derives.allE X hall)
    simp only [DensityFrame.compiled, DensityFrame.withExtra, Formula.instantiate, Formula.rename, ForcingCodeRecursion.compiled_rename, transfer_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
    rfl
  have pE := ForcingRelationGuardProof.project h.zf test false p.w p.z p.b E (p.layout 2) G
    h.omega h.zero htE h2 (.conjR hG) (.conjL hG)
  exact apply_transfer Reln p.w p.z p.a p.A p.B p.f p.b p.j p.T p.SNew G X D E F
    (.impE step hX) hD hE hF pE

private theorem dense_at_frame {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n X D E F : Fin m)
    (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom n X))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln p.w p.a p.A p.B p.f p.j X D))
    (hE : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b D E))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X F)) :
    Derives Γ (InternalProofCurry.result test p.w p.z p.b (p.layout 3) E F) := by
  let w := p.w
  let z := p.z
  let b := p.b
  let G := p.layout 3
  let K := p.layout 2
  let L := p.layout 4
  have layout := Derives.conjR (.conjR (.conjR (.conjL h.runtime)))
  have hK : Derives Γ (formulaCode w K z b) := .conjR (.conjL (.conjR (.conjR layout)))
  have hL := Derives.conjR (.conjL (.conjR (.conjR (.conjR (.conjR layout)))))
  have hOld := Derives.conjL (.conjL (.conjR (.conjR (.conjR layout))))
  have hExtra := Derives.conjL (.conjR (.conjR (.conjL h.runtime)))
  have htE := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hE
  have htF := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hF
  have pK : Derives Γ (implication test w z b G K) := ForcingRelationGuardProof.project h.zf test true w z b p.Extra K G
    h.omega h.zero hExtra hK h.background hOld
  refine with_outer_guard_context h.zf w z b E K L h.omega htE hK hL
    (InternalProofCurry.result test w z b G E F) ?_
  intro l Δ r G' L' hZ lift hG' hL'
  have h' := h.map r hZ lift
  have htE' := of_eq (formulaCode_rename _ _ _ _ r) (lift htE)
  have pForce := dense_in_strengthened_context h' Dom (r n) (r X) (r D) (r E) (r F) G' L'
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hn))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX))
    (of_eq (ForcingDensityCode.compiled_rename Reln _ _ _ _ _ _ _ _ r) (lift hD))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hE))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hF))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hK)) hG' hL'
  refine of_eq (InternalProofCurry.result_rename test w z b G E F r).symm ?_
  refine eliminate_objects hZ 1 (fun s v => (Formula.mem (v 0) (s (r w))).conj
    (FormulaCodeConstructSyntax.typedAt 2 5 (s (r w)) (SyntaxAtomSyntax.two (s (r G)) (s (r E)))
      (v 0) (s (r z)) (s (r b))))
    (ForcingProofContext.and_exists hZ (r w) (r z) (r b) (r G) (r E) h'.omega h'.background htE') _ ?_
  intro l' Δ' s v hZ' move hv
  let ρ := s ∘ r
  have carry {P : Formula m} (hp : Derives Γ P) : Derives Δ' (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift hp))
  have hw := of_eq (omega_rename _ ρ) (carry h.omega)
  have hz := of_eq (empty_rename _ ρ) (carry h.zero)
  have htG := of_eq (formulaCode_rename _ _ _ _ ρ) (carry h.background)
  have htE2 := of_eq (formulaCode_rename _ _ _ _ ρ) (carry htE)
  have htK := of_eq (formulaCode_rename _ _ _ _ ρ) (carry hK)
  have htF2 := of_eq (formulaCode_rename _ _ _ _ ρ) (carry htF)
  have hAnd := Derives.conjR hv
  have htH := Derives.conjR hAnd
  have hG2 : Derives Δ' (FormulaCodeConstructSyntax.typedAt 2 5 (ρ w)
      (SyntaxAtomSyntax.two (ρ E) (ρ K)) (s G') (ρ z) (ρ b)) :=
    of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]; rfl) (move hG')
  have pG := ForcingRelationGuardProof.project hZ' test false (ρ w) (ρ z) (ρ b)
    (ρ G) (ρ E) (v 0) hw hz htG htE2 htH (.conjL hAnd)
  have pE := ForcingRelationGuardProof.project hZ' test true (ρ w) (ρ z) (ρ b)
    (ρ G) (ρ E) (v 0) hw hz htG htE2 htH (.conjL hAnd)
  have pK2 := ForcingRelationGuardProof.chain hZ' test (ρ w) (ρ z) (ρ b)
    (v 0) (ρ G) (ρ K) hw hz htH htG htK pG (of_eq (implication_rename _ _ _ _ _ _ ρ) (carry pK))
  have pG' := ForcingProofContext.join hZ' test (ρ w) (ρ z) (ρ b)
    (v 0) (ρ E) (ρ K) (s G') hw hz htH htE2 htK (.conjL hG2) pE pK2
  have pHF := ForcingRelationGuardProof.chain hZ' test (ρ w) (ρ z) (ρ b)
    (v 0) (s G') (ρ F) hw hz htH (.conjR hG2) htF2 pG'
    (of_eq (implication_rename _ _ _ _ _ _ s) (move pForce))
  exact of_eq (InternalProofCurry.result_rename test (r w) (r z) (r b) (r G) (r E) (r F) s).symm
    (InternalProofCurry.from_implication hZ' test (ρ w) (ρ z) (ρ b) (ρ G) (ρ E) (v 0) (ρ F)
      hw hz htG htE2 htF2 (.conjL hAnd) pHF)

/-- Produce a Root proof of the coded implication from the actual density
query to the actual forcing query under the original common background.
This discharges the density premise used in the source exists_force_neg. -/
theorem dense_implies_force {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X D E F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hn : Derives Γ (formulaCode w n a z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n X))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln w a A B f j X D))
    (hE : Derives Γ (substituted w T SNew a f z b D E))
    (hF : Derives Γ (substituted w T SNew a f z b X F)) :
    Derives Γ (InternalProofCurry.result test w z b (layout 3) E F) := by
  let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
    raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
  exact dense_at_frame (DensityInputs.of_runtime (p := p) hZ hr hA hB hC) Dom n X D E F hn hX hD hE hF


private def densityInput {k m} (Reln : Formula (k+2))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Formula m :=
  (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra
    raw images Cr Refl Pre U0 P rows layout).conj
    ((successor A a).conj ((successor B A).conj (successor C B)))

def densitySentence {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Source.Sentence :=
  ((densityInput Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C raw images Cr Refl Pre U0 P rows layout).imp
    (atSource Reln Dom w z a A B f b j T SNew (layout 3) n)).close

theorem density_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (densitySentence Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n
        raw images Cr Refl Pre U0 P rows layout)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let F := densityInput Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C raw images Cr Refl Pre U0 P rows layout
  let Γ := Context.add F (Source.SetLanguage.ZF.at m)
  have hF : Derives Γ F := .hyp (Or.inl rfl)
  have hRest := Derives.conjR hF
  exact at_code (ZFContext.add (ZFContext.source_ZF m) F) Reln Dom
    w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n raw images Cr Refl Pre U0 P rows layout
    (.conjL hF) (.conjL hRest) (.conjL (.conjR hRest)) (.conjR (.conjR hRest))


private def densityImplicationInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X D E F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Formula m :=
  (densityInput Reln w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C
    raw images Cr Refl Pre U0 P rows layout).conj
    ((formulaCode w n a z).conj
      ((ForcingCodeRecursion.compiled Reln Dom w z f j a n X).conj
        ((ForcingDensityCode.compiled Reln w a A B f j X D).conj
          ((substituted w T SNew a f z b D E).conj (substituted w T SNew a f z b X F)))))

def densityImplicationSentence {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X D E F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Source.Sentence :=
  ((densityImplicationInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X D E F
    raw images Cr Refl Pre U0 P rows layout).imp
    (InternalProofCurry.result test w z b (layout 3) E F)).close

theorem density_implication_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X D E F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (densityImplicationSentence Reln Dom w z a f j b Big R S T SOld SNew
        A1 A2 A3 K Extra A B C n X D E F raw images Cr Refl Pre U0 P rows layout)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := densityImplicationInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra
    A B C n X D E F raw images Cr Refl Pre U0 P rows layout
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h : Derives Γ Input := .hyp (Or.inl rfl)
  have hRuntime := Derives.conjL h
  have hScopes := Derives.conjR hRuntime
  have hQueries := Derives.conjR h
  have hCompiled := Derives.conjR hQueries
  have hDensity := Derives.conjR hCompiled
  have hSubst := Derives.conjR hDensity
  exact dense_implies_force (ZFContext.add (ZFContext.source_ZF m) Input) Reln Dom
    w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X D E F raw images Cr Refl Pre U0 P rows layout
    (.conjL hRuntime) (.conjL hScopes) (.conjL (.conjR hScopes)) (.conjR (.conjR hScopes))
    (.conjL hQueries) (.conjL hCompiled) (.conjL hDensity) (.conjL hSubst) (.conjR hSubst)



private theorem apply_curried_under_background {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G H E F : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hH : Derives Γ (formulaCode w H z b))
    (hE : Derives Γ (formulaCode w E z b)) (hF : Derives Γ (formulaCode w F z b))
    (pHG : Derives Γ (implication test w z b H G))
    (pE : Derives Γ (implication test w z b H E))
    (pDensity : Derives Γ (InternalProofCurry.result test w z b G E F)) :
    Derives Γ (implication test w z b H F) := by
  let out := implication test w z b H F
  refine eliminate_objects hZ 1 (fun r y => (binaryCode 2 (r w) (r E) (r F) (y 0)).conj
    (implication test (r w) (r z) (r b) (r G) (y 0))) pDensity out ?_
  intro l Δ r y hZ1 lift hy
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have typed {A : Fin m} (h : Derives Γ (formulaCode w A z b)) :
      Derives Δ (formulaCode (r w) (r A) (r z) (r b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have hI := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ1 (r w) (r z) (r b)
    (r E) (r F) (y 0) hw1 (.conjL hy)))
    (.conjI (.conjR (FormulaCodeProperties.guards (r w) (r E) (r z) (r b) (typed hE)))
      (.conjI (typed hE) (typed hF)))
  have pI := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r b) (r H) (r G) (y 0)
    hw1 hz1 (typed hH) (typed hG) hI (of_eq (implication_rename test _ _ _ _ _ r) (lift pHG)) (.conjR hy)
  have pF := ForcingDensityGuards.apply_under_background hZ1 (r w) (r z) (r b) (r H) (r E) (r F) (y 0)
    hw1 hz1 (typed hH) (typed hE) (typed hF) (.conjL hy)
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pE)) pI
  exact of_eq (implication_rename test _ _ _ _ _ r).symm pF

private theorem falsum_from_density_and_nonforcing {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b G H E F Bot NotF : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hH : Derives Γ (formulaCode w H z b))
    (hE : Derives Γ (formulaCode w E z b)) (hF : Derives Γ (formulaCode w F z b))
    (hBot : Derives Γ (formulaCode w Bot z b)) (hNotF : Derives Γ (binaryCode 2 w F Bot NotF))
    (pHG : Derives Γ (implication test w z b H G))
    (pE : Derives Γ (implication test w z b H E))
    (pNotF : Derives Γ (implication test w z b H NotF))
    (pDensity : Derives Γ (InternalProofCurry.result test w z b G E F)) :
    Derives Γ (implication test w z b H Bot) := by
  exact ForcingDensityGuards.apply_under_background hZ w z b H F Bot NotF hw hz hH hF hBot hNotF
    (apply_curried_under_background hZ w z b G H E F hw hz hG hH hE hF pHG pE pDensity) pNotF

private def nonforcingCounterexample {m} (w z b G F X Bot : Fin m) : Formula m :=
  .ex ((binaryCode 2 w.castSucc F.castSucc Bot.castSucc (Fin.last m)).conj
    (InternalProofCurry.result test w.castSucc z.castSucc b.castSucc G.castSucc (Fin.last m) X.castSucc))

private theorem nonforcingCounterexample_rename {m l}
    (w z b G F X Bot : Fin m) (r : Fin m → Fin l) :
    (nonforcingCounterexample w z b G F X Bot).rename r =
      nonforcingCounterexample (r w) (r z) (r b) (r G) (r F) (r X) (r Bot) := by
  simp only [nonforcingCounterexample, Formula.rename, Formula.liftRen, Fin.lastCases_castSucc,
    Fin.lastCases_last, binaryCode_rename, InternalProofCurry.result_rename]

/-- The original exists_force_neg implication from the actual common
opening and the already generated density-to-forcing Root. Both rejected
hypotheses are introduced and discharged in the original proof calculus. -/
private theorem exists_force_neg_from_openings {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G F Bot Base Current Selected : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (v : Fin 5 → Fin m) (u : Fin 9 → Fin m) (x : Fin 4 → Fin m)
    (hB : Derives Γ (successor B A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hShell : Derives Γ (ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes))
    (hOpen : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S D (nodes 4) E images p))
    (hPoint : Derives Γ (ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z d
      (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point))
    (hRecord : Derives Γ (counterexampleAt w z a A f j N b c d t L S
      (density 2) (density 3) images point v u x))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Current (images 9)))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d (images 9) j t Selected))
    (hG : Derives Γ (formulaCode w G z b))
    (hForce : Derives Γ (substituted w L S a f z b C F))
    (pDensity : Derives Γ (InternalProofCurry.result test w z b G E F)) :
    Derives Γ (nonforcingCounterexample w z b G F (v 4) Bot) := by
  let out := nonforcingCounterexample w z b G F (v 4) Bot
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hz := Derives.conjL (.conjR hInput)
  have hScope := Derives.conjR (.conjR (.conjR (.conjR hInput)))
  have hd := Derives.conjL hScope
  have hE := SyntaxMixedFormulaJudgment.target_type w L S a f z b D E
    (.conjR (.conjR (.conjR (.conjR hScope))))
  have hX := SyntaxMixedFormulaJudgment.target_type w L S a f z b (v 3) (v 4)
    (.conjR (.conjR (.conjR (.conjR (.conjL hRecord)))))
  have hF := SyntaxMixedFormulaJudgment.target_type w L S a f z b C F hForce
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot))
    (.conjR (FormulaCodeProperties.guards w G z b hG))
  refine with_coded_binary hZ true w z b F Bot hw hF hBotT out ?_
  intro l Δ r R hZ1 lift hRc hRt
  refine with_coded_binary hZ1 false (r w) (r z) (r b) (r G) R
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (formulaCode_rename _ _ _ _ r) (lift hG)) hRt (out.rename r) ?_
  intro l1 Δ1 s H0 hZ2 move hC hCt
  let e := s ∘ r
  have carry {P : Formula m} (h : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift h))
  have typed {P : Fin m} (h : Derives Γ (formulaCode w P z b)) :
      Derives Δ1 (formulaCode (e w) (e P) (e z) (e b)) :=
    of_eq (formulaCode_rename _ _ _ _ e) (carry h)
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hRt2 := of_eq (formulaCode_rename _ _ _ _ s) (move hRt)
  have hRc2 := of_eq (binaryCode_rename 2 _ _ _ _ s) (move hRc)
  have pG0 := ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e b)
    (e G) (s R) H0 hw2 hz2 (typed hG) hRt2 hCt hC
  have pR0 := ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e b)
    (e G) (s R) H0 hw2 hz2 (typed hG) hRt2 hCt hC
  have pX : Derives Δ1 (implication test (e w) (e z) (e b) H0 (e (v 4))) := by
    refine by_coded_contradiction hZ2 (e w) (e z) (e b) H0 (e (v 4)) (e Bot) hw2 hz2 hCt (typed hX)
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (carry hBot)) ?_
    intro l2 Δ2 t' RX H hZ3 move2 hRX hH pHH0 pRX
    let q := t' ∘ e
    have carry2 {P : Formula m} (h : Derives Γ P) : Derives Δ2 (P.rename q) :=
      of_eq (SourceAlgebra.rename_comp P e t') (move2 (carry h))
    have hW := SyntaxWeakenFreeOutput.exists_output hZ3 (q w) (q z) (q b) (q d) H
      (of_eq (omega_rename _ q) (carry2 hw)) (.conjI hH (of_eq (successor_rename _ _ q) (carry2 hd)))
    refine eliminate_objects hZ3 1 (fun k y => SyntaxWeakenFreeSyntax.weakened (k (q w)) (k (q z))
      (k (q b)) (k (q d)) (k H) (y 0)) hW (implication test (q w) (q z) (q b) H (q Bot)) ?_
    intro l3 Δ3 k y hZ4 move3 hWeak
    let ρ := k ∘ q
    let μ := k ∘ t'
    have carry3 {P : Formula m} (h : Derives Γ P) : Derives Δ3 (P.rename ρ) :=
      of_eq (SourceAlgebra.rename_comp P q k) (move3 (carry2 h))
    have carryLocal {P : Formula l1} (h : Derives Δ1 P) : Derives Δ3 (P.rename μ) :=
      of_eq (SourceAlgebra.rename_comp P t' k) (move3 (move2 h))
    have type {P : Fin m} (h : Derives Γ (formulaCode w P z b)) :
        Derives Δ3 (formulaCode (ρ w) (ρ P) (ρ z) (ρ b)) :=
      of_eq (formulaCode_rename _ _ _ _ ρ) (carry3 h)
    have hw4 := of_eq (omega_rename _ ρ) (carry3 hw)
    have hz4 := of_eq (empty_rename _ ρ) (carry3 hz)
    have hH4 := of_eq (formulaCode_rename _ _ _ _ k) (move3 hH)
    have hH0 := of_eq (formulaCode_rename _ _ _ _ μ) (carryLocal hCt)
    have pH0 := of_eq (implication_rename test _ _ _ _ _ k) (move3 pHH0)
    have pHG := ForcingRelationGuardProof.chain hZ4 test (ρ w) (ρ z) (ρ b) (k H) (μ H0) (ρ G)
      hw4 hz4 hH4 hH0 (type hG) pH0 (of_eq (implication_rename test _ _ _ _ _ μ) (carryLocal pG0))
    have pHR := ForcingRelationGuardProof.chain hZ4 test (ρ w) (ρ z) (ρ b) (k H) (μ H0) (μ (s R))
      hw4 hz4 hH4 hH0 (of_eq (formulaCode_rename _ _ _ _ μ) (carryLocal hRt2)) pH0
      (of_eq (implication_rename test _ _ _ _ _ μ) (carryLocal pR0))
    have pE := density_from_rejected_counterexample hZ4 Reln
      (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ j) (ρ i) (ρ N) (ρ C) (ρ b) (ρ c) (ρ d) (ρ t)
      (ρ L) (ρ S) (ρ D) (ρ E) (k H) (y 0) (ρ Bot) (ρ Base) (ρ Current) (ρ Selected) (k RX)
      (ρ ∘ density) (ρ ∘ nodes) (ρ ∘ images) (ρ ∘ p) (ρ ∘ point) (ρ ∘ v) (ρ ∘ u) (ρ ∘ x)
      (of_eq (successor_rename _ _ ρ) (carry3 hB))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry3 hf))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry3 hj))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry3 hi))
      (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (carry3 hNeg))
      (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ ρ) (carry3 hDensity))
      (of_eq (ForcingDensityCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ nodes ρ) (carry3 hShell))
      (of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images p ρ) (carry3 hOpen))
      (of_eq (ForcingRawModalBody.nestedData_rename 2 _ _ _ _ _ _ _ _ _ _ _ _ point ρ) (carry3 hPoint))
      (of_eq (counterexampleAt_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ images point v u x ρ) (carry3 hRecord)) hWeak
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry3 hBot))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (carry3 hBase))
      (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry3 hCurrent))
      (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry3 hSelected))
      (of_eq (binaryCode_rename 2 _ _ _ _ k) (move3 hRX))
      (of_eq (implication_rename test _ _ _ _ _ k) (move3 pRX))
    exact of_eq (implication_rename test _ _ _ _ _ k).symm
      (falsum_from_density_and_nonforcing hZ4 (ρ w) (ρ z) (ρ b) (ρ G) (k H) (ρ E) (ρ F) (ρ Bot) (μ (s R))
        hw4 hz4 (type hG) hH4 (type hE) (type hF) (type hBotT)
        (of_eq (binaryCode_rename 2 _ _ _ _ μ) (carryLocal hRc2)) pHG pE pHR
        (of_eq (InternalProofCurry.result_rename test _ _ _ _ _ _ ρ) (carry3 pDensity)))
  have pResult := InternalProofCurry.from_implication hZ2 test (e w) (e z) (e b) (e G) (s R) H0 (e (v 4))
    hw2 hz2 (typed hG) hRt2 (typed hX) hC pX
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (nonforcingCounterexample_rename _ _ _ _ _ _ _ e).symm ?_
  apply Derives.exI (s R)
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, binaryCode_rename, InternalProofCurry.result_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]; rfl) (.conjI hRc2 pResult)


private def existsForceNegAt {m}
    (w z a A f j N b L S M O G F Bot : Fin m) (v : Fin 5 → Fin m) : Formula m :=
  (counterexampleData w a A f j N z b L S M O v).conj
    (nonforcingCounterexample w z b G F (v 4) Bot)

private theorem existsForceNegAt_rename {m l}
    (w z a A f j N b L S M O G F Bot : Fin m) (v : Fin 5 → Fin m) (r : Fin m → Fin l) :
    (existsForceNegAt w z a A f j N b L S M O G F Bot v).rename r =
      existsForceNegAt (r w) (r z) (r a) (r A) (r f) (r j) (r N) (r b) (r L) (r S) (r M)
        (r O) (r G) (r F) (r Bot) (r ∘ v) := by
  simp only [existsForceNegAt, Formula.rename, counterexampleData_rename, nonforcingCounterexample_rename,
    Function.comp_apply]

private def existsForceNegConclusion {m} (w z a A f j N b L S M O G F Bot : Fin m) : Formula m :=
  existsMany 5 (existsForceNegAt (old 5 w) (old 5 z) (old 5 a) (old 5 A) (old 5 f) (old 5 j)
    (old 5 N) (old 5 b) (old 5 L) (old 5 S) (old 5 M) (old 5 O) (old 5 G) (old 5 F) (old 5 Bot) (slot 5))

private theorem existsForceNegConclusion_rename {m l}
    (w z a A f j N b L S M O G F Bot : Fin m) (r : Fin m → Fin l) :
    (existsForceNegConclusion w z a A f j N b L S M O G F Bot).rename r =
      existsForceNegConclusion (r w) (r z) (r a) (r A) (r f) (r j) (r N) (r b)
        (r L) (r S) (r M) (r O) (r G) (r F) (r Bot) := by
  simp only [existsForceNegConclusion, existsMany_rename, existsForceNegAt_rename,
    Function.comp_def, lift_old, lift_slot]

private theorem with_counterexample_at_density_condition {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G F Bot Base Current : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (hB : Derives Γ (successor B A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hShell : Derives Γ (ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes))
    (hOpen : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S D (nodes 4) E images p))
    (hPoint : Derives Γ (ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z d
      (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Current (images 9)))
    (hG : Derives Γ (formulaCode w G z b))
    (hForce : Derives Γ (substituted w L S a f z b C F))
    (pDensity : Derives Γ (InternalProofCurry.result test w z b G E F))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 5 → Fin l) (u : Fin 9 → Fin l)
      (x : Fin 4 → Fin l) (Selected : Fin l), ZFContext.Evidence Δ →
      (∀ {P : Formula m}, Derives Γ P → Derives Δ (P.rename r)) →
      Derives Δ (counterexampleAt (r w) (r z) (r a) (r A) (r f) (r j) (r N) (r b)
        (r c) (r d) (r t) (r L) (r S) (r (density 2)) (r (density 3)) (r ∘ images) (r ∘ point) v u x) →
      Derives Δ (ForcingReflexiveImages.replacement (r w) (r f) (r z) (r d) (r (images 9))
        (r j) (r t) Selected) →
      Derives Δ (nonforcingCounterexample (r w) (r z) (r b) (r G) (r F) (v 4) (r Bot)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hInput := Derives.conjL hOpen
  have hw := Derives.conjL hInput
  have hs := Derives.conjR (.conjR (.conjR (.conjR (.conjR hInput))))
  have ht := Derives.conjL (.conjR hs)
  have hFree := ForcingReflexiveImages.target_type w f z d Base j Current (images 9) hCurrent
  have hSelected := ForcingReflexiveImages.exists_replacement hZ w f z d (images 9) j t hw hFree ht
  have hCounter := counterexample_at_density_condition hZ Reln w z a A B f j C N b c d t L S D E
    density nodes images p point hNeg hDensity hOpen hPoint
  refine eliminate_objects hZ 18 (fun r y => counterexampleAt (r w) (r z) (r a) (r A) (r f)
    (r j) (r N) (r b) (r c) (r d) (r t) (r L) (r S) (r (density 2)) (r (density 3)) (r ∘ images) (r ∘ point)
    (fun i => y (i.castAdd 13)) (fun i => y ((i.castAdd 4).natAdd 5)) (fun i => y ((i.natAdd 9).natAdd 5)))
    hCounter out ?_
  intro l Δ r y hZ1 lift hy
  let v : Fin 5 → Fin l := fun i => y (i.castAdd 13)
  let u : Fin 9 → Fin l := fun i => y ((i.castAdd 4).natAdd 5)
  let x : Fin 4 → Fin l := fun i => y ((i.natAdd 9).natAdd 5)
  refine eliminate_objects hZ1 1 (fun s q => ForcingReflexiveImages.replacement (s (r w)) (s (r f))
    (s (r z)) (s (r d)) (s (r (images 9))) (s (r j)) (s (r t)) (q 0))
    (of_eq (ForcingReflexiveImages.existsReplacement_rename _ _ _ _ _ _ _ r) (lift hSelected)) (out.rename r) ?_
  intro l1 Δ1 s q hZ2 move hSelect
  let ρ := s ∘ r
  have carry {P : Formula m} (h : Derives Γ P) : Derives Δ1 (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift h))
  have hRecord := of_eq (counterexampleAt_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (r ∘ images) (r ∘ point)
    v u x s) (move hy)
  have hp := exists_force_neg_from_openings hZ2 Reln (ρ w) (ρ z) (ρ a) (ρ A) (ρ B) (ρ f) (ρ j)
    (ρ i) (ρ N) (ρ C) (ρ b) (ρ c) (ρ d) (ρ t) (ρ L) (ρ S) (ρ D) (ρ E) (ρ G) (ρ F) (ρ Bot) (ρ Base)
    (ρ Current) (q 0) (ρ ∘ density) (ρ ∘ nodes) (ρ ∘ images) (ρ ∘ p) (ρ ∘ point) (s ∘ v) (s ∘ u) (s ∘ x)
    (of_eq (successor_rename _ _ ρ) (carry hB))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry hi))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (carry hNeg))
    (of_eq (ForcingDensityCode.data_rename _ _ _ _ _ _ _ _ _ _ ρ) (carry hDensity))
    (of_eq (ForcingDensityCode.shellData_rename _ _ _ _ _ _ _ _ _ _ _ nodes ρ) (carry hShell))
    (of_eq (ForcingFreshParentOpening.data_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ images p ρ) (carry hOpen))
    (of_eq (ForcingRawModalBody.nestedData_rename 2 _ _ _ _ _ _ _ _ _ _ _ _ point ρ) (carry hPoint))
    hRecord (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (carry hBase))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry hCurrent)) hSelect
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hG))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry hForce))
    (of_eq (InternalProofCurry.result_rename test _ _ _ _ _ _ ρ) (carry pDensity))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm
    (use ρ (s ∘ v) (s ∘ u) (s ∘ x) (q 0) hZ2 carry hRecord hSelect hp)


/-- Generate the actual original counterexample existential and its Root
proof from nonforcing, using the original density opening and density
implication. The selected update and counterexample opening are produced. -/
theorem exists_force_neg_at_density_condition {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G F Bot Base Current : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m)
    (hB : Derives Γ (successor B A))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hi : Derives Γ (SyntaxNumeralSyntax.numeral k i))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j C N))
    (hDensity : Derives Γ (ForcingDensityCode.data Reln w a A B f j C D density))
    (hShell : Derives Γ (ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes))
    (hOpen : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t L S D (nodes 4) E images p))
    (hPoint : Derives Γ (ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z d
      (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j Current (images 9)))
    (hG : Derives Γ (formulaCode w G z b))
    (hForce : Derives Γ (substituted w L S a f z b C F))
    (pDensity : Derives Γ (InternalProofCurry.result test w z b G E F)) :
    Derives Γ (existsForceNegConclusion w z a A f j N b L S (density 2) (density 3) G F Bot) := by
  refine with_counterexample_at_density_condition hZ Reln w z a A B f j i N C b c d t L S D E G F Bot
    Base Current density nodes images p point hB hf hj hi hNeg hDensity hShell hOpen hPoint hBot
    hBase hCurrent hG hForce pDensity _ ?_
  intro l Δ ρ v _ _ _ _ _ hRecord _ hp
  refine of_eq (existsForceNegConclusion_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ).symm ?_
  apply HornBinderRules.intro_many 5 _ v
  exact of_eq (by simp only [existsForceNegAt_rename, assign_old, assign_slot, Function.comp_def])
    (show Derives Δ (existsForceNegAt (ρ w) (ρ z) (ρ a) (ρ A) (ρ f) (ρ j) (ρ N) (ρ b)
      (ρ L) (ρ S) (ρ (density 2)) (ρ (density 3)) (ρ G) (ρ F) (ρ Bot) v) from .conjI (.conjL hRecord) hp)

private def existsForceNegConditionInput {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G F Bot Base Current : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m) : Formula m :=
    (successor B A).conj
    ((SyntaxNumeralSyntax.numeral (k+2) f).conj
    ((SyntaxNumeralSyntax.numeral (k+1) j).conj
    ((SyntaxNumeralSyntax.numeral k i).conj
    ((ForcingNegCode.compiled Reln w a A f j C N).conj
    ((ForcingDensityCode.data Reln w a A B f j C D density).conj
    ((ForcingDensityCode.shellData w a A B f
      (density 2) (density 3) (density 4) (density 5) (density 6) D nodes).conj
    ((ForcingFreshParentOpening.data w z a f A b c d t L S D (nodes 4) E images p).conj
    ((ForcingRawModalBody.nestedData 2 w (p 7) (images 9) A f z d
      (density 2) (density 3) (nodes 2) (nodes 3) (p 8) point).conj
    ((SyntaxAtomSyntax.zeroScalar w Bot).conj
    ((SyntaxMixedImageCodeSyntax.termList w f z d Base).conj
    ((ForcingReflexiveImages.replacement w f z d Base j Current (images 9)).conj
    ((formulaCode w G z b).conj
    ((substituted w L S a f z b C F).conj
    (InternalProofCurry.result test w z b G E F))))))))))))))

/-- Native ZF constructs the actual source counterexample and the Root of
nonforcing implies that counterexample, on the actual density opening. -/
theorem exists_force_neg_condition_kernel_certificate {k m}
    (Reln : Formula (k+2))
    (w z a A B f j i N C b c d t L S D E G F Bot Base Current : Fin m)
    (density : Fin 7 → Fin m) (nodes : Fin 5 → Fin m)
    (images : Fin 10 → Fin m) (p : Fin 9 → Fin m) (point : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((existsForceNegConditionInput Reln
        w z a A B f j i N C b c d t L S D E G F Bot Base Current
        density nodes images p point).imp
        (existsForceNegConclusion w z a A f j N b L S (density 2) (density 3) G F Bot)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := existsForceNegConditionInput Reln
        w z a A B f j i N C b c d t L S D E G F Bot Base Current
        density nodes images p point
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  exact exists_force_neg_at_density_condition (ZFContext.add (ZFContext.source_ZF m) Input) Reln
        w z a A B f j i N C b c d t L S D E G F Bot Base Current
        density nodes images p point
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) h14


-- Keep the two actual outer guard codes tied to their original density
-- compiler while exposing the counterexample to the next forcing rule.
private def counterexampleWithDensityData {k m} (p : DensityFrame m) (Reln : Formula (k+2))
    (X N D F Bot : Fin m) (v : Fin 7 → Fin m) : Formula m :=
  (ForcingDensityCode.data Reln p.w p.a p.A p.B p.f p.j X D v).conj
    (existsForceNegConclusion p.w p.z p.a p.A p.f p.j N p.b p.T p.SNew (v 2) (v 3) (p.layout 3) F Bot)

private theorem counterexampleWithDensityData_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2))
    (X N D F Bot : Fin m) (v : Fin 7 → Fin m) (r : Fin m → Fin l) :
    (counterexampleWithDensityData p Reln X N D F Bot v).rename r =
      counterexampleWithDensityData (p.map r) Reln (r X) (r N) (r D) (r F) (r Bot) (r ∘ v) := by
  simp only [counterexampleWithDensityData, DensityFrame.map, Formula.rename, ForcingDensityCode.data_rename,
    existsForceNegConclusion_rename]
  rfl

private def counterexampleWithDensity {k m} (p : DensityFrame m) (Reln : Formula (k+2))
    (X N D F Bot : Fin m) : Formula m :=
  existsMany 7 (counterexampleWithDensityData (p.map (old 7)) Reln
    (old 7 X) (old 7 N) (old 7 D) (old 7 F) (old 7 Bot) (slot 7))

private theorem counterexampleWithDensity_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2))
    (X N D F Bot : Fin m) (r : Fin m → Fin l) :
    (counterexampleWithDensity p Reln X N D F Bot).rename r =
      counterexampleWithDensity (p.map r) Reln (r X) (r N) (r D) (r F) (r Bot) := by
  simp only [counterexampleWithDensity, existsMany_rename, counterexampleWithDensityData_rename,
    lift_old, Function.comp_def, lift_slot, DensityFrame.map_comp]

private theorem exists_force_neg_with_density_query {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n X N D E F Bot : Fin m)
    (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom n X))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j X N))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln p.w p.a p.A p.B p.f p.j X D))
    (hE : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b D E))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X F))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar p.w Bot)) :
    Derives Γ (counterexampleWithDensity p Reln X N D F Bot) := by
  let out := counterexampleWithDensity p Reln X N D F Bot
  have pDensity := dense_at_frame h Dom n X D E F hn hX hD hE hF
  have hGlobal := Derives.conjL h.runtime
  have hRows := Derives.conjL (.conjL hGlobal)
  have hBasis := Derives.conjL hRows
  let row : Fin 24 → Fin m := fun i => p.rows (i.castAdd 24)
  have hFresh := Derives.conjL (.conjR hGlobal)
  have hFreshInput := Derives.conjL hFresh
  have hc := Derives.conjL (.conjR hFreshInput)
  have hImages := Derives.conjL (.conjR (.conjR hFreshInput))
  have hd := Derives.conjL (.conjR (.conjL hImages))
  have hVar := Derives.conjL (.conjR hFresh)
  have hTerm := Derives.conjL (.conjR (.conjR hFresh))
  have hPre := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hFreshInput)))))
  have hSel := ForcingRelationWeakening.row_term test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b
    (p.Cr 0) p.R p.S (p.Refl 0) (p.Pre 0) (p.U0 0) p.raw (p.P 0) row (.conjL (.conjR hRows)) 1
  have hK := Derives.conjL (.conjR (.conjR (.conjR hBasis)))
  have hUpdate := Derives.conjR (.conjR (.conjR (.conjR h.runtime)))
  have hBase := Derives.conjR (.conjR (SyntaxMixedFormulaOutput.input_of_substituted h.zf
    p.w p.R p.S p.z p.f p.z p.b (p.raw 0) (p.Pre 0) h.omega hPre))
  have hTables := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted h.zf p.w p.T p.SNew
    p.a p.f p.z p.b D E h.omega hE)
  have hRaised := ForcingWeakenedImages.produce h.zf p.w p.a p.f p.z p.b p.Big p.T p.SNew
    (.conjI h.omega (.conjI hd hTables))
  refine eliminate_objects h.zf 10 (fun r v => ForcingWeakenedImages.data (r p.w) (r p.a) (r p.f)
    (r p.z) (r p.b) (r p.Big) (r p.T) (r p.SNew) v) hRaised out ?_
  intro l Δ r v hZ1 lift hv
  refine ForcingWeakenedOverwrite.with_base_of_update hZ1 (r p.w) (r p.a) (r p.f) (r p.z) (r p.b)
    (r p.Big) (r p.T) (r p.S) (r p.j) (r (p.P 0 1)) (r p.SNew) v hv
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hBase))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hSel))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hUpdate)) (out.rename r) ?_
  intro l1 Δ1 s base current hZ2 move hBaseRaised _ hCurrent
  let e := s ∘ r
  have carry {A : Formula m} (ha : Derives Γ A) : Derives Δ1 (A.rename e) :=
    of_eq (SourceAlgebra.rename_comp A r s) (move (lift ha))
  have hFree := Derives.conjR (SyntaxMixedImageCodePairs.term_lists (e p.w) (base 6) (base 7)
    (e p.a) (e p.f) (e p.z) (e p.Big) (base 8) (base 9) (.conjR (.conjR (.conjR (.conjR hBaseRaised)))))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine ForcingDensityInstantiation.with_fresh_density_opening hZ2 Reln
    (e p.w) (e p.z) (e p.a) (e p.A) (e p.B) (e p.f) (e p.j) (e X) (e p.b) (e (p.Cr 1))
    (e p.Big) (e (p.P 1 0)) (e p.T) (e p.SNew) (e D) (e E) (s ∘ v)
    (of_eq (omega_rename _ e) (carry h.omega)) (of_eq (empty_rename _ e) (carry h.zero))
    (of_eq (successor_rename _ _ e) (carry h.first)) (of_eq (successor_rename _ _ e) (carry hc))
    (of_eq (successor_rename _ _ e) (carry hd))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ e) (carry hVar))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hTerm))
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ v s) (move hv))
    (of_eq (ForcingDensityCode.compiled_rename _ _ _ _ _ _ _ _ _ e) (carry hD))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hE)) (out.rename e) ?_
  intro l2 Δ2 t dv nodes opened fields hZ3 move2 hData hShell hOpen hFields
  let ρ := t ∘ e
  have lift2 {A : Formula m} (ha : Derives Γ A) : Derives Δ2 (A.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp A e t) (move2 (carry ha))
  have hp := exists_force_neg_at_density_condition hZ3 Reln
    (ρ p.w) (ρ p.z) (ρ p.a) (ρ p.A) (ρ p.B) (ρ p.f) (ρ p.j) (ρ p.K) (ρ N) (ρ X) (ρ p.b)
    (ρ (p.Cr 1)) (ρ p.Big) (ρ (p.P 1 0)) (ρ p.T) (ρ p.SNew) (ρ D) (ρ E) (ρ (p.layout 3))
    (ρ F) (ρ Bot) (t (base 9)) (t current) dv nodes (t ∘ s ∘ v) opened fields
    (of_eq (successor_rename _ _ ρ) (lift2 h.second))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 h.free))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 h.selected))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (lift2 hK))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (lift2 hNeg)) hData hShell hOpen hFields
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (lift2 hBot))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (move2 hFree))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (move2 hCurrent))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (lift2 h.background))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (lift2 hF))
    (of_eq (InternalProofCurry.result_rename test _ _ _ _ _ _ ρ) (lift2 pDensity))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (counterexampleWithDensity_rename p Reln X N D F Bot ρ).symm ?_
  apply HornBinderRules.intro_many 7 _ dv
  exact of_eq (by simp only [counterexampleWithDensityData_rename, DensityFrame.map_comp,
    assign_old, assign_slot, Function.comp_def])
    (show Derives Δ2 (counterexampleWithDensityData (p.map ρ) Reln (ρ X) (ρ N) (ρ D) (ρ F) (ρ Bot) dv)
      from .conjI hData hp)


private def existsForceNegRuntimeData {k m} (p : DensityFrame m) (Reln : Formula (k+2))
    (X F : Fin m) (v : Fin 4 → Fin m) : Formula m :=
  (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j X (v 0)).conj
    ((ForcingDensityCode.queryData Reln p.w p.a p.A p.B p.f p.j X p.z p.b p.T p.SNew (v 1) (v 2)).conj
      ((SyntaxAtomSyntax.zeroScalar p.w (v 3)).conj
        (counterexampleWithDensity p Reln X (v 0) (v 1) F (v 3))))

private theorem existsForceNegRuntimeData_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2))
    (X F : Fin m) (v : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (existsForceNegRuntimeData p Reln X F v).rename r =
      existsForceNegRuntimeData (p.map r) Reln (r X) (r F) (r ∘ v) := by
  simp only [existsForceNegRuntimeData, Formula.rename, ForcingNegCode.compiled_rename,
    ForcingDensityCode.queryData_rename, SyntaxAtomSyntax.zeroScalar_rename, counterexampleWithDensity_rename,
    DensityFrame.map, Function.comp_apply]

private def existsForceNegRuntime {k m} (p : DensityFrame m) (Reln : Formula (k+2))
    (X F : Fin m) : Formula m :=
  existsMany 4 (existsForceNegRuntimeData (p.map (old 4)) Reln (old 4 X) (old 4 F) (slot 4))

private theorem existsForceNegRuntime_rename {k m l} (p : DensityFrame m) (Reln : Formula (k+2))
    (X F : Fin m) (r : Fin m → Fin l) :
    (existsForceNegRuntime p Reln X F).rename r = existsForceNegRuntime (p.map r) Reln (r X) (r F) := by
  simp only [existsForceNegRuntime, existsMany_rename, existsForceNegRuntimeData_rename, lift_old,
    Function.comp_def, lift_slot, DensityFrame.map_comp]

private theorem exists_force_neg_at_frame {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n X F : Fin m)
    (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom n X))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X F)) :
    Derives Γ (existsForceNegRuntime p Reln X F) := by
  let out := existsForceNegRuntime p Reln X F
  have hSource := SyntaxMixedFormulaOutput.input_of_substituted h.zf p.w p.T p.SNew p.a p.f p.z p.b X F h.omega hF
  have hDensity := ForcingDensityCode.from_tables h.zf Reln p.w p.a p.A p.B p.f p.j X p.z p.b p.T p.SNew
    h.omega h.first h.second h.free h.selected (.conjL hSource) (.conjR hSource)
  have hNegative := ForcingNegCode.total h.zf Reln p.w p.a p.A p.f p.j X h.omega h.first h.free h.selected (.conjL hSource)
  have hFalse := SyntaxConstructors.exists_constructor h.zf 0 0 p.w Fin.elim0 h.omega (.eqRefl p.w)
  refine eliminate_objects h.zf 2 (fun r v => ForcingDensityCode.queryData Reln (r p.w) (r p.a) (r p.A)
    (r p.B) (r p.f) (r p.j) (r X) (r p.z) (r p.b) (r p.T) (r p.SNew) (v 0) (v 1)) hDensity out ?_
  intro l Δ r v hZ1 lift hv
  refine eliminate_objects hZ1 1 (fun s n => ForcingNegCode.compiled Reln (s (r p.w)) (s (r p.a))
    (s (r p.A)) (s (r p.f)) (s (r p.j)) (s (r X)) (n 0))
    (of_eq (by simp only [ForcingNegCode.existsCompiled, Formula.rename, Formula.liftRen, Fin.lastCases_last,
      Fin.lastCases_castSucc, ForcingNegCode.compiled_rename]; rfl) (lift hNegative)) (out.rename r) ?_
  intro l1 Δ1 s y hZ2 move hy
  let e := s ∘ r
  have carry {A : Formula m} (ha : Derives Γ A) : Derives Δ1 (A.rename e) :=
    of_eq (SourceAlgebra.rename_comp A r s) (move (lift ha))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t b => (Formula.mem (b 0) (t (e p.w))).conj
    (SyntaxAtomSyntax.zeroScalar (t (e p.w)) (b 0)))
    (of_eq (by simp only [SyntaxNodeSyntax.existsConstructor, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.zeroScalar, SyntaxAtomSyntax.zero_map, Formula.liftRen, Fin.lastCases_last,
      Fin.lastCases_castSucc]; rfl) (carry hFalse)) (out.rename e) ?_
  intro l2 Δ2 t b hZ3 move2 hb
  let ρ := t ∘ e
  have lift2 {A : Formula m} (ha : Derives Γ A) : Derives Δ2 (A.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp A e t) (move2 (carry ha))
  have hd := of_eq (ForcingDensityCode.queryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (move2 (move hv)))
  have hNeg := of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ t) (move2 hy)
  have hp := exists_force_neg_with_density_query (h.map ρ hZ3 (fun hd => lift2 hd)) Dom
    (ρ n) (ρ X) (t (y 0)) (t (s (v 0))) (t (s (v 1))) (ρ F) (b 0)
    (of_eq (formulaCode_rename _ _ _ _ ρ) (lift2 hn))
    (of_eq (p.compiled_rename Reln Dom n X ρ) (lift2 hX))
    hNeg (.conjL hd) (.conjR hd)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (lift2 hF)) (.conjR hb)
  let witnesses : Fin 4 → Fin l2 := Fin.cases (t (y 0))
    (Fin.cases (t (s (v 0))) (SetLanguage.args2 (t (s (v 1))) (b 0)))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (existsForceNegRuntime_rename p Reln X F ρ).symm ?_
  apply HornBinderRules.intro_many 4 _ witnesses
  exact of_eq (by simp only [existsForceNegRuntimeData_rename, DensityFrame.map_comp,
    assign_old, assign_slot, Function.comp_def])
    (show Derives Δ2 (existsForceNegRuntimeData (p.map ρ) Reln (ρ X) (ρ F) witnesses)
      from .conjI hNeg (.conjI hd (.conjI (.conjR hb) hp)))

/-- The original exists_force_neg, with its complete density opening,
negative compilation, selected table update and both Root proofs generated
from the common forcing runtime and the actual source query. -/
theorem exists_force_neg_from_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hn : Derives Γ (formulaCode w n a z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n X))
    (hF : Derives Γ (substituted w T SNew a f z b X F)) :
    Derives Γ (existsForceNegRuntime
      ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
      Reln X F) := by
  let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
    raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
  exact exists_force_neg_at_frame (DensityInputs.of_runtime (p := p) hZ hr hA hB hC) Dom n X F hn hX hF

private def existsForceNegRuntimeInput {k m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) : Formula m :=
    (ForcingRawModalBody.globalModalInput test Reln w z a f j b Big R S T SOld SNew
      A1 A2 A3 K Extra raw images Cr Refl Pre U0 P rows layout).conj
    ((successor A a).conj
    ((successor B A).conj
    ((successor C B).conj
    ((formulaCode w n a z).conj
    ((ForcingCodeRecursion.compiled Reln Dom w z f j a n X).conj
    (substituted w T SNew a f z b X F))))))

/-- Native ZF replay of the original counterexample step from the common runtime. -/
theorem exists_force_neg_runtime_kernel_certificate {k m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((existsForceNegRuntimeInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X F
    raw images Cr Refl Pre U0 P rows layout).imp
        (existsForceNegRuntime ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩ Reln X F)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := existsForceNegRuntimeInput Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X F
    raw images Cr Refl Pre U0 P rows layout
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  exact exists_force_neg_from_runtime (ZFContext.add (ZFContext.source_ZF m) Input) Reln Dom w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C n X F
    raw images Cr Refl Pre U0 P rows layout
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5) h6


/-- At the original witness condition r, the opened forcing implication
rejects the actual conjunction of the transported antecedent and the
negative witness. Use the same selected free table for both operands. -/
private theorem implication_witness_falsum_at_opening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b R D S Base j t p E G M O X NegY And Rebound Q Bot Left Right : Fin m)
    (Body : Fin m) (shell point : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b t))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t R D))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j p S))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j t E))
    (hRebind : Derives Γ (ForcingConditionRebind.compiled w a f A j And Rebound))
    (hShell : Derives Γ (ForcingNegCode.shellData w a A f M O Rebound Q shell))
    (hAnd : Derives Γ (binaryCode 0 w X NegY And))
    (hLeft : Derives Γ (substituted w R E a f z b X Left))
    (hRight : Derives Γ (substituted w R E a f z b NegY Right))
    (hG : Derives Γ (formulaCode w G z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hOpen : Derives Γ (ForcingRawModalBody.nestedData 2 w D S A f z b M O
      (shell 1) (shell 2) Body point))
    (pOpened : Derives Γ (implication test w z b G Body))
    (pMember : Derives Γ (implication test w z b G (point 1)))
    (pOrder : Derives Γ (implication test w z b G (point 2)))
    (pLeft : Derives Γ (implication test w z b G Left))
    (pRight : Derives Γ (implication test w z b G Right)) :
    Derives Γ (implication test w z b G Bot) := by
  have hSourceTail : Derives Γ (binaryCode 2 w Rebound (shell 0) (shell 1)) :=
    .conjL (.conjL (.conjR hShell))
  have hSourceBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w (shell 0)) :=
    .conjL (.conjL hShell)
  have hOpenLeft := Derives.conjL hOpen
  have hOpenRight := Derives.conjR hOpen
  have hRawTail := Derives.conjR (.conjR hOpenRight)
  have hOpenedTail := SyntaxMixedFormulaJudgment.target_type w D S A f z b (shell 1) (point 3) hRawTail
  have hOpenedOrder := SyntaxMixedFormulaJudgment.target_type w D S A f z b O (point 2)
    (.conjL (.conjR hOpenRight))
  have hMember := SyntaxMixedFormulaJudgment.target_type w D S A f z b M (point 1)
    (.conjL (.conjR hOpenLeft))
  have hInner := SyntaxMixedFormulaJudgment.target_type w D S A f z b (shell 2) (point 0)
    (.conjR (.conjR hOpenLeft))
  have pInner := ForcingDensityGuards.apply_under_background hZ w z b G (point 1) (point 0) Body
    hw hz hG hMember hInner (.conjL hOpenLeft) pMember pOpened
  have pTail := ForcingDensityGuards.apply_under_background hZ w z b G (point 2) (point 3) (point 0)
    hw hz hG hOpenedOrder hOpenedTail (.conjL hOpenRight) pOrder pInner
  have hLeftType := SyntaxMixedFormulaJudgment.target_type w R E a f z b X Left hLeft
  have hRightType := SyntaxMixedFormulaJudgment.target_type w R E a f z b NegY Right hRight
  have hLeftInput := SyntaxMixedFormulaOutput.input_of_substituted hZ w R E a f z b X Left hw hLeft
  have hRightInput := SyntaxMixedFormulaOutput.input_of_substituted hZ w R E a f z b NegY Right hw hRight
  have hType := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ w a f X NegY And hw hAnd))
    (.conjI (.conjR (FormulaCodeProperties.guards w X a f (.conjL hLeftInput)))
      (.conjI (.conjL hLeftInput) (.conjL hRightInput)))
  have hBotType := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot))
    (.conjR (FormulaCodeProperties.guards w G z b hG))
  have hQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ w R E a f z b And hw
    (.conjI hType (.conjR hLeftInput))
  let out := implication test w z b G Bot
  refine eliminate_objects hZ 1 (fun r v => substituted (r w) (r R) (r E) (r a) (r f) (r z) (r b)
    (r And) (v 0)) hQuery out ?_
  intro l Δ r v hZ1 lift hAndQuery
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hAnd1 := of_eq (binaryCode_rename 0 _ _ _ _ r) (lift hAnd)
  have hd := ForcingFormulaDiagram.binary_output hZ1 0 (r w) (r R) (r E) (r a) (r f) (r z) (r b)
    (r And) (r X) (r NegY) (v 0) hw1 hAnd1 hAndQuery
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  refine eliminate_objects hZ1 2 (fun s x => ForcingFormulaDiagram.binaryData 0 (s (r w)) (s (r R))
    (s (r E)) (s (r a)) (s (r f)) (s (r z)) (s (r b)) (s (r X)) (s (r NegY)) (s (v 0))
    (x 0) (x 1)) hd (implication test (r w) (r z) (r b) (r G) (r Bot)) ?_
  intro l1 Δ1 s x hZ2 move hx
  let ρ := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hz2 := of_eq (empty_rename _ ρ) (carry hz)
  have typed {F : Fin m} (h : Derives Γ (formulaCode w F z b)) :
      Derives Δ1 (formulaCode (ρ w) (ρ F) (ρ z) (ρ b)) :=
    of_eq (formulaCode_rename _ _ _ _ ρ) (carry h)
  have same_query (N F U : Fin l1) (hF : Derives Δ1 (substituted (ρ w) (ρ R) (ρ E) (ρ a)
      (ρ f) (ρ z) (ρ b) N F)) (hU : Derives Δ1 (substituted (ρ w) (ρ R) (ρ E) (ρ a) (ρ f)
      (ρ z) (ρ b) N U)) : Derives Δ1 (.equal F U) :=
    SyntaxMixedFormulaOutputInduction.unique hZ2 (ρ w) (ρ R) (ρ E) (ρ a) (ρ f) (ρ z) (ρ b) N F U hw2 hF hU
  have eLeft := same_query (ρ X) (x 0) (ρ Left) (.conjL (.conjR hx))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry hLeft))
  have eRight := same_query (ρ NegY) (x 1) (ρ Right) (.conjR (.conjR hx))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry hRight))
  have hPair := SyntaxRenameLogicalSubst.binary_y 0 (ρ w) (ρ Left) (x 1) (s (v 0)) (ρ Right) eRight
    (SyntaxRenameLogicalSubst.binary_x 0 (ρ w) (x 0) (x 1) (s (v 0)) (ρ Left) eLeft (.conjL hx))
  have pPair := ForcingProofContext.join hZ2 test (ρ w) (ρ z) (ρ b) (ρ G)
    (ρ Left) (ρ Right) (s (v 0)) hw2 hz2 (typed hG) (typed hLeftType) (typed hRightType) hPair
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pLeft))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pRight))
  have hDirect := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hAndQuery)
  have hTail := ForcingRawNegTail.canonical_code hZ2 (ρ w) (ρ z) (ρ a) (ρ A) (ρ f) (ρ b)
    (ρ R) (ρ D) (ρ S) (ρ Base) (ρ j) (ρ t) (ρ p) (ρ E) (ρ And) (ρ Rebound)
    (ρ (shell 0)) (ρ (shell 1)) (ρ (point 3)) (s (v 0)) (ρ Bot) hw2 hz2
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (carry ht))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ ρ) (carry hPrefix))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry hCurrent))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry hSelected))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ ρ) (carry hRebind))
    (of_eq (binaryCode_rename 2 _ _ _ _ ρ) (carry hSourceTail))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hSourceBot))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry hRawTail)) hDirect
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot))
  refine of_eq (implication_rename test _ _ _ _ _ s).symm ?_
  exact ForcingDensityGuards.apply_under_background hZ2 (ρ w) (ρ z) (ρ b) (ρ G)
    (s (v 0)) (ρ Bot) (ρ (point 3)) hw2 hz2 (typed hG)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hDirect) (typed hBotType) hTail pPair
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pTail))


/-- Forward implication at the original counterexample condition. Open the
actual substituted negative body, and identify its guards with the proved
member and order queries before deriving falsum in the original Root. -/
private theorem implication_witness_falsum {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b R D S Base j t p E G M O X NegY And Rebound Q Bot Left Right Body Member Order : Fin m)
    (shell : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b t))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t R D))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j p S))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j t E))
    (hRebind : Derives Γ (ForcingConditionRebind.compiled w a f A j And Rebound))
    (hShell : Derives Γ (ForcingNegCode.shellData w a A f M O Rebound Q shell))
    (hAnd : Derives Γ (binaryCode 0 w X NegY And))
    (hLeft : Derives Γ (substituted w R E a f z b X Left))
    (hRight : Derives Γ (substituted w R E a f z b NegY Right))
    (hBody : Derives Γ (substituted w D S A f z b (shell 3) Body))
    (hMember : Derives Γ (substituted w D S A f z b M Member))
    (hOrder : Derives Γ (substituted w D S A f z b O Order))
    (hG : Derives Γ (formulaCode w G z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (pOpened : Derives Γ (implication test w z b G Body))
    (pMember : Derives Γ (implication test w z b G Member))
    (pOrder : Derives Γ (implication test w z b G Order))
    (pLeft : Derives Γ (implication test w z b G Left))
    (pRight : Derives Γ (implication test w z b G Right)) :
    Derives Γ (implication test w z b G Bot) := by
  have hInner := Derives.conjL (.conjL (.conjR (.conjR hShell)))
  have hOuter := Derives.conjL (.conjL (.conjR (.conjR (.conjR hShell))))
  have hOpen := ForcingRawModalBody.nested_from_query hZ 2 w D S A f z b M O
    (shell 1) (shell 2) (shell 3) Body hw hOuter hInner hBody
  refine eliminate_objects hZ 4 (fun r v => ForcingRawModalBody.nestedData 2
    (r w) (r D) (r S) (r A) (r f) (r z) (r b) (r M) (r O) (r (shell 1)) (r (shell 2)) (r Body) v)
    hOpen (implication test w z b G Bot) ?_
  intro l Δ r v hZ1 lift hv
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have eMember := SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r D) (r S) (r A) (r f) (r z) (r b)
    (r M) (r Member) (v 1) hw1 (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hMember))
    (.conjL (.conjR (.conjL hv)))
  have eOrder := SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r D) (r S) (r A) (r f) (r z) (r b)
    (r O) (r Order) (v 2) hw1 (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hOrder))
    (.conjL (.conjR (.conjR hv)))
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  exact implication_witness_falsum_at_opening hZ1 (r w) (r z) (r a) (r A) (r f) (r b) (r R) (r D) (r S)
    (r Base) (r j) (r t) (r p) (r E) (r G) (r M) (r O) (r X) (r NegY) (r And) (r Rebound)
    (r Q) (r Bot) (r Left) (r Right) (r Body) (r ∘ shell) v hw1 (of_eq (empty_rename _ r) (lift hz))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hPrefix))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hCurrent))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRebind))
    (of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ shell r) (lift hShell))
    (of_eq (binaryCode_rename 0 _ _ _ _ r) (lift hAnd))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hLeft))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hRight))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hG))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (lift hBot)) hv
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pOpened))
    (witness_proof_output (r w) (r z) (r b) (r G) (r Member) (v 1) eMember
      (of_eq (implication_rename test _ _ _ _ _ r) (lift pMember)))
    (witness_proof_output (r w) (r z) (r b) (r G) (r Order) (v 2) eOrder
      (of_eq (implication_rename test _ _ _ _ _ r) (lift pOrder)))
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pLeft))
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pRight))



/-- Discharge the actual negative-witness existential in an extended
background, using the refutation of its very same freshly opened body. -/
private theorem discharge_refuted_counterexample {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b c d t L S Raw Bound Witness G Weak Local H Bot : Fin m)
    (images : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (hOpen : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f A b c d t L S
      Raw Bound Witness images u))
    (hH : Derives Γ (formulaCode w H z b))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G Weak))
    (hLocal : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak (u 8)) Local z d))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (pG : Derives Γ (implication test w z b H G))
    (pW : Derives Γ (implication test w z b H Witness))
    (pRefute : Derives Γ (implication test w z d Local Bot)) :
    Derives Γ (implication test w z b H Bot) := by
  have hi := Derives.conjL hOpen
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have hd := Derives.conjL (.conjR (.conjR (.conjR (.conjR hi))))
  have hMaps := Derives.conjL (.conjR (.conjL (.conjR hOpen)))
  have hId := Derives.conjL hMaps
  have hShift := Derives.conjL (.conjR hMaps)
  have hLift := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen)))))))
  have hBody := SyntaxMixedFormulaJudgment.target_type w (u 7) (images 9) A f z d Bound (u 8) (.conjL hLift)
  have hEx := Derives.conjL (.conjR hLift)
  have hAbstract := Derives.conjR (.conjR (.conjR hLift))
  have hWide := SyntaxWeakenFreeOutput.exists_at_codes hZ w z b d H (images 0) (images 1)
    hw hH hId hShift
  let out := implication test w z b H Bot
  refine eliminate_objects hZ 1 (fun r v => SyntaxWeakenFreeSyntax.weakened
    (r w) (r z) (r b) (r d) (r H) (v 0)) hWide out ?_
  intro l Δ r v hZ1 lift hWide1
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hWideType := SyntaxWeakenFreeOutput.target_type (r w) (r z) (r b) (r d) (r H) (v 0) hWide1
  refine with_coded_binary hZ1 false (r w) (r z) (r d) (v 0) (r (u 8)) hw1 hWideType
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hBody)) (out.rename r) ?_
  intro l1 Δ1 s C hZ2 move hAnd hC
  let ρ := s ∘ r
  have carry {P : Formula m} (h : Derives Γ P) : Derives Δ1 (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift h))
  have typed {F : Fin m} (h : Derives Γ (formulaCode w F z d)) :
      Derives Δ1 (formulaCode (ρ w) (ρ F) (ρ z) (ρ d)) :=
    of_eq (formulaCode_rename _ _ _ _ ρ) (carry h)
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hz2 := of_eq (empty_rename _ ρ) (carry hz)
  have hWide2 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ s) (move hWide1)
  have hWideT := of_eq (formulaCode_rename _ _ _ _ s) (move hWideType)
  have hWeak2 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ρ) (carry hWeak)
  have hWeakT := SyntaxWeakenFreeOutput.target_type (ρ w) (ρ z) (ρ b) (ρ d) (ρ G) (ρ Weak) hWeak2
  have pWide := ForcingOldParentInstance.raise_implication hZ2 test (ρ w) (ρ z) (ρ b) (ρ d)
    (ρ H) (ρ G) (s (v 0)) (ρ Weak) (ρ (images 0)) (ρ (images 1)) hw2 hz2
    (of_eq (successor_rename _ _ ρ) (carry hd))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (carry hId))
    (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ ρ) (carry hShift))
    hWide2 hWeak2 (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pG))
  have pA := ForcingRelationGuardProof.project hZ2 test false (ρ w) (ρ z) (ρ d)
    (s (v 0)) (ρ (u 8)) C hw2 hz2 hWideT (typed hBody) hC hAnd
  have pB := ForcingRelationGuardProof.project hZ2 test true (ρ w) (ρ z) (ρ d)
    (s (v 0)) (ρ (u 8)) C hw2 hz2 hWideT (typed hBody) hC hAnd
  have pWeak := ForcingRelationGuardProof.chain hZ2 test (ρ w) (ρ z) (ρ d)
    C (s (v 0)) (ρ Weak) hw2 hz2 hC hWideT hWeakT pA pWide
  have hLocal2 : Derives Δ1 (FormulaCodeConstructSyntax.typedAt 2 5 (ρ w)
      (SyntaxAtomSyntax.two (ρ Weak) (ρ (u 8))) (ρ Local) (ρ z) (ρ d)) :=
    of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]) (carry hLocal)
  have pLocal := ForcingProofContext.join hZ2 test (ρ w) (ρ z) (ρ d) C (ρ Weak) (ρ (u 8)) (ρ Local)
    hw2 hz2 hC hWeakT (typed hBody) (.conjL hLocal2) pWeak pB
  have hBotNew := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ2 false
    (ρ w) (ρ z) (ρ d) (ρ Bot) hw2 (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot))))
    (.conjR (FormulaCodeProperties.guards (ρ w) C (ρ z) (ρ d) hC))
  have pBot := ForcingRelationGuardProof.chain hZ2 test (ρ w) (ρ z) (ρ d) C (ρ Local) (ρ Bot)
    hw2 hz2 hC (.conjR hLocal2) hBotNew pLocal
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pRefute))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  exact of_eq (implication_rename test _ _ _ _ _ ρ).symm
    (ForcingDensityGuards.negative_witness_discharge hZ2 (ρ w) (ρ z) (ρ b) (ρ c) (ρ d) (ρ H)
      (s (v 0)) (ρ (u 8)) (ρ (u 4)) (ρ Witness) C (ρ Bot) hw2 hz2
      (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hH)) hWide2
      (of_eq (SyntaxTopFormulaSyntax.abstracted_rename _ _ _ _ _ _ _ ρ) (carry hAbstract))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename 10 _ _ _ ρ) (carry hEx)) hAnd
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot))
      (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pW)) pBot)


/-- The forward argument from the refutation of the actual negative witness
body. Eliminate its existential and discharge nonforcing in the original
proof calculus, retaining the same substituted consequent. -/
private theorem force_from_opened_witness_refutation {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f j N b L S M O G F Bot c d t Weak Local : Fin m)
    (v : Fin 5 → Fin m) (images : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hG : Derives Γ (formulaCode w G z b)) (hF : Derives Γ (formulaCode w F z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hWitness : Derives Γ (existsForceNegAt w z a A f j N b L S M O G F Bot v))
    (hOpen : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f A b c d t L S
      (v 3) (v 2) (v 4) images u))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G Weak))
    (hLocalOrig : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak (u 8)) Local z d))
    (pRefute : Derives Γ (implication test w z d Local Bot)) :
    Derives Γ (implication test w z b G F) := by
  let W := v 4
  have hW := SyntaxMixedFormulaJudgment.target_type w L S a f z b (v 3) W
    (.conjR (.conjR (.conjR (.conjR (.conjL hWitness)))))
  have hBottom := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot))
    (.conjR (FormulaCodeProperties.guards w F z b hF))
  refine by_coded_contradiction hZ w z b G F Bot hw hz hG hF hBot ?_
  intro l Δ r R H hZ1 lift hR hH pHG pR
  have hCase : Derives Δ (nonforcingCounterexample (r w) (r z) (r b) (r G) (r F) (r W) (r Bot)) :=
    of_eq (nonforcingCounterexample_rename _ _ _ _ _ _ _ r) (lift (.conjR hWitness))
  refine eliminate_objects hZ1 1 (fun s u => (binaryCode 2 (s (r w)) (s (r F)) (s (r Bot)) (u 0)).conj
    (InternalProofCurry.result test (s (r w)) (s (r z)) (s (r b)) (s (r G)) (u 0) (s (r W))))
    hCase (implication test (r w) (r z) (r b) H (r Bot)) ?_
  intro l1 Δ1 s u' hZ2 move hu
  let ρ := s ∘ r
  have carry {P : Formula m} (h : Derives Γ P) : Derives Δ1 (P.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp P r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ ρ) (carry hw)
  have hz2 := of_eq (empty_rename _ ρ) (carry hz)
  have typed {A : Fin m} (h : Derives Γ (formulaCode w A z b)) :
      Derives Δ1 (formulaCode (ρ w) (ρ A) (ρ z) (ρ b)) :=
    of_eq (formulaCode_rename _ _ _ _ ρ) (carry h)
  have hLocal := of_eq (formulaCode_rename _ _ _ _ s) (move hH)
  have pGlobal := of_eq (implication_rename test _ _ _ _ _ s) (move pHG)
  have hNotF := Derives.conjL hu
  have hNotFType := Derives.impE
    (.conjR (FormulaCodeKnownLogical.binary2_iff hZ2 (ρ w) (ρ z) (ρ b) (ρ F) (ρ Bot) (u' 0) hw2 hNotF))
    (.conjI (.conjR (FormulaCodeProperties.guards (ρ w) (ρ F) (ρ z) (ρ b) (typed hF)))
      (.conjI (typed hF) (typed hBottom)))
  have same := SyntaxConstructors.unique hZ2 2 7 (ρ w) (SyntaxAtomSyntax.two (ρ F) (ρ Bot))
    (s R) (u' 0) hw2 (of_eq (binaryCode_rename 2 _ _ _ _ s) (move hR)) hNotF
  have pNotF := witness_proof_output (ρ w) (ρ z) (ρ b) (s H) (s R) (u' 0) same
    (of_eq (implication_rename test _ _ _ _ _ s) (move pR))
  have pWitness := apply_curried_under_background hZ2 (ρ w) (ρ z) (ρ b)
    (ρ G) (s H) (u' 0) (ρ W) hw2 hz2 (typed hG) hLocal hNotFType (typed hW)
    pGlobal pNotF (.conjR hu)
  have hLocal2 : Derives Δ1 (FormulaCodeConstructSyntax.typedAt 2 5 (ρ w)
      (SyntaxAtomSyntax.two (ρ Weak) (ρ (u 8))) (ρ Local) (ρ z) (ρ d)) :=
    of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]) (carry hLocalOrig)
  exact of_eq (implication_rename test _ _ _ _ _ s).symm
    (discharge_refuted_counterexample hZ2 (ρ w) (ρ z) (ρ a) (ρ A) (ρ f) (ρ b) (ρ c) (ρ d)
      (ρ t) (ρ L) (ρ S) (ρ (v 3)) (ρ (v 2)) (ρ W) (ρ G) (ρ Weak) (ρ Local) (s H) (ρ Bot)
      (ρ ∘ images) (ρ ∘ u)
      (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ images u ρ) (carry hOpen))
      hLocal
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ρ) (carry hWeak)) hLocal2
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry hBot)) pGlobal pWitness
      (of_eq (implication_rename test _ _ _ _ _ ρ) (carry pRefute)))

/-- The forward source argument on the actual opened witness. The negative
forcing operand is obtained from that existential body, and the antecedent
is the transported query on the same selected free table. -/
theorem force_implication_from_opened_witness {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f j Y N b L S M O G F Bot c d t Weak Local : Fin m)
    (Base p q OldP Selected PM PO X And Rebound Q Left Body Member Order : Fin m)
    (v : Fin 5 → Fin m) (images : Fin 10 → Fin m) (u : Fin 9 → Fin m) (x shell : Fin 4 → Fin m)
    (hWitness : Derives Γ (existsForceNegAt w z a A f j N b L S M O G F Bot v))
    (hOpen : Derives Γ (ForcingFreshParentOpening.quantifiedData false w z a f A b c d t L S
      (v 3) (v 2) (v 4) images u))
    (hFields : Derives Γ (ForcingRawModalBody.nestedData 0 w (u 7) (images 9) A f z d M O
      (v 0) (v 1) (u 8) x))
    (hNegative : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y N))
    (hG : Derives Γ (formulaCode w G z b))
    (hF : Derives Γ (substituted w L S a f z b Y F))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G Weak))
    (hLocal : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak (u 8)) Local z d))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hOldP : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j p OldP))
    (hOldQ : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j q (images 9)))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j t Selected))
    (hRebind : Derives Γ (ForcingConditionRebind.compiled w a f A j And Rebound))
    (hShell : Derives Γ (ForcingNegCode.shellData w a A f PM PO Rebound Q shell))
    (hAnd : Derives Γ (binaryCode 0 w X N And))
    (hLeft : Derives Γ (substituted w (images 8) Selected a f z d X Left))
    (hBody : Derives Γ (substituted w (u 7) OldP A f z d (shell 3) Body))
    (hMember : Derives Γ (substituted w (u 7) OldP A f z d PM Member))
    (hOrder : Derives Γ (substituted w (u 7) OldP A f z d PO Order))
    (pOpened : Derives Γ (implication test w z d Local Body))
    (pMember : Derives Γ (implication test w z d Local Member))
    (pOrder : Derives Γ (implication test w z d Local Order))
    (pLeft : Derives Γ (implication test w z d Local Left)) :
    Derives Γ (implication test w z b G F) := by
  have hi := Derives.conjL hOpen
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have ht : Derives Γ (SyntaxTermSyntax.term w z d t) :=
    .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi))))))
  have hConsTail := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen))))))
  have hPrefix : Derives Γ (StructuralListSyntax.consCode w t (images 8) (u 7)) := .conjL hConsTail
  have hBodyType := SyntaxMixedFormulaJudgment.target_type w (u 7) (images 9) A f z d (v 2) (u 8)
    (.conjL (.conjR hConsTail))
  have hFieldsLeft := Derives.conjL hFields
  have hFieldsRight := Derives.conjR hFields
  have hRawNeg : Derives Γ (substituted w (u 7) (images 9) A f z d (v 0) (x 3)) :=
    .conjR (.conjR hFieldsRight)
  have query_type {Raw Output : Fin m}
      (h : Derives Γ (substituted w (u 7) (images 9) A f z d Raw Output)) :
      Derives Γ (formulaCode w Output z d) :=
    SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ h
  have hM := query_type (.conjL (.conjR hFieldsLeft))
  have hO := query_type (.conjL (.conjR hFieldsRight))
  have hInner := query_type (.conjR (.conjR hFieldsLeft))
  have hNeg := query_type hRawNeg
  have hWeakType := SyntaxWeakenFreeOutput.target_type w z b d G Weak hWeak
  have hLocalType := Derives.conjR hLocal
  have pBody := ForcingRelationGuardProof.project hZ test true w z d Weak (u 8) Local
    hw hz hWeakType hBodyType hLocalType (.conjL hLocal)
  have pInner := ForcingRelationGuardProof.chain hZ test w z d Local (u 8) (x 0)
    hw hz hLocalType hBodyType hInner pBody
    (ForcingRelationGuardProof.project hZ test true w z d (x 1) (x 0) (u 8)
      hw hz hM hInner hBodyType (.conjL hFieldsLeft))
  have pRight := ForcingRelationGuardProof.chain hZ test w z d Local (x 0) (x 3)
    hw hz hLocalType hInner hNeg pInner
    (ForcingRelationGuardProof.project hZ test true w z d (x 2) (x 3) (x 0)
      hw hz hO hNeg hInner (.conjL hFieldsRight))
  have hSelectedTables := Derives.conjR
    (SyntaxMixedFormulaOutput.input_of_substituted hZ w (images 8) Selected a f z d X Left hw hLeft)
  have hRight := ForcingRawNegTail.query_after_selected_replacement hZ
    w z a A f d (images 8) (u 7) (images 9) Base j t q Selected N (v 0) (x 3)
    hw hz ht hPrefix hOldQ hSelected (ForcingNegCode.compiled_type Reln w a A f j Y N hNegative)
    (.conjL (.conjL hWitness)) hRawNeg hSelectedTables
  have pRefute := implication_witness_falsum hZ
    w z a A f d (images 8) (u 7) OldP Base j t p Selected Local PM PO X N And Rebound Q Bot Left (x 3)
    Body Member Order shell hw hz ht hPrefix hOldP hSelected hRebind hShell hAnd hLeft hRight hBody
    hMember hOrder hLocalType hBot pOpened pMember pOrder pLeft pRight
  exact force_from_opened_witness_refutation hZ w z a A f j N b L S M O G F Bot c d t Weak Local v images u
    hw hz hG (SyntaxMixedFormulaJudgment.target_type w L S a f z b Y F hF) hBot hWitness hOpen hWeak hLocal pRefute

private def forceImplicationOpenedWitnessInput {k m}
    (Reln : Formula (k+2))
    (w z a A f j Y N b L S M O G F Bot c d t Weak Local : Fin m)
    (Base p q OldP Selected PM PO X And Rebound Q Left Body Member Order : Fin m)
    (v : Fin 5 → Fin m) (images : Fin 10 → Fin m) (u : Fin 9 → Fin m) (x shell : Fin 4 → Fin m) : Formula m :=
    (existsForceNegAt w z a A f j N b L S M O G F Bot v).conj
    ((ForcingFreshParentOpening.quantifiedData false w z a f A b c d t L S
      (v 3) (v 2) (v 4) images u).conj
    ((ForcingRawModalBody.nestedData 0 w (u 7) (images 9) A f z d M O
      (v 0) (v 1) (u 8) x).conj
    ((ForcingNegCode.compiled Reln w a A f j Y N).conj
    ((formulaCode w G z b).conj
    ((substituted w L S a f z b Y F).conj
    ((SyntaxWeakenFreeSyntax.weakened w z b d G Weak).conj
    ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak (u 8)) Local z d).conj
    ((SyntaxAtomSyntax.zeroScalar w Bot).conj
    ((ForcingReflexiveImages.replacement w f z d Base j p OldP).conj
    ((ForcingReflexiveImages.replacement w f z d Base j q (images 9)).conj
    ((ForcingReflexiveImages.replacement w f z d Base j t Selected).conj
    ((ForcingConditionRebind.compiled w a f A j And Rebound).conj
    ((ForcingNegCode.shellData w a A f PM PO Rebound Q shell).conj
    ((binaryCode 0 w X N And).conj
    ((substituted w (images 8) Selected a f z d X Left).conj
    ((substituted w (u 7) OldP A f z d (shell 3) Body).conj
    ((substituted w (u 7) OldP A f z d PM Member).conj
    ((substituted w (u 7) OldP A f z d PO Order).conj
    ((implication test w z d Local Body).conj
    ((implication test w z d Local Member).conj
    ((implication test w z d Local Order).conj
    (implication test w z d Local Left))))))))))))))))))))))

/-- The original forward implication at the actual opened counterexample condition. -/
theorem force_implication_opened_witness_kernel_certificate {k m}
    (Reln : Formula (k+2))
    (w z a A f j Y N b L S M O G F Bot c d t Weak Local : Fin m)
    (Base p q OldP Selected PM PO X And Rebound Q Left Body Member Order : Fin m)
    (v : Fin 5 → Fin m) (images : Fin 10 → Fin m) (u : Fin 9 → Fin m) (x shell : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((forceImplicationOpenedWitnessInput Reln w z a A f j Y N b L S M O G F Bot c d t Weak Local
    Base p q OldP Selected PM PO X And Rebound Q Left Body Member Order v images u x shell).imp
        (implication test w z b G F)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := forceImplicationOpenedWitnessInput Reln w z a A f j Y N b L S M O G F Bot c d t Weak Local
    Base p q OldP Selected PM PO X And Rebound Q Left Body Member Order v images u x shell
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  have h15 := Derives.conjR h14
  have h16 := Derives.conjR h15
  have h17 := Derives.conjR h16
  have h18 := Derives.conjR h17
  have h19 := Derives.conjR h18
  have h20 := Derives.conjR h19
  have h21 := Derives.conjR h20
  have h22 := Derives.conjR h21
  exact force_implication_from_opened_witness (ZFContext.add (ZFContext.source_ZF m) Input) Reln w z a A f j Y N b L S M O G F Bot c d t Weak Local
    Base p q OldP Selected PM PO X And Rebound Q Left Body Member Order v images u x shell
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) (.conjL h14) (.conjL h15) (.conjL h16) (.conjL h17)
    (.conjL h18) (.conjL h19) (.conjL h20) (.conjL h21) h22


/-- Open the actual compiled implication at the counterexample's fresh
condition. Its negative operand is identified with the very same negative
compiler used by the counterexample. The parent Root is instantiated at
that fresh term, then placed in the background containing the witness. -/
private theorem with_normalized_implication_at_witness {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f j b c d t R S X Y N Q Parent G Weak Witness Local Prefix : Fin m)
    (images : Fin 10 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hc : Derives Γ (successor c z)) (hd : Derives Γ (successor d b))
    (hVar : Derives Γ (SyntaxVariableSyntax.code false w z t))
    (ht : Derives Γ (SyntaxTermSyntax.term w z d t))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y N))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j X Y Q))
    (hParent : Derives Γ (substituted w R S a f z b Q Parent))
    (hImages : Derives Γ (ForcingWeakenedImages.data w a f z b d R S images))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t (images 8) Prefix))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G Weak))
    (hWitness : Derives Γ (formulaCode w Witness z d))
    (hLocal : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak Witness) Local z d))
    (pParent : Derives Γ (implication test w z b G Parent))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (And Body : Fin l) (cv : Fin 5 → Fin l)
      (shell : Fin 4 → Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode 0 (r w) (r X) (r N) And) →
      Derives Δ (ForcingNegCode.data Reln (r w) (r a) (r A) (r f) (r j) And (r Q) cv) →
      Derives Δ (ForcingNegCode.shellData (r w) (r a) (r A) (r f) (cv 3) (cv 4) (cv 2) (r Q) shell) →
      Derives Δ (substituted (r w) (r Prefix) (r (images 9)) (r A) (r f) (r z) (r d) (shell 3) Body) →
      Derives Δ (ForcingRawModalBody.guarded Reln (r w) (r Prefix) (r (images 9)) (r A) (r f) (r z)
        (r d) (r t) (cv 1) (cv 3) (cv 4) (shell 1) (shell 2) Body) →
      Derives Δ (implication test (r w) (r z) (r d) (r Local) Body) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 2 (fun r v =>
    (ForcingNegCode.compiled Reln (r w) (r a) (r A) (r f) (r j) (r Y) (v 0)).conj
      ((FormulaCodeConstructSyntax.typedAt 2 5 (r w) (SyntaxAtomSyntax.two (r X) (v 0))
        (v 1) (r a) (r f)).conj
        (ForcingNegCode.compiled Reln (r w) (r a) (r A) (r f) (r j) (v 1) (r Q))))
    hImp out ?_
  intro l Δ r v hZ1 lift hv
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have eNeg := ForcingNegCode.unique hZ1 Reln (r w) (r a) (r A) (r f) (r j)
    (r Y) (v 0) (r N) hw1 (.conjL hv)
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (lift hNeg))
  have hAnd := SyntaxRenameLogicalSubst.binary_y 0 (r w) (r X) (v 0) (v 1) (r N) eNeg
    (.conjL (.conjL (.conjR hv)))
  refine eliminate_objects hZ1 5 (fun s y => ForcingNegCode.data Reln (s (r w)) (s (r a)) (s (r A))
    (s (r f)) (s (r j)) (s (v 1)) (s (r Q)) y) (.conjR (.conjR (.conjR hv))) (out.rename r) ?_
  intro l1 Δ1 s cv hZ2 move hCompiler
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hShell := Derives.conjR (.conjR (.conjR (.conjR hCompiler)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 4 (fun u sh => ForcingNegCode.shellData (u (e w)) (u (e a))
    (u (e A)) (u (e f)) (u (cv 3)) (u (cv 4)) (u (cv 2)) (u (e Q)) sh)
    hShell (out.rename e) ?_
  intro l2 Δ2 u shell hZ3 move2 hs
  let ρ := u ∘ e
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e u) (move2 (carry h))
  have hw2 := of_eq (omega_rename _ ρ) (carry2 hw)
  have hz2 := of_eq (empty_rename _ ρ) (carry2 hz)
  have hTrueInput : Derives Δ2 (ForcingFreshParentOpening.input (ρ w) (ρ z) (ρ a) (ρ f) (ρ A)
      (ρ b) (ρ c) (ρ d) (ρ t) (ρ R) (ρ S) (ρ Q) (shell 3) (ρ Parent)) :=
    .conjI hw2 (.conjI hz2 (.conjI (of_eq (successor_rename _ _ ρ) (carry2 hA))
      (.conjI (of_eq (successor_rename _ _ ρ) (carry2 hc)) (.conjI (of_eq (successor_rename _ _ ρ) (carry2 hd))
        (.conjI (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ ρ) (carry2 hVar))
          (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (carry2 ht))
            (.conjI (.conjL (.conjR (.conjR (.conjR (.conjR hs)))))
              (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry2 hParent)))))))))
  have hOpen := ForcingFreshParentOpening.produce_at_images hZ3 (ρ w) (ρ z) (ρ a) (ρ f) (ρ A)
    (ρ b) (ρ c) (ρ d) (ρ t) (ρ R) (ρ S) (ρ Q) (shell 3) (ρ Parent) (ρ ∘ images) hTrueInput
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images ρ) (carry2 hImages))
  refine of_eq (SourceAlgebra.rename_comp out e u).symm ?_
  refine eliminate_objects hZ3 9 (fun σ x => ForcingFreshParentOpening.data (σ (ρ w)) (σ (ρ z))
    (σ (ρ a)) (σ (ρ f)) (σ (ρ A)) (σ (ρ b)) (σ (ρ c)) (σ (ρ d)) (σ (ρ t)) (σ (ρ R)) (σ (ρ S))
    (σ (ρ Q)) (σ (shell 3)) (σ (ρ Parent)) (σ ∘ ρ ∘ images) x) hOpen (out.rename ρ) ?_
  intro l3 Δ3 σ x hZ4 finish hx
  let Rn := σ ∘ ρ
  have lift3 {F : Formula m} (h : Derives Γ F) : Derives Δ3 (F.rename Rn) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (finish (carry2 h))
  have hw3 := of_eq (omega_rename _ Rn) (lift3 hw)
  have hz3 := of_eq (empty_rename _ Rn) (lift3 hz)
  have hWeak3 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ Rn) (lift3 hWeak)
  have pOpen := ForcingOldParentInstance.from_opened hZ4 test (Rn w) (Rn z) (Rn a) (Rn f) (Rn A)
    (Rn b) (Rn c) (Rn d) (Rn t) (Rn R) (Rn S) (Rn Q) (σ (shell 3)) (Rn Parent)
    (Rn G) (Rn Weak) (Rn ∘ images) x hx hWeak3
    (of_eq (implication_rename test _ _ _ _ _ Rn) (lift3 pParent))
  have hImages3 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images Rn) (lift3 hImages)
  have hBound := Derives.conjL (SyntaxMixedImageCodePairs.term_lists (Rn w) (Rn (images 6)) (Rn (images 7))
    (Rn a) (Rn f) (Rn z) (Rn d) (Rn (images 8)) (Rn (images 9))
    (.conjR (.conjR (.conjR (.conjR hImages3)))))
  have hTermNat := SyntaxTerms.range hZ4 (Rn w) (Rn z) (Rn d) (Rn t) hw3
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ Rn) (lift3 ht))
  have hRest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hx))))))
  have ePrefix := StructuralConsUnique.unique hZ4 (Rn w) (Rn t) (Rn (images 8)) (x 7) (Rn Prefix)
    hw3 hTermNat (.conjL (.conjL (.conjR (.conjR hBound)))) (.conjL hRest)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ Rn) (lift3 hPrefix))
  have hOpened := SyntaxMixedFormulaJudgmentSubst.subst_r (Rn w) (x 7) (Rn (images 9)) (Rn A) (Rn f)
    (Rn z) (Rn d) (σ (shell 3)) (x 8) (Rn Prefix) ePrefix (.conjL (.conjR hRest))
  have hWeakType := SyntaxWeakenFreeOutput.target_type (Rn w) (Rn z) (Rn b) (Rn d) (Rn G) (Rn Weak) hWeak3
  have hLocal3 : Derives Δ3 (FormulaCodeConstructSyntax.typedAt 2 5 (Rn w)
      (SyntaxAtomSyntax.two (Rn Weak) (Rn Witness)) (Rn Local) (Rn z) (Rn d)) :=
    of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]) (lift3 hLocal)
  have pWeak := ForcingRelationGuardProof.project hZ4 test false (Rn w) (Rn z) (Rn d)
    (Rn Weak) (Rn Witness) (Rn Local) hw3 hz3 hWeakType
    (of_eq (formulaCode_rename _ _ _ _ Rn) (lift3 hWitness)) (.conjR hLocal3) (.conjL hLocal3)
  have pLocal := ForcingRelationGuardProof.chain hZ4 test (Rn w) (Rn z) (Rn d) (Rn Local) (Rn Weak) (x 8)
    hw3 hz3 (.conjR hLocal3) hWeakType (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hOpened) pWeak pOpen
  have moveShell {F : Formula l1} (h : Derives Δ1 F) : Derives Δ3 (F.rename (σ ∘ u)) :=
    of_eq (SourceAlgebra.rename_comp F u σ) (finish (move2 h))
  have hAnd3 := of_eq (binaryCode_rename 0 _ _ _ _ (σ ∘ u ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s (σ ∘ u)) (moveShell (move hAnd)))
  have hCompiler3 := of_eq (ForcingNegCode.data_rename Reln _ _ _ _ _ _ _ cv (σ ∘ u)) (moveShell hCompiler)
  have hShell3 := of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ shell σ) (finish hs)
  let c3 := σ ∘ u ∘ cv
  let s3 := σ ∘ shell
  have hRawShell : Derives Δ3 (ForcingRawModalBody.shell (Rn w) (Rn Q) (c3 3) (c3 4) (s3 1) (s3 2) (s3 3)) :=
    .conjI (.conjL (.conjR (.conjR (.conjR (.conjR hShell3)))))
      (.conjI (.conjL (.conjL (.conjR (.conjR (.conjR hShell3))))) (.conjL (.conjL (.conjR (.conjR hShell3)))))
  have hGuards := ForcingRawModalBody.from_shell hZ4 Reln (Rn w) (Rn z) (Rn a) (Rn f) (Rn A) (Rn b)
    (Rn c) (Rn d) (Rn t) (Rn R) (Rn S) (Rn Q) (s3 3) (Rn Parent) (c3 0) (c3 1) (c3 3) (c3 4)
    (s3 1) (s3 2) (s3 3) (Rn ∘ images) x hx hRawShell (.conjL hCompiler3)
    (.conjL (.conjR (.conjR hCompiler3))) (.conjL (.conjR (.conjR (.conjR hCompiler3))))
  let Guard := ForcingRawModalBody.guarded Reln (Rn w).castSucc (Fin.last l3) (Rn (images 9)).castSucc
    (Rn A).castSucc (Rn f).castSucc (Rn z).castSucc (Rn d).castSucc (Rn t).castSucc (c3 1).castSucc
    (c3 3).castSucc (c3 4).castSucc (s3 1).castSucc (s3 2).castSucc (x 8).castSucc
  have match_prefix (F : Fin l3) : Guard.instantiate F = ForcingRawModalBody.guarded Reln (Rn w) F
      (Rn (images 9)) (Rn A) (Rn f) (Rn z) (Rn d) (Rn t) (c3 1) (c3 3) (c3 4) (s3 1) (s3 2) (x 8) := by
    simp only [Guard, Formula.instantiate, ForcingRawModalBody.guarded_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq]
  have hGuards3 := of_eq (match_prefix (Rn Prefix)) (.eqSubst Guard ePrefix (of_eq (match_prefix (x 7)).symm hGuards))
  exact of_eq (SourceAlgebra.rename_comp out ρ σ).symm
    (use Rn (σ (u (s (v 1)))) (x 8) (σ ∘ u ∘ cv) (σ ∘ shell) hZ4 lift3 hAnd3
      hCompiler3 hShell3 hOpened hGuards3 pLocal)


private def normalizedImplicationOpeningData {k m} (Reln : Formula (k+2))
    (w z a A f j d t Prefix S X N Q Local : Fin m) (v : Fin 11 → Fin m) : Formula m :=
  let cv : Fin 5 → Fin m := fun i => v (i.castAdd 4).succ.succ
  let sh : Fin 4 → Fin m := fun i => v (i.natAdd 5).succ.succ
  (binaryCode 0 w X N (v 0)).conj
    ((ForcingNegCode.data Reln w a A f j (v 0) Q cv).conj
      ((ForcingNegCode.shellData w a A f (cv 3) (cv 4) (cv 2) Q sh).conj
        ((substituted w Prefix S A f z d (sh 3) (v 1)).conj
          ((ForcingRawModalBody.guarded Reln w Prefix S A f z d t (cv 1) (cv 3) (cv 4)
            (sh 1) (sh 2) (v 1)).conj
            (implication test w z d Local (v 1))))))

private theorem normalizedImplicationOpeningData_rename {k m l} (Reln : Formula (k+2))
    (w z a A f j d t Prefix S X N Q Local : Fin m) (v : Fin 11 → Fin m) (r : Fin m → Fin l) :
    (normalizedImplicationOpeningData Reln w z a A f j d t Prefix S X N Q Local v).rename r =
      normalizedImplicationOpeningData Reln (r w) (r z) (r a) (r A) (r f) (r j) (r d) (r t)
        (r Prefix) (r S) (r X) (r N) (r Q) (r Local) (r ∘ v) := by
  simp only [normalizedImplicationOpeningData, Formula.rename, binaryCode_rename,
    ForcingNegCode.data_rename, ForcingNegCode.shellData_rename, substituted_rename,
    ForcingRawModalBody.guarded_rename, implication_rename, Function.comp_apply]

private def normalizedImplicationOpening {k m} (Reln : Formula (k+2))
    (w z a A f j d t Prefix S X N Q Local : Fin m) : Formula m :=
  existsMany 11 (normalizedImplicationOpeningData Reln (old 11 w) (old 11 z) (old 11 a) (old 11 A)
    (old 11 f) (old 11 j) (old 11 d) (old 11 t) (old 11 Prefix) (old 11 S) (old 11 X) (old 11 N)
    (old 11 Q) (old 11 Local) (slot 11))

private theorem normalizedImplicationOpening_rename {k m l} (Reln : Formula (k+2))
    (w z a A f j d t Prefix S X N Q Local : Fin m) (r : Fin m → Fin l) :
    (normalizedImplicationOpening Reln w z a A f j d t Prefix S X N Q Local).rename r =
      normalizedImplicationOpening Reln (r w) (r z) (r a) (r A) (r f) (r j) (r d) (r t)
        (r Prefix) (r S) (r X) (r N) (r Q) (r Local) := by
  simp only [normalizedImplicationOpening, existsMany_rename, normalizedImplicationOpeningData_rename,
    lift_old, lift_slot, Function.comp_def]

/-- The actual normalized implication, with the compiled operands, opened
guard queries and original Root retained at the counterexample condition. -/
private theorem normalized_implication_opening_at_witness {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f j b c d t R S X Y N Q Parent G Weak Witness Local Prefix : Fin m)
    (images : Fin 10 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hc : Derives Γ (successor c z)) (hd : Derives Γ (successor d b))
    (hVar : Derives Γ (SyntaxVariableSyntax.code false w z t))
    (ht : Derives Γ (SyntaxTermSyntax.term w z d t))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y N))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j X Y Q))
    (hParent : Derives Γ (substituted w R S a f z b Q Parent))
    (hImages : Derives Γ (ForcingWeakenedImages.data w a f z b d R S images))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t (images 8) Prefix))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G Weak))
    (hWitness : Derives Γ (formulaCode w Witness z d))
    (hLocal : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak Witness) Local z d))
    (pParent : Derives Γ (implication test w z b G Parent)) :
    Derives Γ (normalizedImplicationOpening Reln w z a A f j d t Prefix (images 9) X N Q Local) := by
  refine with_normalized_implication_at_witness hZ Reln w z a A f j b c d t R S X Y N Q Parent G Weak
    Witness Local Prefix images hw hz hA hc hd hVar ht hNeg hImp hParent hImages hPrefix hWeak hWitness
    hLocal pParent _ ?_
  intro l Δ r And Body cv shell _ _ hAnd hCode hShell hBody hGuard pBody
  let values : Fin 11 → Fin l := Fin.cases And (Fin.cases Body (fun i => Fin.addCases (m := 5) (n := 4) (motive := fun _ => Fin l) cv shell i))
  have first : values 0 = And := rfl
  have second : values 1 = Body := rfl
  have compiler (i : Fin 5) : values (i.castAdd 4).succ.succ = cv i := by
    simp only [values, Fin.cases_succ, Fin.addCases_left]
  have shellFields (i : Fin 4) : values (i.natAdd 5).succ.succ = shell i := by
    simp only [values, Fin.cases_succ, Fin.addCases_right]
  have compilerFn := funext compiler
  have shellFn := funext shellFields
  have result : Derives Δ (normalizedImplicationOpeningData Reln (r w) (r z) (r a) (r A) (r f) (r j)
      (r d) (r t) (r Prefix) (r (images 9)) (r X) (r N) (r Q) (r Local) values) := by
    simpa only [normalizedImplicationOpeningData, first, second, compilerFn, shellFn, compiler, shellFields]
      using Derives.conjI hAnd (.conjI hCode (.conjI hShell (.conjI hBody (.conjI hGuard pBody))))
  refine of_eq (normalizedImplicationOpening_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).symm ?_
  let B := normalizedImplicationOpeningData Reln (old 11 (r w)) (old 11 (r z)) (old 11 (r a))
    (old 11 (r A)) (old 11 (r f)) (old 11 (r j)) (old 11 (r d)) (old 11 (r t))
    (old 11 (r Prefix)) (old 11 (r (images 9))) (old 11 (r X)) (old 11 (r N)) (old 11 (r Q))
    (old 11 (r Local)) (slot 11)
  change Derives Δ (existsMany 11 B)
  apply HornBinderRules.intro_many 11 B values
  exact of_eq (by simp only [B, normalizedImplicationOpeningData_rename, assign_old, assign_slot,
    Function.comp_def]) result


/-- Use the common weak-image base and the actual update for p. The
counterexample prefix is retained on that very bound column, while only
the free column changes to the normalized parent condition. -/
theorem normalized_implication_opening_from_update {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f j b c d t R Base p Pn Old New X Y N Q Parent G Weak Witness Local Prefix : Fin m)
    (images : Fin 10 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hc : Derives Γ (successor c z)) (hd : Derives Γ (successor d b))
    (hVar : Derives Γ (SyntaxVariableSyntax.code false w z t))
    (ht : Derives Γ (SyntaxTermSyntax.term w z d t))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y N))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j X Y Q))
    (hParent : Derives Γ (substituted w R Old a f z b Q Parent))
    (hFrame : Derives Γ (ForcingWeakenedOverwrite.frame w a f z b d R Base j p Pn Old New images))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t (images 8) Prefix))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G Weak))
    (hWitness : Derives Γ (formulaCode w Witness z d))
    (hLocal : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak Witness) Local z d))
    (pParent : Derives Γ (implication test w z b G Parent)) :
    Derives Γ (normalizedImplicationOpening Reln w z a A f j d t Prefix New X N Q Local) := by
  have hImages := ForcingWeakenedOverwrite.produce hZ w a f z b d R Base j p Pn Old New images hFrame
  refine eliminate_objects hZ 2 (fun r x => ForcingWeakenedImages.data (r w) (r a) (r f) (r z) (r b) (r d)
    (r R) (r Old) (ForcingRawGuardOpening.overwriteImages (r ∘ images) (x 0) (x 1) (r New)))
    hImages (normalizedImplicationOpening Reln w z a A f j d t Prefix New X N Q Local) ?_
  intro l Δ r x hZ1 lift hx
  have hLocal1 : Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r w)
      (SyntaxAtomSyntax.two (r Weak) (r Witness)) (r Local) (r z) (r d)) :=
    of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]) (lift hLocal)
  refine of_eq (normalizedImplicationOpening_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).symm ?_
  exact normalized_implication_opening_at_witness hZ1 Reln (r w) (r z) (r a) (r A) (r f) (r j)
    (r b) (r c) (r d) (r t) (r R) (r Old) (r X) (r Y) (r N) (r Q) (r Parent) (r G) (r Weak)
    (r Witness) (r Local) (r Prefix) (ForcingRawGuardOpening.overwriteImages (r ∘ images) (x 0) (x 1) (r New))
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (of_eq (successor_rename _ _ r) (lift hA)) (of_eq (successor_rename _ _ r) (lift hc))
    (of_eq (successor_rename _ _ r) (lift hd)) (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ r) (lift hVar))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ r) (lift hNeg))
    (of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ r) (lift hImp))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hParent)) hx
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hPrefix))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak))
    (of_eq (formulaCode_rename _ _ _ _ r) (lift hWitness)) hLocal1
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pParent))

private def normalizedImplicationUpdateInput {k m}
    (Reln : Formula (k+2))
    (w z a A f j b c d t R Base p Pn Old New X Y N Q Parent G Weak Witness Local Prefix : Fin m)
    (images : Fin 10 → Fin m) : Formula m :=
    (omega w).conj
    ((empty z).conj
    ((successor A a).conj
    ((successor c z).conj
    ((successor d b).conj
    ((SyntaxVariableSyntax.code false w z t).conj
    ((SyntaxTermSyntax.term w z d t).conj
    ((ForcingNegCode.compiled Reln w a A f j Y N).conj
    ((ForcingLogicalCode.binary 2 Reln w a A f j X Y Q).conj
    ((substituted w R Old a f z b Q Parent).conj
    ((ForcingWeakenedOverwrite.frame w a f z b d R Base j p Pn Old New images).conj
    ((StructuralListSyntax.consCode w t (images 8) Prefix).conj
    ((SyntaxWeakenFreeSyntax.weakened w z b d G Weak).conj
    ((formulaCode w Witness z d).conj
    ((FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two Weak Witness) Local z d).conj
    (implication test w z b G Parent)))))))))))))))

/-- The original normalized implication opening and Root on the common updated table. -/
theorem normalized_implication_update_kernel_certificate {k m}
    (Reln : Formula (k+2))
    (w z a A f j b c d t R Base p Pn Old New X Y N Q Parent G Weak Witness Local Prefix : Fin m)
    (images : Fin 10 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((normalizedImplicationUpdateInput Reln w z a A f j b c d t R Base p Pn Old New X Y N Q Parent G Weak Witness Local Prefix images).imp
        (normalizedImplicationOpening Reln w z a A f j d t Prefix New X N Q Local)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := normalizedImplicationUpdateInput Reln w z a A f j b c d t R Base p Pn Old New X Y N Q Parent G Weak Witness Local Prefix images
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  have h15 := Derives.conjR h14
  exact normalized_implication_opening_from_update (ZFContext.add (ZFContext.source_ZF m) Input) Reln w z a A f j b c d t R Base p Pn Old New X Y N Q Parent G Weak Witness Local Prefix images
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) (.conjL h14) h15


-- Execute the original guard compiler directly on the actual singleton
-- condition and inherited free table, as in ForcingGuardOpening.direct.
private theorem with_direct_witness_guard {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (order : Bool) (Reln : Formula (k+2)) (w z A f b head condition S : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hHead : Derives Γ (SyntaxTermSyntax.term w A f head))
    (hCondition : Derives Γ (SyntaxTermSyntax.term w z b condition))
    (hS : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b S))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (code value : Fin l), ZFContext.Evidence Δ →
      (∀ {H : Formula m}, Derives Γ H → Derives Δ (H.rename r)) →
      Derives Δ (ForcingGuardOpening.result order Reln (r w) (r z) (r f) (r b) (r condition)
        (r S) (r A) (r head) code value) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r x =>
    ForcingGuardCode.compiled order Reln (r w) (r A) (r f) (r head) (x 0))
    (ForcingGuardCode.total hZ order Reln w A f head hw hf hHead) out ?_
  intro l Δ r x hZ1 lift hCode
  refine eliminate_objects hZ1 4 (fun s v =>
    ForcingGuardCode.matrix order Reln (s (r w)) (s (r A)) (s (r f)) (s (r head)) (s (x 0)) v)
    hCode (out.rename r) ?_
  intro l1 Δ1 s v hZ2 move hMatrix
  let e := s ∘ r
  have carry {H : Formula m} (ha : Derives Γ H) : Derives Δ1 (H.rename e) :=
    of_eq (SourceAlgebra.rename_comp H r s) (move (lift ha))
  have hw1 := of_eq (omega_rename _ e) (carry hw)
  have hCondition1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hCondition)
  have hNat := SyntaxTerms.range hZ2 (e w) (e z) (e b) (e condition) hw1 hCondition1
  have hForest := SyntaxForests.exists_forest hZ2 1 (e w) (fun _ => e condition) hw1 (.conjI hNat (.eqRefl (e w)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t F =>
    (Formula.mem (F 0) (t (e w))).conj (SyntaxForestSyntax.forest 1 (t (e w)) (fun _ => t (e condition)) (F 0)))
    hForest (out.rename e) ?_
  intro l2 Δ2 t F hZ3 move2 hF
  let a := t ∘ e
  have carry2 {H : Formula m} (ha : Derives Γ H) : Derives Δ2 (H.rename a) :=
    of_eq (SourceAlgebra.rename_comp H e t) (move2 (carry ha))
  have hw2 := of_eq (omega_rename _ a) (carry2 hw)
  have hCondition2 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ a) (carry2 hCondition)
  have hS2 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ a) (carry2 hS)
  have hMatrix2 := of_eq (ForcingGuardCode.matrix_rename order Reln _ _ _ _ _ v t) (move2 hMatrix)
  have hBound := ForcingAtomicCode.bound_forest_typed hZ3 (a w) (t (v 0)) (a z) (a b) (F 0)
    (fun _ => a condition) hw2 (.conjL hMatrix2) (.conjL (.conjR hS2)) (fun _ => hCondition2) (.conjR hF)
  have hex := SyntaxMixedFormulaOutputInduction.actual_exists hZ3 (a w) (F 0) (a S)
    (t (v 0)) (a f) (a z) (a b) (t (v 1)) hw2 (.conjI (.conjR (.conjL (.conjR hMatrix2))) (.conjI hBound hS2))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine eliminate_objects hZ3 1 (fun u V =>
    substituted (u (a w)) (u (F 0)) (u (a S)) (u (t (v 0))) (u (a f)) (u (a z)) (u (a b))
      (u (t (v 1))) (V 0)) hex (out.rename a) ?_
  intro l3 Δ3 u V hZ4 move3 hValue
  let ρ := u ∘ a
  have direct : Derives Δ3 (ForcingGuardOpening.direct (ρ w) (ρ z) (ρ f) (ρ b) (ρ condition)
      (ρ S) (u (t (v 0))) (u (t (v 1))) (V 0)) := by
    apply Derives.exI (u (F 0))
    refine of_eq ?_ (.conjI (of_eq (SyntaxForestSyntax.forest_rename 1 _ _ _ u) (move3 (.conjR hF))) hValue)
    simp only [Formula.instantiate, Formula.rename, SyntaxForestSyntax.forest_rename, substituted_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    rfl
  have guard : Derives Δ3 (ForcingGuardOpening.result order Reln (ρ w) (ρ z) (ρ f) (ρ b) (ρ condition)
      (ρ S) (ρ A) (ρ head) (u (t (s (x 0)))) (V 0)) := by
    apply HornBinderRules.intro_many 4 _ (u ∘ t ∘ v)
    refine of_eq ?_ (.conjI (of_eq (ForcingGuardCode.matrix_rename order Reln _ _ _ _ _ (t ∘ v) u)
      (move3 hMatrix2)) direct)
    simp only [ForcingGuardOpening.body, ForcingGuardOpening.data_rename, assign_old, assign_slot]
    rfl
  exact of_eq (SourceAlgebra.rename_comp out a u).symm
    (use ρ (u (t (s (x 0)))) (V 0) hZ4
      (fun ha => of_eq (SourceAlgebra.rename_comp _ a u) (move3 (carry2 ha))) guard)


-- Feed the existing witness monotonicity replay from the inherited row.
-- The q member and reverse-order queries are evaluated on the exact
-- tables required by that replay and identified with this row's leaves.
private theorem with_monotonicity_from_implication_row {k m} {Γ : Context m}
    {Reln : Formula (k+2)} (hZ : ZFContext.Evidence Γ) (Dom : Formula (k+1)) (p : DensityFrame m)
    (Head Bound AtQ AtR n X QTable RTable GuardTable RawMember Member Weak Local : Fin m)
    (row : Fin 24 → Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hOne : Derives Γ (SyntaxNumeralSyntax.numeral 1 p.A1))
    (hTwo : Derives Γ (SyntaxNumeralSyntax.numeral 2 p.A2))
    (hThree : Derives Γ (SyntaxNumeralSyntax.numeral 3 p.A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) p.f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k p.K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) p.j))
    (hc : Derives Γ (successor (p.Cr 1) p.z))
    (hHead : Derives Γ (SyntaxTermSyntax.term p.w p.A p.f Head))
    (hRow : Derives Γ (ForcingMemberRows.rowData test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.Big
      (p.Cr 1) (p.images 8) (p.images 9) (p.Refl 1) (p.Pre 1) (p.U0 1) p.raw (p.P 1) row))
    (hPre : Derives Γ (substituted p.w (p.images 8) (p.images 9) p.z p.f p.z p.Big (p.raw 0) (p.Pre 1)))
    (hQTable : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.Big (p.images 9) p.j (p.P 1 1) QTable))
    (hRTable : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.Big (p.images 9) p.j (p.P 1 0) RTable))
    (hGuardTable : Derives Γ (ForcingReflexiveImages.replacement p.w p.f p.z p.Big
      (p.images 9) p.j (p.P 1 2) GuardTable))
    (hMember : Derives Γ (ForcingGuardOpening.result false Reln p.w p.z p.f p.Big (p.P 1 0)
      GuardTable p.A Head RawMember Member))
    (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom n X))
    (hAtQ : Derives Γ (substituted p.w Bound QTable p.a p.f p.z p.Big X AtQ))
    (hAtR : Derives Γ (substituted p.w Bound RTable p.a p.f p.z p.Big X AtR))
    (hWeak : Derives Γ (formulaCode p.w Weak p.z p.Big))
    (hLocal : Derives Γ (formulaCode p.w Local p.z p.Big))
    (pAtQ : Derives Γ (implication test p.w p.z p.Big Weak AtQ))
    (pWeak : Derives Γ (implication test p.w p.z p.Big Local Weak))
    (pPre : Derives Γ (implication test p.w p.z p.Big Local (p.Pre 1)))
    (pQ : Derives Γ (implication test p.w p.z p.Big Local (ForcingMemberRows.leafFields row 1)))
    (pR : Derives Γ (implication test p.w p.z p.Big Local Member))
    (pOrder : Derives Γ (implication test p.w p.z p.Big Local (ForcingMemberRows.leafFields row 3))) :
    Derives Γ (implication test p.w p.z p.Big Local AtR) := by
  let out := implication test p.w p.z p.Big Local AtR
  have terms (i : Fin 3) := ForcingRelationWeakening.row_term test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.Big
    (p.Cr 1) (p.images 8) (p.images 9) (p.Refl 1) (p.Pre 1) (p.U0 1) p.raw (p.P 1) row hRow i
  have hGuardType := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hGuardTable
  refine with_direct_witness_guard hZ false Reln p.w p.z p.A p.f p.Big Head (p.P 1 1) GuardTable
    hw hf hHead (terms 1) hGuardType out ?_
  intro l Δ r QM VQ hZ1 lift hMemberQ
  let pr := p.map r
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hRTableType := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hRTable
  let rev := ForcingExistGuardsCode.reverseOrder Reln
  refine with_direct_witness_guard hZ1 true rev pr.w pr.z pr.A pr.f pr.Big (r Head) (pr.P 1 1) (r RTable)
    hw1 (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hHead))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift (terms 1)))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hRTableType)) (out.rename r) ?_
  intro l1 Δ1 s OM VO hZ2 move hOrder
  let e := s ∘ r
  let pe := p.map e
  let rr := e ∘ row
  let G := ForcingMemberRows.backgroundFields rr
  let H := ForcingMemberRows.leafFields rr
  let U := ForcingMemberRows.nativeFields (pe.U0 1) rr
  let I := ForcingMemberRows.proofFields rr
  let N := ForcingMemberRows.tailFields rr
  let V := ForcingMemberRows.prefixFields rr
  have carry {A : Formula m} (ha : Derives Γ A) : Derives Δ1 (A.rename e) :=
    of_eq (SourceAlgebra.rename_comp A r s) (move (lift ha))
  have hRow2 := of_eq (ForcingMemberRows.rowData_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e) (carry hRow)
  have hLeaves : Derives Δ1 (ForcingPreorderLeaves.data test Reln pe.w pe.z pe.A1 pe.A2 pe.A3 pe.f pe.Big
      (pe.Cr 1) (pe.images 8) (pe.images 9) (pe.Refl 1) (pe.Pre 1) pe.raw G H U I (pe.P 1) N V) := hRow2
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have one := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hOne)
  have two := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hTwo)
  have three := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hThree)
  have free := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hf)
  have carrier := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK)
  have condition := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hj)
  have hPre2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hPre)
  have hTables := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ2 pe.w
    (pe.images 8) (pe.images 9) pe.z pe.f pe.z pe.Big (pe.raw 0) (pe.Pre 1) hw2 hPre2)
  have hAtQ2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hAtQ)
  have hBound := Derives.conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ2 pe.w
    (e Bound) (e QTable) pe.a pe.f pe.z pe.Big (e X) (e AtQ) hw2 hAtQ2))
  have qUpdate := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hQTable)
  have rUpdate := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hRTable)
  have guardUpdate := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hGuardTable)
  have hMemQ := of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ s) (move hMemberQ)
  have term (i : Fin 3) := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry (terms i))
  have eMem := ForcingDensityGuards.witness_member_from_updated_row hZ2 Reln 1 pe.w pe.z
    pe.A1 pe.A2 pe.A3 pe.f pe.Big (pe.Cr 1) (pe.images 8) (pe.images 9) (e GuardTable) (pe.Refl 1) (pe.Pre 1)
    pe.A (e Head) (s QM) (s VQ) pe.K pe.j (pe.P 1 2) pe.raw G H U I (pe.P 1) N V
    hw2 hz2 one two free carrier (.conjR hTables) hLeaves condition guardUpdate hMemQ
  have eOrder := ForcingDensityGuards.order_from_row hZ2 Reln 0 pe.w pe.z pe.A1 pe.A2 pe.A3 pe.f pe.Big
    (pe.Cr 1) (pe.images 8) (pe.images 9) (pe.Refl 1) (pe.Pre 1) (e RTable) pe.A (e Head) OM VO pe.j
    pe.raw G H U I (pe.P 1) N V hw2 hz2 one two three free condition term
    (.conjL hTables) (.conjR hTables) hLeaves rUpdate hOrder
  have pMemQ := witness_proof_output pe.w pe.z pe.Big (e Local) (H 1) (s VQ) eMem
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pQ))
  have pRev := witness_proof_output pe.w pe.z pe.Big (e Local) (H 3) VO eOrder
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pOrder))
  have hLocal2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hLocal)
  have hNat := Derives.conjR (.conjR (FormulaCodeProperties.guards pe.w (e Local) pe.z pe.Big hLocal2))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine InternalProofTemplates.eliminate_successor hZ2 pe.w pe.Big hw2 hNat (out.rename e) ?_
  intro l2 Δ2 t B hZ3 move2 hB
  let a := t ∘ e
  let pa := p.map a
  let memberQ : Fin 4 → Fin l2 := Fin.cases pa.A (Fin.cases (a Head) (SyntaxAtomSyntax.two (t (s QM)) (t (s VQ))))
  let memberR : Fin 4 → Fin l2 := Fin.cases pa.A (Fin.cases (a Head) (SyntaxAtomSyntax.two (a RawMember) (a Member)))
  have carry2 {A : Formula m} (ha : Derives Γ A) : Derives Δ2 (A.rename a) :=
    of_eq (SourceAlgebra.rename_comp A e t) (move2 (carry ha))
  have hw3 := of_eq (omega_rename _ t) (move2 hw2)
  have hz3 := of_eq (empty_rename _ t) (move2 hz2)
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ a).symm ?_
  refine with_witness_monotonicity hZ3 Reln Dom pa.w pa.z pa.a pa.f pa.j pa.Big B
    (pa.images 8) (pa.images 9) (a Bound) (a QTable) (a RTable) pa.A1 pa.A2 pa.A3 pa.K (pa.Cr 1)
    (a Weak) (pa.P 1 1) (pa.P 1 0) (a n) (a X) (a AtQ) (a AtR) pa.A (a Head) (t OM) (t VO)
    (a GuardTable) (pa.P 1 2) pa.raw (a Local) (pa.Pre 1) memberQ memberR
    hw3 hz3
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (move2 one))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (move2 two))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (move2 three))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (move2 free))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (move2 carrier))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (move2 condition))
    (of_eq (successor_rename _ _ a) (carry2 hc)) hB
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (move2 (.conjL hTables)))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (move2 (.conjR hTables)))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ t) (move2 hBound))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (move2 qUpdate))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (move2 rUpdate))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ t) (move2 guardUpdate))
    (of_eq (formulaCode_rename _ _ _ _ a) (carry2 hWeak))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (move2 (term 1)))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (move2 (term 0)))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ t) (move2 (.conjL hLeaves)))
    (of_eq (formulaCode_rename _ _ _ _ a) (carry2 hn))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ a) (carry2 hX))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ a) (carry2 hAtQ))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ a) (carry2 hAtR))
    (of_eq (implication_rename test _ _ _ _ _ a) (carry2 pAtQ))
    (of_eq (ForcingGuardOpening.result_rename true rev _ _ _ _ _ _ _ _ _ _ t) (move2 hOrder))
    (of_eq (formulaCode_rename _ _ _ _ a) (carry2 hLocal))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ a) (carry2 hPre))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ t) (move2 hMemQ))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ a) (carry2 hMember))
    (of_eq (implication_rename test _ _ _ _ _ a) (carry2 pWeak))
    (of_eq (implication_rename test _ _ _ _ _ a) (carry2 pPre))
    (of_eq (implication_rename test _ _ _ _ _ t) (move2 pMemQ))
    (of_eq (implication_rename test _ _ _ _ _ a) (carry2 pR))
    (of_eq (implication_rename test _ _ _ _ _ t) (move2 pRev))
    (implication test pa.w pa.z pa.Big (a Local) (a AtR)) ?_
  intro l3 Δ3 u Refl Pre U0 P images rows layout hZ4 lift eR eQ hRuntime hPre3
    hProofR hOrderEq hLocalGlobal hLocalAtR
  exact of_eq (implication_rename test _ _ _ _ _ u).symm hLocalAtR


/-- Retain the actual counterexample and normalized implication openings in
one runtime. Both inherited updates use the same bound column, and the
implication is instantiated at the counterexample's very same fresh term.
The local Root proofs of membership and transitivity are transported to
the two actual guard outputs of the normalized parent. -/
theorem with_implication_witness_from_runtime {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1)) (n X Y N Q Parent F Bot D E : Fin m)
    (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hY : Derives Γ (p.compiled Reln Dom n Y))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j Y N))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln p.w p.a p.A p.f p.j X Y Q))
    (hParent : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent))
    (pParent : Derives Γ (implication test p.w p.z p.b (p.layout 3) Parent))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b Y F))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar p.w Bot))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln p.w p.a p.A p.B p.f p.j Y D))
    (hE : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b D E))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (base images : Fin 10 → Fin l)
      (y : Fin 7 → Fin l) (v : Fin 5 → Fin l) (u : Fin 9 → Fin l) (x : Fin 4 → Fin l)
      (nv : Fin 11 → Fin l) (gv : Fin 4 → Fin l)
      (Old Selected M O Local : Fin l), ZFContext.Evidence Δ →
      (∀ {H : Formula m}, Derives Γ H → Derives Δ (H.rename r)) →
      base 9 = r (p.images 9) →
      Derives Δ (ForcingGlobalWeakening.data test Reln (r p.w) (r p.z) (r p.A1) (r p.A2) (r p.A3) (r p.f)
        (r p.b) (r p.Big) (r p.R) (r p.S) (r p.K) (r p.Extra) (r ∘ p.raw) (r ∘ p.images)
        (r ∘ p.Cr) (r ∘ p.Refl) (r ∘ p.Pre) (r ∘ p.U0) (fun i => r ∘ p.P i) (r ∘ p.rows) (r ∘ p.layout) y) →
      Derives Δ (ForcingWeakenedOverwrite.frame (r p.w) (r p.a) (r p.f) (r p.z) (r p.b) (r p.Big) (r p.T)
        (r p.S) (r p.j) (r (p.P 0 2)) (r (p.P 1 2)) (r p.SOld) Old base) →
      Derives Δ (ForcingWeakenedOverwrite.frame (r p.w) (r p.a) (r p.f) (r p.z) (r p.b) (r p.Big) (r p.T)
        (r p.S) (r p.j) (r (p.P 0 1)) (r (p.P 1 1)) (r p.SNew) (images 9) base) →
      Derives Δ (existsForceNegAt (r p.w) (r p.z) (r p.a) (r p.A) (r p.f) (r p.j) (r N) (r p.b)
        (r p.T) (r p.SNew) M O (r (p.layout 3)) (r F) (r Bot) v) →
      Derives Δ (ForcingFreshParentOpening.quantifiedData false (r p.w) (r p.z) (r p.a) (r p.f)
        (r p.A) (r p.b) (r (p.Cr 1)) (r p.Big) (r (p.P 1 0)) (r p.T) (r p.SNew)
        (v 3) (v 2) (v 4) images u) →
      Derives Δ (ForcingRawModalBody.nestedData 0 (r p.w) (u 7) (images 9) (r p.A) (r p.f) (r p.z)
        (r p.Big) M O (v 0) (v 1) (u 8) x) →
      Derives Δ (ForcingReflexiveImages.replacement (r p.w) (r p.f) (r p.z) (r p.Big) (base 9)
        (r p.j) (r (p.P 1 0)) Selected) →
      Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 (r p.w) (SyntaxAtomSyntax.two (y 4) (u 8))
        Local (r p.z) (r p.Big)) →
      Derives Δ (normalizedImplicationOpeningData Reln (r p.w) (r p.z) (r p.a) (r p.A) (r p.f) (r p.j)
        (r p.Big) (r (p.P 1 0)) (u 7) Old (r X) (r N) (r Q) Local nv) →
      Derives Δ (ForcingRawModalBody.guardData Reln (r p.w) (u 7) Old (r p.A) (r p.f) (r p.z) (r p.Big)
        (r (p.P 1 0)) (nv 3) (nv 5) (nv 6) (nv 8) (nv 9) (nv 1) gv) →
      Derives Δ (implication test (r p.w) (r p.z) (r p.Big) Local (gv 1)) →
      Derives Δ (implication test (r p.w) (r p.z) (r p.Big) Local (gv 2)) →
      Derives Δ (implication test (r p.w) (r p.z) (r p.Big) Local
        (ForcingMemberRows.leafFields (fun i => r (p.rows (i.addNat 24))) 0)) →
      Derives Δ (implication test (r p.w) (r p.z) (r p.Big) Local
        (ForcingMemberRows.leafFields (fun i => r (p.rows (i.addNat 24))) 3)) →
      Derives Δ (out.rename r)) :
    Derives Γ out := by
  have pDensity := dense_at_frame h Dom n Y D E F hn hY hD hE hF
  have hBasis := Derives.conjL (.conjL (.conjL (.conjL h.runtime)))
  have hK := Derives.conjL (.conjR (.conjR (.conjR hBasis)))
  refine ForcingRawModalBody.with_global_update_frames h.zf test Reln p.w p.z p.a p.f p.j p.b p.Big
    p.R p.S p.T p.SOld p.SNew p.A1 p.A2 p.A3 p.K p.Extra p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P
    p.rows p.layout h.runtime out ?_
  intro l Δ r y base Old New hZ1 lift hBaseEq hGlobal hOld hNew
  let pr := p.map r
  have qImages := ForcingWeakenedOverwrite.produce hZ1 pr.w pr.a pr.f pr.z pr.b pr.Big pr.T pr.S
    pr.j (pr.P 0 1) (pr.P 1 1) pr.SNew New base hNew
  refine eliminate_objects hZ1 2 (fun s x => ForcingWeakenedImages.data (s pr.w) (s pr.a) (s pr.f)
    (s pr.z) (s pr.b) (s pr.Big) (s pr.T) (s pr.SNew)
    (ForcingRawGuardOpening.overwriteImages (s ∘ base) (x 0) (x 1) (s New))) qImages (out.rename r) ?_
  intro l1 Δ1 s pair hZ2 move hImages
  let e := s ∘ r
  let pe := p.map e
  let qv := ForcingRawGuardOpening.overwriteImages (s ∘ base) (pair 0) (pair 1) (s New)
  have carry {H : Formula m} (ha : Derives Γ H) : Derives Δ1 (H.rename e) :=
    of_eq (SourceAlgebra.rename_comp H r s) (move (lift ha))
  have hFresh := Derives.conjL (.conjR (.conjL hGlobal))
  have hFreshIn := Derives.conjL hFresh
  have hc := Derives.conjL (.conjR hFreshIn)
  have hd := Derives.conjL (.conjR (.conjL (.conjL (.conjR (.conjR hFreshIn)))))
  have hv := Derives.conjL (.conjR hFresh)
  have ht := Derives.conjL (.conjR (.conjR hFresh))
  have hBase := Derives.conjL hNew
  have hBaseFree := Derives.conjR (SyntaxMixedImageCodePairs.term_lists pr.w (base 6) (base 7)
    pr.a pr.f pr.z pr.Big (base 8) (base 9) (.conjR (.conjR (.conjR (.conjR hBase)))))
  have hCurrent := Derives.conjL (.conjR (.conjR hNew))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine ForcingDensityInstantiation.with_fresh_density_opening hZ2 Reln pe.w pe.z pe.a pe.A pe.B pe.f pe.j
    (e Y) pe.b (pe.Cr 1) pe.Big (pe.P 1 0) pe.T pe.SNew (e D) (e E) qv
    (of_eq (omega_rename _ e) (carry h.omega)) (of_eq (empty_rename _ e) (carry h.zero))
    (of_eq (successor_rename _ _ e) (carry h.first))
    (of_eq (successor_rename _ _ s) (move hc)) (of_eq (successor_rename _ _ s) (move hd))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (move hv))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move ht)) hImages
    (of_eq (ForcingDensityCode.compiled_rename _ _ _ _ _ _ _ _ _ e) (carry hD))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hE)) (out.rename e) ?_
  intro l2 Δ2 t dens nodes opened point hZ3 move2 hData hShell hOpen hPoint
  let ρ := t ∘ e
  let pp := p.map ρ
  have carry2 {H : Formula m} (ha : Derives Γ H) : Derives Δ2 (H.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp H e t) (move2 (carry ha))
  have afterRuntime {H : Formula l} (ha : Derives Δ H) : Derives Δ2 (H.rename (t ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp H s t) (move2 (move ha))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine with_counterexample_at_density_condition hZ3 Reln pp.w pp.z pp.a pp.A pp.B pp.f pp.j pp.K
    (ρ N) (ρ Y) pp.b (pp.Cr 1) pp.Big (pp.P 1 0) pp.T pp.SNew (ρ D) (ρ E) (pp.layout 3)
    (ρ F) (ρ Bot) (t (s (base 9))) (pp.P 1 1) dens nodes (t ∘ qv) opened point
    (of_eq (successor_rename _ _ ρ) (carry2 h.second))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 h.free))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 h.selected))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 hK))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (carry2 hNeg))
    hData hShell hOpen hPoint (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (carry2 hBot))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ (t ∘ s)) (afterRuntime hBaseFree))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ (t ∘ s)) (afterRuntime hCurrent))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 h.background))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry2 hF))
    (of_eq (InternalProofCurry.result_rename test _ _ _ _ _ _ ρ) (carry2 pDensity))
    (out.rename ρ) ?_
  intro l3 Δ3 aR v u x Selected hZ4 move3 hRecord hSelect hp
  let σ := aR ∘ ρ
  let pσ := p.map σ
  let img := aR ∘ t ∘ qv
  let weak := aR (t (s (y 4)))
  have carry3 {H : Formula m} (ha : Derives Γ H) : Derives Δ3 (H.rename σ) :=
    of_eq (SourceAlgebra.rename_comp H ρ aR) (move3 (carry2 ha))
  have afterRuntime3 {H : Formula l} (ha : Derives Δ H) : Derives Δ3 (H.rename (aR ∘ t ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp H (t ∘ s) aR) (move3 (afterRuntime ha))
  have hWeak := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ (aR ∘ t ∘ s))
    (afterRuntime3 (Derives.conjR (.conjR (.conjR hGlobal))))
  have hWeakType := SyntaxWeakenFreeOutput.target_type pσ.w pσ.z pσ.b pσ.Big (pσ.layout 3) weak hWeak
  have hCOpen := Derives.conjL (.conjR hRecord)
  have hFields := Derives.conjL (.conjR (.conjR hRecord))
  have hRest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hCOpen))))))
  have hBody := SyntaxMixedFormulaJudgment.target_type pσ.w (u 7) (img 9) pσ.A pσ.f pσ.z pσ.Big
    (v 2) (u 8) (.conjL (.conjR hRest))
  have hw3 := of_eq (omega_rename _ σ) (carry3 h.omega)
  refine of_eq (SourceAlgebra.rename_comp out ρ aR).symm ?_
  refine with_coded_binary hZ4 false pσ.w pσ.z pσ.Big weak (u 8) hw3 hWeakType hBody (out.rename σ) ?_
  intro l4 Δ4 bR Local hZ5 move4 hLocal hLocalType
  let τ := bR ∘ σ
  let pt := p.map τ
  let advance := bR ∘ aR ∘ t ∘ s
  have carry4 {H : Formula m} (ha : Derives Γ H) : Derives Δ4 (H.rename τ) :=
    of_eq (SourceAlgebra.rename_comp H σ bR) (move4 (carry3 ha))
  have runtime4 {H : Formula l} (ha : Derives Δ H) : Derives Δ4 (H.rename advance) :=
    of_eq (SourceAlgebra.rename_comp H (aR ∘ t ∘ s) bR) (move4 (afterRuntime3 ha))
  have hTypedLocal : Derives Δ4 (FormulaCodeConstructSyntax.typedAt 2 5 pt.w
      (SyntaxAtomSyntax.two (bR weak) (bR (u 8))) Local pt.z pt.Big) := .conjI hLocal hLocalType
  have oldFrame := of_eq (ForcingWeakenedOverwrite.frame_rename _ _ _ _ _ _ _ _ _ _ _ _ _ base advance) (runtime4 hOld)
  have newFrame := of_eq (ForcingWeakenedOverwrite.frame_rename _ _ _ _ _ _ _ _ _ _ _ _ _ base advance) (runtime4 hNew)
  have hw4 := of_eq (omega_rename _ τ) (carry4 h.omega)
  have hz4 := of_eq (empty_rename _ τ) (carry4 h.zero)
  have ht4 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ advance) (runtime4 ht)
  have hOpening := normalized_implication_opening_from_update hZ5 Reln pt.w pt.z pt.a pt.A pt.f pt.j pt.b
    (pt.Cr 1) pt.Big (pt.P 1 0) pt.T pt.S (pt.P 0 2) (pt.P 1 2) pt.SOld (advance Old) (τ X) (τ Y)
    (τ N) (τ Q) (τ Parent) (pt.layout 3) (bR weak) (bR (u 8)) Local (bR (u 7)) (advance ∘ base)
    hw4 hz4 (of_eq (successor_rename _ _ τ) (carry4 h.first))
    (of_eq (successor_rename _ _ advance) (runtime4 hc)) (of_eq (successor_rename _ _ advance) (runtime4 hd))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ advance) (runtime4 hv)) ht4
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ τ) (carry4 hNeg))
    (of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ τ) (carry4 hImp))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ τ) (carry4 hParent)) oldFrame
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ bR) (move4 (.conjL hRest)))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ bR) (move4 hWeak))
    (of_eq (formulaCode_rename _ _ _ _ bR) (move4 hBody)) hTypedLocal
    (of_eq (implication_rename test _ _ _ _ _ τ) (carry4 pParent))
  have current := Derives.conjL (.conjR (.conjR newFrame))
  have hFromBase := ForcingReflexiveImages.replacement_after_replacement hZ5 pt.w pt.f pt.z pt.Big
    ((advance ∘ base) 9) pt.j (pt.P 1 1) (advance New) (pt.P 1 0) (bR Selected) hw4
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ advance) (runtime4 hBaseFree)) ht4 current
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ bR) (move4 hSelect))
  have hWitness := of_eq (existsForceNegAt_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v bR)
    (move4 (show Derives Δ3 (existsForceNegAt pσ.w pσ.z pσ.a pσ.A pσ.f pσ.j (σ N) pσ.b pσ.T pσ.SNew
      (aR (dens 2)) (aR (dens 3)) (pσ.layout 3) (σ F) (σ Bot) v) from .conjI (.conjL hRecord) hp))
  have hGlobal4 := of_eq (ForcingGlobalWeakening.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _
    (r ∘ p.raw) (r ∘ p.images) (r ∘ p.Cr) (r ∘ p.Refl) (r ∘ p.Pre) (r ∘ p.U0)
    (fun i => r ∘ p.P i) (r ∘ p.rows) (r ∘ p.layout) y advance) (runtime4 hGlobal)
  let row : Fin 24 → Fin l4 := fun i => pt.rows (i.addNat 24)
  let H := ForcingMemberRows.leafFields row
  let G := ForcingMemberRows.backgroundFields row
  let U := ForcingMemberRows.nativeFields (pt.U0 1) row
  let I := ForcingMemberRows.proofFields row
  let V := ForcingMemberRows.prefixFields row
  let Tails := ForcingMemberRows.tailFields row
  let ctx : Fin 6 → Fin l4 := fun i => advance (y i.succ)
  have hReln := Derives.conjL (.conjL hGlobal4)
  have hMembers := Derives.conjL hReln
  have hLeaves : Derives Δ4 (ForcingMemberRows.rowData test Reln pt.w pt.z pt.A1 pt.A2 pt.A3
      pt.f pt.Big (pt.Cr 1) (pt.images 8) (pt.images 9) (pt.Refl 1) (pt.Pre 1) (pt.U0 1) pt.raw (pt.P 1) row) :=
    .conjL (.conjR (.conjR hMembers))
  have hRow := Derives.conjL (.conjL (.conjR hLeaves))
  have hLayout := Derives.conjL (.conjR (.conjR hGlobal4))
  have hExtra := SyntaxWeakenFreeOutput.target_type pt.w pt.z pt.b pt.Big pt.Extra (advance (y 0))
    (.conjL (.conjR hGlobal4))
  have hOne := Derives.conjL (.conjR (.conjL hMembers))
  have hTwo := Derives.conjL (.conjR (.conjR (.conjL hMembers)))
  have hThree := Derives.conjR hReln
  have hf4 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry4 h.free)
  have hj4 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry4 h.selected)
  have hK4 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ τ) (carry4 hK)
  let qimg := bR ∘ img
  let qOut := bR ∘ x
  let d4 := bR ∘ aR ∘ dens
  let qOpen := bR ∘ u
  have hQFields := of_eq (ForcingRawModalBody.nestedData_rename 0 _ _ _ _ _ _ _ _ _ _ _ _ x bR) (move4 hFields)
  have hQBound := Derives.conjL (SyntaxMixedImageCodePairs.term_lists pt.w
    ((advance ∘ base) 6) ((advance ∘ base) 7) pt.a pt.f pt.z pt.Big
    ((advance ∘ base) 8) ((advance ∘ base) 9)
    (.conjR (.conjR (.conjR (.conjR (.conjL newFrame))))))
  have hZeroField := StructuralListFieldCons.zero_value hZ5 pt.w (pt.P 1 0) (qimg 8) (qOpen 7) pt.z
    hw4 (SyntaxTerms.range hZ5 pt.w pt.z pt.Big (pt.P 1 0) hw4 ht4)
    (.conjL (.conjL (.conjR (.conjR hQBound))))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ bR) (move4 (.conjL hRest))) hz4
  have hZeroA := SyntaxIndexLiftOrder.zero_member hZ5 pt.w pt.a pt.A pt.z hw4 (.conjL hQBound)
    (of_eq (successor_rename _ _ τ) (carry4 h.first)) hz4
  have hCode4 := of_eq (ForcingDensityCode.data_rename Reln _ _ _ _ _ _ _ _ dens (bR ∘ aR))
    (of_eq (SourceAlgebra.rename_comp _ aR bR) (move4 (move3 hData)))
  have hHeadData := Derives.conjL hCode4
  have hSameZero := OmegaUniversal.empty_unique (d4 0) pt.z (ZFContext.arithmetic hZ5).base.extensionality
    (.conjL hHeadData) hz4
  have hHead := SyntaxVariableImagePoint.code_subst_index true pt.w (d4 0) (d4 1) pt.z hSameZero
    (.conjL (.conjR hHeadData))
  have qMem := ForcingGuardOpening.from_lifted_at hZ5 false Reln pt.w pt.z pt.A pt.f pt.z pt.Big
    (qOpen 7) (qimg 9) (d4 1) (pt.P 1 0) (d4 2) (qOut 1) hw4 hz4 hHead hZeroA hZeroField
    (.conjL (.conjR hCode4)) (.conjL (.conjR (.conjL hQFields)))
  have qOrder := ForcingGuardOpening.from_lifted_at hZ5 true Reln pt.w pt.z pt.A pt.f pt.z pt.Big
    (qOpen 7) (qimg 9) (d4 1) (pt.P 1 0) (d4 3) (qOut 2) hw4 hz4 hHead hZeroA hZeroField
    (.conjL (.conjR (.conjR hCode4))) (.conjL (.conjR (.conjR hQFields)))
  have baseEq : (advance ∘ base) 9 = pt.images 9 := congrArg advance hBaseEq
  have baseFree : Derives Δ4 (SyntaxMixedImageCodeSyntax.termList pt.w pt.f pt.z pt.Big (pt.images 9)) := by
    rw [← baseEq]
    exact of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ advance) (runtime4 hBaseFree)
  have currentOnRow : Derives Δ4 (ForcingReflexiveImages.replacement pt.w pt.f pt.z pt.Big
      (pt.images 9) pt.j (pt.P 1 1) (qimg 9)) := by
    rw [← baseEq]
    exact current
  have eMember := ForcingDensityGuards.witness_member_from_updated_row hZ5 Reln 0 pt.w pt.z
    pt.A1 pt.A2 pt.A3 pt.f pt.Big (pt.Cr 1) (pt.images 8) (pt.images 9) (qimg 9) (pt.Refl 1) (pt.Pre 1)
    pt.A (d4 1) (d4 2) (qOut 1) pt.K pt.j (pt.P 1 1) pt.raw G H U I (pt.P 1) Tails V
    hw4 hz4 hOne hTwo hf4 hK4 baseFree hLeaves hj4 currentOnRow qMem
  have eOrder := ForcingRawModalBody.compare_order hZ5 test Reln pt.w pt.z pt.A1 pt.A2 pt.A3 pt.f pt.Big
    (pt.Cr 1) (pt.images 8) (pt.images 9) (pt.Refl 1) (pt.Pre 1) pt.j (qimg 9) pt.A (d4 1) (d4 3)
    (qOut 2) pt.raw G H U I (pt.P 1) Tails V hw4 hz4 hOne hTwo hThree hf4 hj4 hLeaves currentOnRow qOrder
  have hLocalBody := of_eq (formulaCode_rename _ _ _ _ bR) (move4 hBody)
  have hLocalWeak := of_eq (formulaCode_rename _ _ _ _ bR) (move4 hWeakType)
  have pWeak := ForcingRelationGuardProof.project hZ5 test false pt.w pt.z pt.Big
    (ctx 3) (qOpen 8) Local hw4 hz4 hLocalWeak hLocalBody hLocalType hLocal
  have pBody := ForcingRelationGuardProof.project hZ5 test true pt.w pt.z pt.Big
    (ctx 3) (qOpen 8) Local hw4 hz4 hLocalWeak hLocalBody hLocalType hLocal
  have query_type {Raw Output : Fin l4} (hq : Derives Δ4
      (substituted pt.w (qOpen 7) (qimg 9) pt.A pt.f pt.z pt.Big Raw Output)) :
      Derives Δ4 (formulaCode pt.w Output pt.z pt.Big) :=
    SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hq
  have hMemType := query_type (.conjL (.conjR (.conjL hQFields)))
  have hOrderType := query_type (.conjL (.conjR (.conjR hQFields)))
  have hInnerType := query_type (.conjR (.conjR (.conjL hQFields)))
  have hNegType := query_type (.conjR (.conjR (.conjR hQFields)))
  have pMem := ForcingRelationGuardProof.chain hZ5 test pt.w pt.z pt.Big Local (qOpen 8) (qOut 1)
    hw4 hz4 hLocalType hLocalBody hMemType pBody
    (ForcingRelationGuardProof.project hZ5 test false pt.w pt.z pt.Big (qOut 1) (qOut 0) (qOpen 8)
      hw4 hz4 hMemType hInnerType hLocalBody (.conjL (.conjL hQFields)))
  have pInner := ForcingRelationGuardProof.chain hZ5 test pt.w pt.z pt.Big Local (qOpen 8) (qOut 0)
    hw4 hz4 hLocalType hLocalBody hInnerType pBody
    (ForcingRelationGuardProof.project hZ5 test true pt.w pt.z pt.Big (qOut 1) (qOut 0) (qOpen 8)
      hw4 hz4 hMemType hInnerType hLocalBody (.conjL (.conjL hQFields)))
  have pOrd := ForcingRelationGuardProof.chain hZ5 test pt.w pt.z pt.Big Local (qOut 0) (qOut 2)
    hw4 hz4 hLocalType hInnerType hOrderType pInner
    (ForcingRelationGuardProof.project hZ5 test false pt.w pt.z pt.Big (qOut 2) (qOut 3) (qOut 0)
      hw4 hz4 hOrderType hNegType hInnerType (.conjL (.conjR hQFields)))
  have pMember := witness_proof_output pt.w pt.z pt.Big Local (qOut 1) (H 0) (eq_symm eMember) pMem
  have pOrder := witness_proof_output pt.w pt.z pt.Big Local (qOut 2) (H 3) eOrder pOrd
  have leafType (i : Fin 6) := SyntaxMixedFormulaJudgment.target_type pt.w (V 2) (pt.images 9)
    pt.A3 pt.f pt.z pt.Big _ _
    (ForcingPreorderLeaves.leaf_at pt.w (V 2) (pt.images 9) pt.A3 pt.f pt.z pt.Big pt.raw H Tails i
      (.conjR (.conjR (.conjR (.conjR hLeaves)))))
  have hLast := Derives.conjR (.conjR (.conjR (.conjR hLayout)))
  have hPair := Derives.conjL hLast
  have hWide := Derives.conjR hLast
  have pPair := ForcingProofContext.join hZ5 test pt.w pt.z pt.Big Local (H 0) (H 3) (ctx 4)
    hw4 hz4 hLocalType (leafType 0) (leafType 3) (.conjL hPair) pMember pOrder
  have pCtx := ForcingProofContext.join hZ5 test pt.w pt.z pt.Big Local (ctx 3) (ctx 4) (ctx 5)
    hw4 hz4 hLocalType hLocalWeak (.conjR hPair) (.conjL hWide) pWeak pPair
  have pBg := Derives.conjR (ForcingProofContext.canonical_projections hZ5 test pt.w pt.z pt.Big
    (pt.Cr 1) (pt.Refl 1) (pt.Pre 1) (advance (y 0)) G H U I (pt.P 1) Tails ctx hw4 hz4 hExtra hRow hLayout)
  have pLocalBg := ForcingRelationGuardProof.chain hZ5 test pt.w pt.z pt.Big Local (ctx 5) (G 0)
    hw4 hz4 hLocalType (.conjR hWide) (.conjL hRow) pCtx pBg
  have pFromRow := Derives.conjR (ForcingTransitiveGuardProof.at_background hZ5 test pt.w pt.z pt.Big
    (pt.Cr 1) (pt.Refl 1) (pt.Pre 1) G H U I (pt.P 1) Tails hw4 hz4 hRow)
  have pTransitive := ForcingRelationGuardProof.chain hZ5 test pt.w pt.z pt.Big Local (G 0) (H 5)
    hw4 hz4 hLocalType (.conjL hRow) (leafType 5) pLocalBg pFromRow
  let oldTable := advance Old
  have oldOnRow : Derives Δ4 (ForcingReflexiveImages.replacement pt.w pt.f pt.z pt.Big
      (pt.images 9) pt.j (pt.P 1 2) oldTable) := by
    rw [← baseEq]
    exact .conjL (.conjR (.conjR oldFrame))
  refine of_eq (SourceAlgebra.rename_comp out σ bR).symm ?_
  refine eliminate_objects hZ5 11 (fun r nv =>
    normalizedImplicationOpeningData Reln (r pt.w) (r pt.z) (r pt.a) (r pt.A) (r pt.f) (r pt.j)
      (r pt.Big) (r (pt.P 1 0)) (r (qOpen 7)) (r oldTable) (r (τ X)) (r (τ N)) (r (τ Q))
      (r Local) nv) hOpening (out.rename τ) ?_
  intro l5 Δ5 r1 nv hZ6 lift1 hData
  have guarded := Derives.conjL (.conjR (.conjR (.conjR (.conjR hData))))
  refine eliminate_objects hZ6 4 (fun r gv =>
    ForcingRawModalBody.guardData Reln (r (r1 pt.w)) (r (r1 (qOpen 7))) (r (r1 oldTable))
      (r (r1 pt.A)) (r (r1 pt.f)) (r (r1 pt.z)) (r (r1 pt.Big)) (r (r1 (pt.P 1 0)))
      (r (nv 3)) (r (nv 5)) (r (nv 6)) (r (nv 8)) (r (nv 9)) (r (nv 1)) gv)
    guarded ((out.rename τ).rename r1) ?_
  intro l6 Δ6 r2 gv hZ7 lift2 hGuards
  let ρ := r2 ∘ r1
  let final := ρ ∘ τ
  let pf := p.map final
  have forward {A : Formula l4} (ha : Derives Δ4 A) : Derives Δ6 (A.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp A r1 r2) (lift2 (lift1 ha))
  have carryFinal {A : Formula m} (ha : Derives Γ A) : Derives Δ6 (A.rename final) :=
    of_eq (SourceAlgebra.rename_comp A τ ρ) (forward (carry4 ha))
  have hw := of_eq (omega_rename _ ρ) (forward hw4)
  have hz := of_eq (empty_rename _ ρ) (forward hz4)
  have one := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (forward hOne)
  have two := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (forward hTwo)
  have three := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (forward hThree)
  have free := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (forward hf4)
  have selected := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (forward hj4)
  have carrier := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (forward hK4)
  have baseTyped := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (forward baseFree)
  have oldUpdate := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (forward oldOnRow)
  have leaves : Derives Δ6 (ForcingPreorderLeaves.data test Reln pf.w pf.z pf.A1 pf.A2 pf.A3 pf.f pf.Big
      (pf.Cr 1) (pf.images 8) (pf.images 9) (pf.Refl 1) (pf.Pre 1) pf.raw (ρ ∘ G) (ρ ∘ H)
      (ρ ∘ U) (ρ ∘ I) (pf.P 1) (ρ ∘ Tails) (ρ ∘ V)) :=
    of_eq (ForcingPreorderLeaves.data_rename test Reln pt.w pt.z pt.A1 pt.A2 pt.A3 pt.f pt.Big
      (pt.Cr 1) (pt.images 8) (pt.images 9) (pt.Refl 1) (pt.Pre 1) pt.raw G H U I (pt.P 1) Tails V ρ)
      (forward hLeaves)
  have memEq := ForcingDensityGuards.witness_member_from_updated_row hZ7 Reln 0 pf.w pf.z
    pf.A1 pf.A2 pf.A3 pf.f pf.Big (pf.Cr 1) (pf.images 8) (pf.images 9) (ρ oldTable)
    (pf.Refl 1) (pf.Pre 1) pf.A (r2 (nv 3)) (r2 (nv 5)) (gv 1) pf.K pf.j (pf.P 1 2)
    pf.raw (ρ ∘ G) (ρ ∘ H) (ρ ∘ U) (ρ ∘ I) (pf.P 1) (ρ ∘ Tails) (ρ ∘ V)
    hw hz one two free carrier baseTyped leaves selected oldUpdate (.conjL (.conjR hGuards))
  have ordEq := ForcingRawModalBody.compare_order_on hZ7 test Reln true pf.w pf.z
    pf.A1 pf.A2 pf.A3 pf.f pf.Big (pf.Cr 1) (pf.images 8) (pf.images 9) (pf.Refl 1) (pf.Pre 1)
    pf.j (ρ oldTable) pf.A (r2 (nv 3)) (r2 (nv 6)) (gv 2)
    pf.raw (ρ ∘ G) (ρ ∘ H) (ρ ∘ U) (ρ ∘ I) (pf.P 1) (ρ ∘ Tails) (ρ ∘ V)
    hw hz one two three free selected leaves oldUpdate (.conjR (.conjR hGuards))
  have pMemRow := of_eq (implication_rename test _ _ _ _ _ ρ) (forward pMember)
  have pOrdRow := of_eq (implication_rename test _ _ _ _ _ ρ) (forward pOrder)
  have pTransRow := of_eq (implication_rename test _ _ _ _ _ ρ) (forward pTransitive)
  have pParentMem := witness_proof_output pf.w pf.z pf.Big (ρ Local) (ρ (H 0)) (gv 1) memEq pMemRow
  have pParentOrder := witness_proof_output pf.w pf.z pf.Big (ρ Local) (ρ (H 5)) (gv 2)
    (eq_symm ordEq) pTransRow
  have result := use final (ρ ∘ advance ∘ base) (ρ ∘ qimg) (ρ ∘ advance ∘ y)
    (ρ ∘ bR ∘ v) (ρ ∘ qOpen) (ρ ∘ qOut) (r2 ∘ nv) gv
    (ρ oldTable) (ρ (bR Selected)) (ρ (d4 2)) (ρ (d4 3)) (ρ Local) hZ7 carryFinal (congrArg ρ baseEq)
    (of_eq (ForcingGlobalWeakening.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ ρ) (forward hGlobal4))
    (of_eq (ForcingWeakenedOverwrite.frame_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ) (forward oldFrame))
    (of_eq (ForcingWeakenedOverwrite.frame_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ) (forward newFrame))
    (of_eq (existsForceNegAt_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ) (forward hWitness))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ρ)
      (forward (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ img u bR)
        (move4 hCOpen))))
    (of_eq (ForcingRawModalBody.nestedData_rename 0 _ _ _ _ _ _ _ _ _ _ _ _ _ ρ) (forward hQFields))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (forward hFromBase))
    (of_eq (by
      simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]
      rfl) (forward hTypedLocal))
    (of_eq (normalizedImplicationOpeningData_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ nv r2) (lift2 hData))
    hGuards pParentMem pParentOrder pMemRow pOrdRow
  exact of_eq (SourceAlgebra.rename_comp (out.rename τ) r1 r2).symm
    (of_eq (SourceAlgebra.rename_comp out τ ρ).symm result)

-- Replay the forward direction of the original forceFormula_imp at the
-- actual q-query of the common runtime. The antecedent is proved at the
-- very same counterexample r before invoking the original refutation.
private theorem force_implication_forward_at_frame {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1))
    (nX nY X Y N Q Parent Xq F Bot D E : Fin m)
    (hNX : Derives Γ (formulaCode p.w nX p.a p.z))
    (hNY : Derives Γ (formulaCode p.w nY p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom nX X))
    (hY : Derives Γ (p.compiled Reln Dom nY Y))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j Y N))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln p.w p.a p.A p.f p.j X Y Q))
    (hParent : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent))
    (hXq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X Xq))
    (pParent : Derives Γ (implication test p.w p.z p.b (p.layout 3) Parent))
    (pXq : Derives Γ (implication test p.w p.z p.b (p.layout 3) Xq))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b Y F))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar p.w Bot))
    (hD : Derives Γ (ForcingDensityCode.compiled Reln p.w p.a p.A p.B p.f p.j Y D))
    (hE : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b D E)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) F) := by
  let out := implication test p.w p.z p.b (p.layout 3) F
  refine with_implication_witness_from_runtime h Dom nY X Y N Q Parent F Bot D E hNY hY hNeg hImp
    hParent pParent hF hBot hD hE out ?_
  intro l Δ r base images y v u x nv gv Old Selected M O Local hZ lift eBase
    hGlobal hOld hNew hWitness hOpen hFields hSelected hLocal hData hGuards pMember pOrder _ pRowOrder
  let pr := p.map r
  let row : Fin 24 → Fin l := fun i => pr.rows (i.addNat 24)
  let H := ForcingMemberRows.leafFields row
  let Tails := ForcingMemberRows.tailFields row
  let Prefixes := ForcingMemberRows.prefixFields row
  let ctx : Fin 6 → Fin l := fun i => y i.succ
  let Weak := y 4
  have hFrame := Derives.conjL hGlobal
  have hReln := Derives.conjL hFrame
  have hMembers := Derives.conjL hReln
  have hMemberIn := Derives.conjL hMembers
  have hOne := Derives.conjL (.conjR hMemberIn)
  have hTwo := Derives.conjL (.conjR (.conjR hMemberIn))
  have hThree := Derives.conjR hReln
  have hK := Derives.conjL (.conjR (.conjR (.conjR hMemberIn)))
  have hLeaves : Derives Δ (ForcingMemberRows.rowData test Reln pr.w pr.z pr.A1 pr.A2 pr.A3 pr.f pr.Big
      (pr.Cr 1) (pr.images 8) (pr.images 9) (pr.Refl 1) (pr.Pre 1) (pr.U0 1) pr.raw (pr.P 1) row) :=
    .conjL (.conjR (.conjR hMembers))
  have hFresh := Derives.conjL (.conjR hFrame)
  have hFreshTail := Derives.conjR (.conjR (.conjR hFresh))
  have hTarget := Derives.conjL (.conjR (.conjR hFreshTail))
  have hPre := Derives.conjL (.conjR hTarget)
  have hPreType := Derives.conjL hTarget
  have hLayout := Derives.conjL (.conjR (.conjR hGlobal))
  have hWeak := Derives.conjR (.conjR (.conjR hGlobal))
  have hExtra := SyntaxWeakenFreeOutput.target_type pr.w pr.z pr.b pr.Big pr.Extra (y 0)
    (.conjL (.conjR hGlobal))
  have hw := of_eq (omega_rename _ r) (lift h.omega)
  have hz := of_eq (empty_rename _ r) (lift h.zero)
  have hf := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.free)
  have hj := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.selected)
  have hQImages := Derives.conjL (.conjR hOpen)
  have hQLists := SyntaxMixedImageCodePairs.term_lists pr.w (images 6) (images 7)
    pr.a pr.f pr.z pr.Big (images 8) (images 9) (.conjR (.conjR (.conjR (.conjR hQImages))))
  have hXType := ForcingCodeRecursion.target_type Reln Dom pr.w pr.z pr.f pr.j pr.a (r nX) (r X)
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX))
  have hWeakType := SyntaxWeakenFreeOutput.target_type pr.w pr.z pr.b pr.Big (pr.layout 3) Weak hWeak
  have hLocalType := Derives.conjR hLocal
  have hOpenTail := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen))))))
  have hBody := SyntaxMixedFormulaJudgment.target_type pr.w (u 7) (images 9) pr.A pr.f pr.z pr.Big
    (v 2) (u 8) (.conjL (.conjR hOpenTail))
  have pWeak := ForcingRelationGuardProof.project hZ test false pr.w pr.z pr.Big Weak (u 8) Local
    hw hz hWeakType hBody hLocalType (.conjL hLocal)
  have c2 := Derives.conjL (.conjR (.conjR hLayout))
  have c3 := Derives.conjL (.conjR (.conjR (.conjR hLayout)))
  have c1 := Derives.conjL (.conjR hLayout)
  have c0 := Derives.conjL hLayout
  have pTwo := ForcingRelationGuardProof.chain hZ test pr.w pr.z pr.Big Local Weak (ctx 2)
    hw hz hLocalType hWeakType (.conjR c2) pWeak
    (ForcingRelationGuardProof.project hZ test true pr.w pr.z pr.Big (y 0) (ctx 2) Weak
      hw hz hExtra (.conjR c2) hWeakType (.conjL c3))
  have pPre := ForcingRelationGuardProof.chain hZ test pr.w pr.z pr.Big Local (ctx 2) (pr.Pre 1)
    hw hz hLocalType (.conjR c2) hPreType pTwo
    (ForcingRelationGuardProof.project hZ test false pr.w pr.z pr.Big (pr.Pre 1) (ctx 1) (ctx 2)
      hw hz hPreType (.conjR c1) (.conjR c2) (.conjL c2))
  have pOne := ForcingRelationGuardProof.chain hZ test pr.w pr.z pr.Big Local (ctx 2) (ctx 1)
    hw hz hLocalType (.conjR c2) (.conjR c1) pTwo
    (ForcingRelationGuardProof.project hZ test true pr.w pr.z pr.Big (pr.Pre 1) (ctx 1) (ctx 2)
      hw hz hPreType (.conjR c1) (.conjR c2) (.conjL c2))
  have hQmemType := SyntaxMixedFormulaJudgment.target_type pr.w (Prefixes 2) (pr.images 9)
    pr.A3 pr.f pr.z pr.Big _ (H 1)
    (ForcingPreorderLeaves.leaf_at pr.w (Prefixes 2) (pr.images 9) pr.A3 pr.f pr.z pr.Big pr.raw H Tails 1
      (.conjR (.conjR (.conjR (.conjR hLeaves)))))
  have pQ := ForcingRelationGuardProof.chain hZ test pr.w pr.z pr.Big Local (ctx 1) (H 1)
    hw hz hLocalType (.conjR c1) hQmemType pOne
    (ForcingRelationGuardProof.project hZ test false pr.w pr.z pr.Big (H 1) (ctx 0) (ctx 1)
      hw hz hQmemType (.conjR c0) (.conjR c1) (.conjL c1))
  have hRType := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hSelected
  have hOldUpdate := Derives.conjL (.conjR (.conjR hOld))
  have hNewUpdate := Derives.conjL (.conjR (.conjR hNew))
  have eBaseRow : base 9 = pr.images 9 := eBase
  have hOldRow : Derives Δ (ForcingReflexiveImages.replacement pr.w pr.f pr.z pr.Big
      (pr.images 9) pr.j (pr.P 1 2) Old) := by rw [← eBaseRow]; exact hOldUpdate
  have hNewRow : Derives Δ (ForcingReflexiveImages.replacement pr.w pr.f pr.z pr.Big
      (pr.images 9) pr.j (pr.P 1 1) (images 9)) := by rw [← eBaseRow]; exact hNewUpdate
  have hSelectedRow : Derives Δ (ForcingReflexiveImages.replacement pr.w pr.f pr.z pr.Big
      (pr.images 9) pr.j (pr.P 1 0) Selected) := by rw [← eBaseRow]; exact hSelected
  have hexQ := SyntaxMixedFormulaOutputInduction.actual_exists hZ pr.w (images 8) (images 9)
    pr.a pr.f pr.z pr.Big (r X) hw (.conjI hXType hQLists)
  have hexR := SyntaxMixedFormulaOutputInduction.actual_exists hZ pr.w (images 8) Selected
    pr.a pr.f pr.z pr.Big (r X) hw (.conjI hXType (.conjI (.conjL hQLists) hRType))
  refine eliminate_objects hZ 1 (fun s ys => substituted (s pr.w) (s (images 8)) (s (images 9))
    (s pr.a) (s pr.f) (s pr.z) (s pr.Big) (s (r X)) (ys 0)) hexQ (out.rename r) ?_
  intro l1 Δ1 s ys hZ1 move hAtQ
  refine eliminate_objects hZ1 1 (fun t zs => substituted (t (s pr.w)) (t (s (images 8))) (t (s Selected))
    (t (s pr.a)) (t (s pr.f)) (t (s pr.z)) (t (s pr.Big)) (t (s (r X))) (zs 0))
    (of_eq (SyntaxMixedFormulaOutputSyntax.existsOutput_rename _ _ _ _ _ _ _ _ s) (move hexR))
    ((out.rename r).rename s) ?_
  intro l2 Δ2 t zs hZ2 move2 hAtR
  let e := t ∘ s
  let pe := pr.map e
  let ρ := e ∘ r
  have carry {A : Formula l} (ha : Derives Δ A) : Derives Δ2 (A.rename e) :=
    of_eq (SourceAlgebra.rename_comp A s t) (move2 (move ha))
  have orig {A : Formula m} (ha : Derives Γ A) : Derives Δ2 (A.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp A r e) (carry (lift ha))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hAtQ2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (move2 hAtQ)
  have hQImages2 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images e) (carry hQImages)
  have hWeakX := ForcingWeakenedImages.from_queries hZ2 pe.w pe.a pe.f pe.z pe.b pe.Big pe.T pe.SNew
    (ρ X) (ρ Xq) (t (ys 0)) (e ∘ images) (.conjI hQImages2
      (.conjI (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (orig hXq)) hAtQ2))
  have hOps := Derives.conjL (.conjR hQImages2)
  have pAtQ := ForcingOldParentInstance.raise_implication hZ2 test pe.w pe.z pe.b pe.Big
    (pe.layout 3) (ρ Xq) (e Weak) (t (ys 0)) (e (images 0)) (e (images 1))
    hw2 hz2 (.conjL (.conjR (.conjL hQImages2))) (.conjL hOps) (.conjL (.conjR hOps))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (carry hWeak)) hWeakX
    (of_eq (implication_rename test _ _ _ _ _ ρ) (orig pXq))
  have data := of_eq (normalizedImplicationOpeningData_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ nv e) (carry hData)
  have guards := of_eq (ForcingRawModalBody.guardData_rename Reln pr.w (u 7) Old pr.A pr.f pr.z pr.Big
    (pr.P 1 0) (nv 3) (nv 5) (nv 6) (nv 8) (nv 9) (nv 1) gv e) (carry hGuards)
  have compiler := Derives.conjL (.conjR data)
  have shell := Derives.conjL (.conjR (.conjR data))
  have pAtR := with_monotonicity_from_implication_row hZ2 Dom pe (e (nv 3)) (e (images 8))
    (t (ys 0)) (zs 0) (ρ nX) (ρ X) (e (images 9)) (e Selected) (e Old) (e (nv 5)) (e (gv 1))
    (e Weak) (e Local) (e ∘ row) hw2 hz2
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hOne))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hTwo))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hThree))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hj))
    (of_eq (successor_rename _ _ e) (carry (.conjL (.conjR (.conjR (.conjR (.conjL hOpen)))))))
    (.conjR (.conjR (.conjL compiler)))
    (of_eq (ForcingMemberRows.rowData_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e) (carry hLeaves))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hPre))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hNewRow))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hSelectedRow))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hOldRow))
    (.conjL (.conjR guards))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (orig hNX))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (orig hX)) hAtQ2 hAtR
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hWeakType))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hLocalType)) pAtQ
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pWeak))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pPre))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pQ))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pMember))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pRowOrder))
  have openedGuards := Derives.conjL guards
  have hMember := Derives.conjL (.conjR (.conjL openedGuards))
  have hOrder := Derives.conjL (.conjR (.conjR openedGuards))
  have pOpened := Derives.conjR (.conjR (.conjR (.conjR (.conjR data))))
  refine of_eq (SourceAlgebra.rename_comp (out.rename r) s t).symm ?_
  refine of_eq (SourceAlgebra.rename_comp out r e).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ ρ).symm ?_
  exact force_implication_from_opened_witness hZ2 Reln pe.w pe.z pe.a pe.A pe.f pe.j (ρ Y) (ρ N)
    pe.b pe.T pe.SNew (e M) (e O) (pe.layout 3) (ρ F) (ρ Bot) (pe.Cr 1) pe.Big (pe.P 1 0) (e Weak) (e Local)
    (e (base 9)) (pe.P 1 2) (pe.P 1 1) (e Old) (e Selected) (e (nv 5)) (e (nv 6)) (ρ X)
    (e (nv 0)) (e (nv 4)) (ρ Q) (zs 0) (e (nv 1)) (e (gv 1)) (e (gv 2))
    (e ∘ v) (e ∘ images) (e ∘ u) (e ∘ x) (fun i => e (nv (i.natAdd 5).succ.succ))
    (of_eq (existsForceNegAt_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v e) (carry hWitness))
    (of_eq (ForcingFreshParentOpening.quantifiedData_rename false _ _ _ _ _ _ _ _ _ _ _ _ _ _ images u e) (carry hOpen))
    (of_eq (ForcingRawModalBody.nestedData_rename 0 _ _ _ _ _ _ _ _ _ _ _ _ x e) (carry hFields))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (orig hNeg))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (orig h.background))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (orig hF))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (carry hWeak))
    (of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]; rfl) (carry hLocal))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ ρ) (orig hBot))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hOldUpdate))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hNewUpdate))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hSelected))
    (.conjL (.conjR compiler)) shell (.conjL data) hAtR
    (.conjL (.conjR (.conjR (.conjR data)))) hMember hOrder pOpened
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pMember))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pOrder)) pAtR

/-- The original forward implication from the actual compilation, queries
and common runtime. The original density and negation codes are generated
inside the object proof. -/
theorem force_implication_forward_from_runtime {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p) (Dom : Formula (k+1))
    (nX nY X Y Q Parent Xq F : Fin m)
    (hNX : Derives Γ (formulaCode p.w nX p.a p.z))
    (hNY : Derives Γ (formulaCode p.w nY p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom nX X))
    (hY : Derives Γ (p.compiled Reln Dom nY Y))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln p.w p.a p.A p.f p.j X Y Q))
    (hParent : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent))
    (hXq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X Xq))
    (pParent : Derives Γ (implication test p.w p.z p.b (p.layout 3) Parent))
    (pXq : Derives Γ (implication test p.w p.z p.b (p.layout 3) Xq))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b Y F)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) F) := by
  let out := implication test p.w p.z p.b (p.layout 3) F
  have hSource := SyntaxMixedFormulaOutput.input_of_substituted h.zf p.w p.T p.SNew p.a p.f p.z p.b Y F h.omega hF
  have hDensity := ForcingDensityCode.from_tables h.zf Reln p.w p.a p.A p.B p.f p.j Y p.z p.b p.T p.SNew
    h.omega h.first h.second h.free h.selected (.conjL hSource) (.conjR hSource)
  have hNegative := ForcingNegCode.total h.zf Reln p.w p.a p.A p.f p.j Y h.omega h.first h.free h.selected (.conjL hSource)
  have hFalse := SyntaxConstructors.exists_constructor h.zf 0 0 p.w Fin.elim0 h.omega (.eqRefl p.w)
  refine eliminate_objects h.zf 2 (fun r v => ForcingDensityCode.queryData Reln (r p.w) (r p.a) (r p.A)
    (r p.B) (r p.f) (r p.j) (r Y) (r p.z) (r p.b) (r p.T) (r p.SNew) (v 0) (v 1)) hDensity out ?_
  intro l Δ r v hZ1 lift hQueries
  refine eliminate_objects hZ1 1 (fun s n => ForcingNegCode.compiled Reln (s (r p.w)) (s (r p.a))
    (s (r p.A)) (s (r p.f)) (s (r p.j)) (s (r Y)) (n 0))
    (of_eq (by simp only [ForcingNegCode.existsCompiled, Formula.rename, Formula.liftRen, Fin.lastCases_last,
      Fin.lastCases_castSucc, ForcingNegCode.compiled_rename]; rfl) (lift hNegative)) (out.rename r) ?_
  intro l1 Δ1 s y hZ2 move hNeg
  let e := s ∘ r
  have carry {A : Formula m} (ha : Derives Γ A) : Derives Δ1 (A.rename e) :=
    of_eq (SourceAlgebra.rename_comp A r s) (move (lift ha))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t b => (Formula.mem (b 0) (t (e p.w))).conj
    (SyntaxAtomSyntax.zeroScalar (t (e p.w)) (b 0)))
    (of_eq (by simp only [SyntaxNodeSyntax.existsConstructor, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      SyntaxAtomSyntax.zeroScalar, SyntaxAtomSyntax.zero_map, Formula.liftRen, Fin.lastCases_last,
      Fin.lastCases_castSucc]; rfl) (carry hFalse)) (out.rename e) ?_
  intro l2 Δ2 t b hZ3 move2 hb
  let ρ := t ∘ e
  have lift2 {A : Formula m} (ha : Derives Γ A) : Derives Δ2 (A.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp A e t) (move2 (carry ha))
  have hd := of_eq (ForcingDensityCode.queryData_rename _ _ _ _ _ _ _ _ _ _ _ _ _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (move2 (move hQueries)))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ ρ).symm ?_
  exact force_implication_forward_at_frame (h.map ρ hZ3 (fun ha => lift2 ha)) Dom (ρ nX) (ρ nY)
    (ρ X) (ρ Y) (t (y 0)) (ρ Q) (ρ Parent) (ρ Xq) (ρ F) (b 0) (t (s (v 0))) (t (s (v 1)))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (lift2 hNX))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (lift2 hNY))
    (of_eq (p.compiled_rename Reln Dom nX X ρ) (lift2 hX))
    (of_eq (p.compiled_rename Reln Dom nY Y ρ) (lift2 hY))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ t) (move2 hNeg))
    (of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ ρ) (lift2 hImp))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (lift2 hParent))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (lift2 hXq))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (lift2 pParent))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (lift2 pXq))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (lift2 hF))
    (.conjR hb) (.conjL hd) (.conjR hd)

private def forceImplicationForwardInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (nX nY X Y Q Parent Xq F : Fin m) : Formula m :=
  (p.runtime Reln).conj
    ((successor p.A p.a).conj
    ((successor p.B p.A).conj
    ((successor p.C p.B).conj
    ((formulaCode p.w nX p.a p.z).conj
    ((formulaCode p.w nY p.a p.z).conj
    ((p.compiled Reln Dom nX X).conj
    ((p.compiled Reln Dom nY Y).conj
    ((ForcingLogicalCode.binary 2 Reln p.w p.a p.A p.f p.j X Y Q).conj
    ((substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent).conj
    ((substituted p.w p.T p.SNew p.a p.f p.z p.b X Xq).conj
    ((implication test p.w p.z p.b (p.layout 3) Parent).conj
    ((implication test p.w p.z p.b (p.layout 3) Xq).conj
    (substituted p.w p.T p.SNew p.a p.f p.z p.b Y F)))))))))))))

/-- Original forward forcing implication on the common runtime, replayed
in the ordinary native ZF kernel. The witness antecedent and both actual
guard proofs are constructed in the object derivation. -/
theorem force_implication_forward_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C nX nY X Y Q Parent Xq F : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
      raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((forceImplicationForwardInput Reln Dom p nX nY X Y Q Parent Xq F).imp
        (implication test w z b (layout 3) F)).close)) := by
  dsimp only
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
    raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
  let Input := forceImplicationForwardInput Reln Dom p nX nY X Y Q Parent Xq F
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have runtime := DensityInputs.of_runtime (p := p) (ZFContext.add (ZFContext.source_ZF m) Input)
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3)
  exact force_implication_forward_from_runtime runtime Dom nX nY X Y Q Parent Xq F
    (.conjL h4) (.conjL h5) (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9)
    (.conjL h10) (.conjL h11) (.conjL h12) h13

-- Open the actual consequent negation compiler before applying its
-- reflexive instance at the selected condition.
private theorem reflexive_refutation_from_compiled_negation {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f b j L S Base K Extra A1 A2 A3 Cr Bd Refl Pre Y Neg Yq Nq Local Bot : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b (P 1)))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b Base))
    (hUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j (P 1) S))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hRow : Derives Γ (ForcingPreorderLeaves.data test Reln w z A1 A2 A3 f b Cr Bd Base Refl Pre raw Gb H U I P N V))
    (hPre : Derives Γ (substituted w Bd Base z f z b (raw 0) Pre))
    (hExtra : Derives Γ (formulaCode w Extra z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y Neg))
    (hYq : Derives Γ (substituted w L S a f z b Y Yq))
    (hNq : Derives Γ (substituted w L S a f z b Neg Nq))
    (hLocal : Derives Γ (formulaCode w Local z b))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (pGlobal : Derives Γ (implication test w z b Local (layout 3)))
    (pYq : Derives Γ (implication test w z b Local Yq))
    (pNq : Derives Γ (implication test w z b Local Nq)) :
    Derives Γ (implication test w z b Local Bot) := by
  let out := implication test w z b Local Bot
  refine eliminate_objects hZ 5 (fun r cv => ForcingNegCode.data Reln (r w) (r a) (r A) (r f)
    (r j) (r Y) (r Neg) cv) (.conjR hNeg) out ?_
  intro l Δ r cv hZ1 lift hCompiler
  have hShell := Derives.conjR (.conjR (.conjR (.conjR hCompiler)))
  refine eliminate_objects hZ1 4 (fun s sv => ForcingNegCode.shellData (s (r w)) (s (r a)) (s (r A)) (s (r f))
    (s (cv 3)) (s (cv 4)) (s (cv 2)) (s (r Neg)) sv) hShell (out.rename r) ?_
  intro l1 Δ1 s sv hZ2 move hShell2
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hCompiler2 := of_eq (ForcingNegCode.data_rename Reln _ _ _ _ _ _ _ cv s) (move hCompiler)
  have pFalse := ForcingDensityGuards.negative_reflexive_contradiction hZ2 Reln (e w) (e z) (e a) (e A)
    (e f) (e b) (e j) (e L) (e S) (e Base) (e K) (e Extra) (e A1) (e A2) (e A3) (e Cr) (e Bd)
    (e Refl) (e Pre) (e Y) (e Neg) (e Yq) (e Nq) (e Local)
    (e ∘ raw) (e ∘ Gb) (e ∘ H) (e ∘ layout) (e ∘ U) (e ∘ I) (e ∘ P) (e ∘ N) (e ∘ V) (s ∘ cv) sv
    hw2 hz2 (of_eq (successor_rename _ _ e) (carry hA))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry ht))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hj))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hBase))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hUpdate))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA2))
    (of_eq (ForcingPreorderLeaves.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ raw Gb H U I P N V e) (carry hRow))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hPre))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hExtra))
    (of_eq (ForcingProofContext.layoutData_rename _ _ _ _ _ _ _ e) (carry hLayout))
    hCompiler2 hShell2
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hYq))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hNq))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hLocal))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pGlobal))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pYq))
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pNq))
  have eFalse := SyntaxConstructors.unique hZ2 0 0 (e w) Fin.elim0 (sv 0) (e Bot) hw2
    (.conjL (.conjL hShell2)) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (carry hBot))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ e).symm ?_
  exact witness_proof_output (e w) (e z) (e b) (e Local) (sv 0) (e Bot) eFalse pFalse


/-- Reverse forcing implication at the actual opened condition. The local
right-hand implication gives the consequent there. Refute its negative
using the original reflexive instance and discharge the conjunction into
the very same tail output of the normalized forcing implication. -/
private theorem force_implication_reverse_tail {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f b j L Prefix Old S Base K Extra A1 A2 A3 Cr Bd Refl Pre p
      X Y Neg And Rebound Bot SourceTail Xq Yq Nq Tail Guarded Rule : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b (P 1)))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z b Base))
    (hOld : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j p Old))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j (P 1) S))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w (P 1) L Prefix))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hRow : Derives Γ (ForcingPreorderLeaves.data test Reln w z A1 A2 A3 f b Cr Bd Base Refl Pre raw Gb H U I P N V))
    (hPre : Derives Γ (substituted w Bd Base z f z b (raw 0) Pre))
    (hExtra : Derives Γ (formulaCode w Extra z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y Neg))
    (hAnd : Derives Γ (binaryCode 0 w X Neg And))
    (hRebind : Derives Γ (ForcingConditionRebind.compiled w a f A j And Rebound))
    (hBot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (hSourceTail : Derives Γ (binaryCode 2 w Rebound Bot SourceTail))
    (hTail : Derives Γ (substituted w Prefix Old A f z b SourceTail Tail))
    (hXq : Derives Γ (substituted w L S a f z b X Xq))
    (hYq : Derives Γ (substituted w L S a f z b Y Yq))
    (hNq : Derives Γ (substituted w L S a f z b Neg Nq))
    (hGuarded : Derives Γ (formulaCode w Guarded z b))
    (hRule : Derives Γ (binaryCode 2 w Xq Yq Rule))
    (pGlobal : Derives Γ (implication test w z b Guarded (layout 3)))
    (pRule : Derives Γ (implication test w z b Guarded Rule)) :
    Derives Γ (implication test w z b Guarded Tail) := by
  let out := implication test w z b Guarded Tail
  have hXInputs := SyntaxMixedFormulaOutput.input_of_substituted hZ w L S a f z b X Xq hw hXq
  have hNInputs := SyntaxMixedFormulaOutput.input_of_substituted hZ w L S a f z b Neg Nq hw hNq
  have hSourceAnd := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ w a f X Neg And hw hAnd))
    (.conjI (.conjR (FormulaCodeProperties.guards w X a f (.conjL hXInputs)))
      (.conjI (.conjL hXInputs) (.conjL hNInputs)))
  have target_type {C D : Fin m} (h : Derives Γ (substituted w L S a f z b C D)) :=
    SyntaxMixedFormulaJudgment.target_type w L S a f z b C D h
  have hXT := target_type hXq
  have hYT := target_type hYq
  have hNT := target_type hNq
  have hRuleT := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b Xq Yq Rule hw hRule))
    (.conjI (.conjR (FormulaCodeProperties.guards w Xq z b hXT)) (.conjI hXT hYT))
  have hGlobalT := Derives.conjR (.conjL (.conjR (.conjR (.conjR hLayout))))
  have hBotT := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff hZ false w z b Bot hw hBot))
    (.conjR (FormulaCodeProperties.guards w Guarded z b hGuarded))
  refine with_coded_binary hZ false w z b Xq Nq hw hXT hNT out ?_
  intro l Δ r Pair hZ1 lift hPair hPairT
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hGuarded1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hGuarded)
  refine with_coded_binary hZ1 false (r w) (r z) (r b) (r Guarded) Pair hw1 hGuarded1 hPairT (out.rename r) ?_
  intro l1 Δ1 s Local hZ2 move hAndLocal hLocalT
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have typed {F : Fin m} (h : Derives Γ (formulaCode w F z b)) :=
    of_eq (formulaCode_rename _ _ _ _ e) (carry h)
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hPair2 := of_eq (binaryCode_rename 0 _ _ _ _ s) (move hPair)
  have hPairT2 := of_eq (formulaCode_rename _ _ _ _ s) (move hPairT)
  have pGuarded := ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e b)
    (e Guarded) (s Pair) Local hw2 hz2 (typed hGuarded) hPairT2 hLocalT hAndLocal
  have pPair := ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e b)
    (e Guarded) (s Pair) Local hw2 hz2 (typed hGuarded) hPairT2 hLocalT hAndLocal
  have pX := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e b) Local (s Pair) (e Xq)
    hw2 hz2 hLocalT hPairT2 (typed hXT) pPair
    (ForcingRelationGuardProof.project hZ2 test false (e w) (e z) (e b) (e Xq) (e Nq) (s Pair)
      hw2 hz2 (typed hXT) (typed hNT) hPairT2 hPair2)
  have pNeg := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e b) Local (s Pair) (e Nq)
    hw2 hz2 hLocalT hPairT2 (typed hNT) pPair
    (ForcingRelationGuardProof.project hZ2 test true (e w) (e z) (e b) (e Xq) (e Nq) (s Pair)
      hw2 hz2 (typed hXT) (typed hNT) hPairT2 hPair2)
  have from_guarded {F : Fin m} (ht : Derives Γ (formulaCode w F z b))
      (hp : Derives Γ (implication test w z b Guarded F)) :=
    ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e b) Local (e Guarded) (e F)
      hw2 hz2 hLocalT (typed hGuarded) (typed ht) pGuarded
      (of_eq (implication_rename test _ _ _ _ _ e) (carry hp))
  have pY := ForcingDensityGuards.apply_under_background hZ2 (e w) (e z) (e b) Local (e Xq) (e Yq) (e Rule)
    hw2 hz2 hLocalT (typed hXT) (typed hYT)
    (of_eq (binaryCode_rename 2 _ _ _ _ e) (carry hRule)) pX (from_guarded hRuleT pRule)
  have hSelected2 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hSelected)
  have hBot2 := of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (carry hBot)
  have hA2' := of_eq (successor_rename _ _ e) (carry hA)
  have ht2 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry ht)
  have hXq2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hXq)
  have hNq2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hNq)
  have pFalse := reflexive_refutation_from_compiled_negation hZ2 Reln
    (e w) (e z) (e a) (e A) (e f) (e b) (e j) (e L) (e S) (e Base) (e K) (e Extra)
    (e A1) (e A2) (e A3) (e Cr) (e Bd) (e Refl) (e Pre) (e Y) (e Neg) (e Yq) (e Nq) Local (e Bot)
    (e ∘ raw) (e ∘ Gb) (e ∘ H) (e ∘ layout) (e ∘ U) (e ∘ I) (e ∘ P) (e ∘ N) (e ∘ V)
    hw2 hz2 hA2' ht2 (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hj))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hBase)) hSelected2
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA2))
    (of_eq (ForcingPreorderLeaves.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ raw Gb H U I P N V e) (carry hRow))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hPre)) (typed hExtra)
    (of_eq (ForcingProofContext.layoutData_rename _ _ _ _ _ _ _ e) (carry hLayout))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ e) (carry hNeg))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hYq)) hNq2 hLocalT hBot2
    (from_guarded hGlobalT pGlobal) pY pNeg
  have hAnd2 := of_eq (binaryCode_rename 0 _ _ _ _ e) (carry hAnd)
  have hLists := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ e) (carry (.conjR hXInputs))
  have hPairQuery := Derives.impE (.conjR (SyntaxMixedFormulaEndpoints.binary_iff hZ2 0 (e w) (e L) (e S)
    (e a) (e f) (e z) (e b) (e And) (s Pair) (e X) (e Neg) (e Xq) (e Nq)
    hw2 (.conjI (of_eq (formulaCode_rename _ _ _ _ e) (carry hSourceAnd)) hLists) hAnd2 hPair2))
    (.conjI hXq2 hNq2)
  have hTailCode := ForcingRawNegTail.canonical_code hZ2 (e w) (e z) (e a) (e A) (e f) (e b)
    (e L) (e Prefix) (e Old) (e Base) (e j) (e (P 1)) (e p) (e S) (e And) (e Rebound)
    (e Bot) (e SourceTail) (e Tail) (s Pair) (e Bot) hw2 hz2 ht2
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ e) (carry hPrefix))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hOld)) hSelected2
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ e) (carry hRebind))
    (of_eq (binaryCode_rename 2 _ _ _ _ e) (carry hSourceTail)) hBot2
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hTail)) hPairQuery hBot2
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ e).symm ?_
  exact curry_into hZ2 (e w) (e z) (e b) (e Guarded) (s Pair) Local (e Bot) (e Tail)
    hw2 hz2 (typed hGuarded) hPairT2 (typed hBotT) hAndLocal hTailCode pFalse


private def reverseImplicationOpeningPrefix {k m} (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) : List (Formula m) :=
  [ ForcingRawModalBody.negativeRecord Reln w z a f A b c d (P 1) R Old j And Q (sv 3) Parent images opened cv sv,
    ForcingRawModalBody.data w (opened 7) (images 9) A f z d (cv 3) (cv 4) (sv 1) (sv 2) (opened 8) point,
    binaryCode 0 w X Neg And,
    ForcingNegCode.compiled Reln w a A f j Y Neg,
    SyntaxWeakenFreeSyntax.weakened w z b d G W,
    FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two W (point 1)) H0 z d,
    FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two H0 (point 2)) H1 z d,
    SyntaxNumeralSyntax.numeral k K,
    SyntaxNumeralSyntax.numeral (k+2) f,
    SyntaxNumeralSyntax.numeral (k+1) j,
    SyntaxMixedImageCodeSyntax.termList w f z d Base,
    ForcingReflexiveImages.replacement w f z d Base j p (images 9),
    ForcingReflexiveImages.replacement w f z d Base j (P 1) S,
    SyntaxNumeralSyntax.numeral 1 A1,
    SyntaxNumeralSyntax.numeral 2 A2,
    ForcingPreorderLeaves.data test Reln w z A1 A2 A3 f d c Bd Base Refl Pre raw Gb H U I P N V,
    substituted w Bd Base z f z d (raw 0) Pre,
    formulaCode w Extra z d,
    ForcingProofContext.layoutData w z d Extra Pre H layout,
    substituted w (images 8) S a f z d X Xq,
    substituted w (images 8) S a f z d Y Yq,
    substituted w (images 8) S a f z d Neg Nq ]

private def reverseImplicationOpeningInput {k m} (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rule : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) : Formula m :=
  (reverseImplicationOpeningPrefix Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
    X Y Neg And Q Parent G W H0 H1 Xq Yq Nq raw Gb H layout U I P N V images opened cv sv point).foldr Formula.conj
      ((binaryCode 2 w Xq Yq Rule).conj ((implication test w z d H1 (layout 3)).conj
        (implication test w z d H1 Rule)))

/-- Close the original reverse implication from its actual fresh opening.
The pointwise premise is the Root proof of the implication between the two
actual selected-condition queries under the opened guard context. -/
theorem force_implication_reverse_from_opening {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rule : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m)
    (hInput : Derives Γ (reverseImplicationOpeningInput Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
    X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rule raw Gb H layout U I P N V images opened cv sv point)) :
    Derives Γ (implication test w z b G Parent) := by
  have hRecord := Derives.conjL hInput
  have hOpening := Derives.conjL hRecord
  have hCompiler := Derives.conjL (.conjR hRecord)
  have hShell := Derives.conjL (.conjR (.conjR hRecord))
  have hArgs := Derives.conjR hInput
  have hNested := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hAnd := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hNeg := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hWeak := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hAnd0 := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hAnd1 := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hK := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hf := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hj := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hBase := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hOld := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hSelected := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hA1 := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hA2 := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hRow := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hPre := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hExtra := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hLayout := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hXq := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hYq := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hNq := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have hRule := Derives.conjL hArgs
  have hArgs := Derives.conjR hArgs
  have pGlobal := Derives.conjL hArgs
  have pRule := Derives.conjR hArgs
  have hOpenInput := Derives.conjL hOpening
  have hw := Derives.conjL hOpenInput
  have hz := Derives.conjL (.conjR hOpenInput)
  have hA := Derives.conjL (.conjR (.conjR hOpenInput))
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpenInput))))))
  have hOpenTail := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpening))))))
  have hPrefix := Derives.conjL hOpenTail
  have hLeft := Derives.conjL hNested
  have hRight := Derives.conjR hNested
  have hTail := Derives.conjR (.conjR hRight)
  have pTail := force_implication_reverse_tail hZ Reln w z a A f d j (images 8) (opened 7)
    (images 9) S Base K Extra A1 A2 A3 c Bd Refl Pre p X Y Neg And (cv 2) (sv 0) (sv 1)
    Xq Yq Nq (point 3) H1 Rule raw Gb H layout U I P N V
    hw hz hA ht hK hf hj hBase hOld hSelected hPrefix hA1 hA2 hRow hPre hExtra hLayout
    hNeg hAnd (.conjL (.conjR hCompiler)) (.conjL (.conjL hShell)) (.conjL (.conjL (.conjR hShell))) hTail
    hXq hYq hNq (.conjR hAnd1) hRule pGlobal pRule
  have typed {X Y : Fin m} (h : Derives Γ (substituted w (opened 7) (images 9) A f z d X Y)) :=
    SyntaxMixedFormulaJudgment.target_type w (opened 7) (images 9) A f z d X Y h
  exact close_guarded_universal hZ w z a f A b c d (P 1) R Old Q (sv 3) Parent G W
    (point 1) (point 2) (point 3) (point 0) H0 H1 images opened hOpening hWeak
    (typed (.conjL (.conjR hLeft))) (typed (.conjL (.conjR hRight))) (typed hTail)
    (typed (.conjR (.conjR hLeft))) hAnd0 hAnd1 (.conjL hLeft) (.conjL hRight) pTail

/-- Ordinary native ZF replay of the reverse implication from the actual
fresh opening and its pointwise implication proof. -/
theorem force_implication_reverse_opening_kernel_certificate {k m} (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rule : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((reverseImplicationOpeningInput Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
    X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rule raw Gb H layout U I P N V images opened cv sv point).imp
        (implication test w z b G Parent)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := reverseImplicationOpeningInput Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
    X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rule raw Gb H layout U I P N V images opened cv sv point
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have hInput : Derives Γ Input := .hyp (Or.inl rfl)
  exact force_implication_reverse_from_opening (ZFContext.add (ZFContext.source_ZF m) Input)
    Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
    X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rule raw Gb H layout U I P N V images opened cv sv point hInput


-- Apply the source implication rule on a diagonal preorder row. Both
-- roles use the same condition, and reflexivity supplies the actual order.
private theorem force_mp_at_diagonal_runtime {k m} {Γ : Context m} {Reln : Formula (k+2)}
    {p : DensityFrame m} (h : DensityInputs Γ Reln p) (Dom : Formula (k+1))
    (G Carrier Member nX nY X Y Q Parent Xp F : Fin m)
    (same : p.P 0 2 = p.P 0 1)
    (hG : Derives Γ (formulaCode p.w G p.z p.b))
    (hV : Derives Γ (StructuralListFieldSyntax.field p.w p.S p.K Carrier))
    (hMember : Derives Γ (ForcingMemberGuardOpening.result p.w (p.P 0 1) Carrier Member))
    (pMember : Derives Γ (implication test p.w p.z p.b G Member))
    (hPre : Derives Γ (substituted p.w p.R p.S p.z p.f p.z p.b (p.raw 0) (p.Pre 0)))
    (pPre : Derives Γ (implication test p.w p.z p.b G (p.Pre 0)))
    (hNX : Derives Γ (formulaCode p.w nX p.a p.z))
    (hNY : Derives Γ (formulaCode p.w nY p.a p.z))
    (hX : Derives Γ (p.compiled Reln Dom nX X))
    (hY : Derives Γ (p.compiled Reln Dom nY Y))
    (hImp : Derives Γ (ForcingLogicalCode.binary 2 Reln p.w p.a p.A p.f p.j X Y Q))
    (hParent : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent))
    (hXp : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X Xp))
    (hF : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b Y F))
    (hExtraCode : Derives Γ (binaryCode 0 p.w Parent Xp p.Extra))
    (pExtra : Derives Γ (implication test p.w p.z p.b G p.Extra)) :
    Derives Γ (implication test p.w p.z p.b G F) := by
  let out := implication test p.w p.z p.b G F
  let row : Fin 24 → Fin m := fun i => p.rows (i.castAdd 24)
  let H := ForcingMemberRows.leafFields row
  let Gb := ForcingMemberRows.backgroundFields row
  let U := ForcingMemberRows.nativeFields (p.U0 0) row
  let I := ForcingMemberRows.proofFields row
  let N := ForcingMemberRows.tailFields row
  let V := ForcingMemberRows.prefixFields row
  have hGlobal := Derives.conjL h.runtime
  have hReln := Derives.conjL hGlobal
  have hMembers := Derives.conjL hReln
  have hMemberIn := Derives.conjL hMembers
  have hOne := Derives.conjL (.conjR hMemberIn)
  have hTwo := Derives.conjL (.conjR (.conjR hMemberIn))
  have hThree := Derives.conjR hReln
  have hK := Derives.conjL (.conjR (.conjR (.conjR hMemberIn)))
  have hRow : Derives Γ (ForcingMemberRows.rowData test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b
      (p.Cr 0) p.R p.S (p.Refl 0) (p.Pre 0) (p.U0 0) p.raw (p.P 0) row) :=
    .conjL (.conjR hMembers)
  have hCore := Derives.conjL (.conjL (.conjR hRow))
  have hPreCode : Derives Γ (binaryCode 0 p.w (p.Refl 0) (U 0) (p.Pre 0)) := .conjL (.conjR hCore)
  have hRefl := ForcingPreorderInstances.reflexive_query h.zf Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b
    p.R p.S (p.Pre 0) (p.Refl 0) (U 0) p.raw h.omega (.conjL hRow) hPre hPreCode
  have hLayout := Derives.conjR (.conjR (.conjR hGlobal))
  have hExtra := Derives.conjL (.conjR (.conjR hGlobal))
  have hPreT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hPre
  have hParentT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hParent
  have hXpT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hXp
  have hFT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hF
  have hG0 := Derives.conjL (.conjR (.conjR (.conjR hLayout)))
  have hMiddle := Derives.conjR (.conjL (.conjR (.conjR hLayout)))
  have pToExtra := ForcingRelationGuardProof.project h.zf test false p.w p.z p.b p.Extra (p.layout 2) (p.layout 3)
    h.omega h.zero hExtra hMiddle (.conjR hG0) (.conjL hG0)
  have pParent := ForcingRelationGuardProof.chain h.zf test p.w p.z p.b (p.layout 3) p.Extra Parent
    h.omega h.zero (.conjR hG0) hExtra hParentT pToExtra
    (ForcingRelationGuardProof.project h.zf test false p.w p.z p.b Parent Xp p.Extra
      h.omega h.zero hParentT hXpT hExtra hExtraCode)
  have pXp := ForcingRelationGuardProof.chain h.zf test p.w p.z p.b (p.layout 3) p.Extra Xp
    h.omega h.zero (.conjR hG0) hExtra hXpT pToExtra
    (ForcingRelationGuardProof.project h.zf test true p.w p.z p.b Parent Xp p.Extra
      h.omega h.zero hParentT hXpT hExtra hExtraCode)
  have hTerms (i : Fin 3) := ForcingRelationWeakening.row_term test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b
    (p.Cr 0) p.R p.S (p.Refl 0) (p.Pre 0) (p.U0 0) p.raw (p.P 0) row hRow i
  have hBase := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted h.zf p.w p.R p.S p.z p.f
    p.z p.b (p.raw 0) (p.Pre 0) h.omega hPre)
  have hUpdate := Derives.conjR (.conjR (.conjR (.conjR h.runtime)))
  have hSelected := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hUpdate
  have leaf_type (i : Fin 6) := SyntaxMixedFormulaJudgment.target_type p.w (V 2) p.S p.A3 p.f p.z p.b _ _
    (ForcingPreorderLeaves.leaf_at p.w (V 2) p.S p.A3 p.f p.z p.b p.raw H N i
      (.conjR (.conjR (.conjR (.conjR hRow)))))
  have member_result (i : Fin 3) := ForcingPreorderMember.raw_from_data h.zf test Reln i p.w p.z p.A1 p.A2 p.A3
    p.f p.b (p.Cr 0) p.R p.S (p.Refl 0) (p.Pre 0) p.K Carrier p.raw Gb H U I (p.P 0) N V
    h.omega h.zero hOne hTwo hK hRow hV
  have eMember1 := ForcingPreorderMember.same_result h.zf p.w (p.P 0 1) Carrier Member (H 1) h.omega
    hMember (member_result 1)
  have hMember2 : Derives Γ (ForcingMemberGuardOpening.result p.w (p.P 0 1) Carrier (H 2)) := by
    rw [← same]
    exact member_result 2
  have eMember2 := ForcingPreorderMember.same_result h.zf p.w (p.P 0 1) Carrier Member (H 2) h.omega hMember hMember2
  have pM1 := witness_proof_output p.w p.z p.b G Member (H 1) eMember1 pMember
  have pM2 := witness_proof_output p.w p.z p.b G Member (H 2) eMember2 pMember
  have hXType := ForcingCodeRecursion.target_type Reln Dom p.w p.z p.f p.j p.a nX X hX
  have hContexts := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ hXType)
  have hHead := SyntaxMixedImageHead.exists_head h.zf p.w p.a p.A p.f h.omega (.conjL hContexts) (.conjR hContexts) h.first
  refine eliminate_objects h.zf 2 (fun r v => SyntaxMixedImageHead.head (r p.w) (r p.A) (r p.f) (v 0) (v 1))
    hHead out ?_
  intro l Δ r v hZ1 lift hHead1
  let pr := p.map r
  have hw1 := of_eq (omega_rename _ r) (lift h.omega)
  have hz1 := of_eq (empty_rename _ r) (lift h.zero)
  have hHeadCode := SyntaxVariableImagePoint.code_subst_index true pr.w (v 0) (v 1) pr.z
    (OmegaUniversal.empty_unique (v 0) pr.z (ZFContext.arithmetic hZ1).base.extensionality (.conjL hHead1) hz1)
    (.conjL (.conjR hHead1))
  have hHeadType := Derives.conjR (.conjR hHead1)
  have ht1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift (hTerms 1))
  have hf1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.free)
  have hS1 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hSelected)
  refine with_direct_witness_guard hZ1 true Reln pr.w pr.z pr.A pr.f pr.b (v 1) (pr.P 0 1) pr.SNew
    hw1 hf1 hHeadType ht1 hS1 (out.rename r) ?_
  intro l1 Δ1 s Direct DirectOut hZ2 move hDirect
  let rev := ForcingExistGuardsCode.reverseOrder Reln
  refine with_direct_witness_guard hZ2 true rev (s pr.w) (s pr.z) (s pr.A) (s pr.f) (s pr.b)
    (s (v 1)) (s (pr.P 0 1)) (s pr.SNew)
    (of_eq (omega_rename _ s) (move hw1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move hf1))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move hHeadType))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move ht1))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (move hS1))
    ((out.rename r).rename s) ?_
  intro l2 Δ2 t Reverse ReverseOut hZ3 advance hReverse
  let u := t ∘ s
  let e := u ∘ r
  let pe := p.map e
  have from1 {A : Formula l} (ha : Derives Δ A) : Derives Δ2 (A.rename u) :=
    of_eq (SourceAlgebra.rename_comp A s t) (advance (move ha))
  have carry {A : Formula m} (ha : Derives Γ A) : Derives Δ2 (A.rename e) :=
    of_eq (SourceAlgebra.rename_comp A r u) (from1 (lift ha))
  have hw2 := of_eq (omega_rename _ e) (carry h.omega)
  have hz2 := of_eq (empty_rename _ e) (carry h.zero)
  have one := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hOne)
  have two := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hTwo)
  have three := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hThree)
  have free := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry h.free)
  have selected := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry h.selected)
  have carrier := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK)
  have hLeaves := of_eq (ForcingPreorderLeaves.data_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _
    p.raw Gb H U I (p.P 0) N V e) (carry hRow)
  have hB0 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry (.conjL hBase))
  have hBase2 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry (.conjR hBase))
  have terms (i : Fin 3) := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry (hTerms i))
  have hUpdate2 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hUpdate)
  have hDirect2 := of_eq (ForcingGuardOpening.result_rename true Reln _ _ _ _ _ _ _ _ _ _ t) (advance hDirect)
  have hSame : pe.P 0 2 = pe.P 0 1 := congrArg e same
  have hReverse2 : Derives Δ2 (ForcingGuardOpening.result true rev pe.w pe.z pe.f pe.b (pe.P 0 2)
      pe.SNew pe.A (u (v 1)) Reverse ReverseOut) := by rw [hSame]; exact hReverse
  have eReverse := ForcingDensityGuards.rejected_density_orders_agree hZ3 Reln pe.w pe.z pe.f pe.b pe.S
    pe.SNew pe.SNew pe.j (pe.P 0 1) (pe.P 0 1) pe.A pe.A (u (v 1)) (u (v 1))
    Reverse (t Direct) ReverseOut (t DirectOut) hw2 hz2 free selected hBase2 (terms 1) (terms 1)
    hUpdate2 hUpdate2 hReverse hDirect2
  have eLeaf := ForcingDensityGuards.witness_order_from_row hZ3 Reln pe.w pe.z pe.A1 pe.A2 pe.A3 pe.f pe.b
    (pe.Cr 0) pe.R pe.S (pe.Refl 0) (pe.Pre 0) pe.SNew pe.A (u (v 1)) Reverse ReverseOut pe.j pe.raw
    (e ∘ Gb) (e ∘ H) (e ∘ U) (e ∘ I) (pe.P 0) (e ∘ N) (e ∘ V)
    hw2 hz2 one two three free selected terms hB0 hBase2 hLeaves hUpdate2 hReverse2
  have typed {A : Fin m} (ha : Derives Γ (formulaCode p.w A p.z p.b)) :=
    of_eq (formulaCode_rename _ _ _ _ e) (carry ha)
  have root {A B : Fin m} (ha : Derives Γ (implication test p.w p.z p.b A B)) :=
    of_eq (implication_rename test _ _ _ _ _ e) (carry ha)
  have pDirect := ForcingDensityGuards.reflexive_order_root hZ3 Reln pe.w pe.z pe.A1 pe.A2 pe.A3
    pe.f pe.b pe.R pe.S pe.SNew pe.j pe.K (e Carrier) (pe.Pre 0) (pe.Refl 0) (e (U 0)) (e G)
    pe.A (u (v 1)) (e Member) (t Direct) (t DirectOut) pe.raw (pe.P 0)
    hw2 hz2 free selected carrier (terms 1) (.conjL hLeaves)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hRefl)) hUpdate2
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (carry hV))
    (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ u) (from1 hHeadCode))
    (of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ e) (carry hMember))
    hDirect2 (typed hG) (typed hPreT)
    (of_eq (binaryCode_rename 0 _ _ _ _ e) (carry hPreCode)) (root pPre) (root pMember)
  have pH4 := witness_proof_output pe.w pe.z pe.b (e G) (t DirectOut) (e (H 4))
    (eq_symm (eq_trans eLeaf eReverse)) pDirect
  have pCtx := witness_layout_from_proofs hZ3 pe.w pe.z pe.b (e G) pe.Extra (pe.Pre 0) (e ∘ H) pe.layout
    hw2 hz2 (typed hG) (typed hExtra) (typed hPreT) (typed (leaf_type 1)) (typed (leaf_type 2)) (typed (leaf_type 4))
    (of_eq (ForcingProofContext.layoutData_rename _ _ _ _ _ _ _ e) (carry hLayout))
    (root pExtra) (root pPre) (root pM1) (root pM2) pH4
  have pF := force_implication_forward_from_runtime (h.map e hZ3 (fun hp => carry hp)) Dom
    (e nX) (e nY) (e X) (e Y) (e Q) (e Parent) (e Xp) (e F)
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hNX))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hNY))
    (of_eq (p.compiled_rename Reln Dom nX X e) (carry hX))
    (of_eq (p.compiled_rename Reln Dom nY Y e) (carry hY))
    (of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ e) (carry hImp))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hParent))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hXp))
    (root pParent) (root pXp) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hF))
  refine of_eq (SourceAlgebra.rename_comp (out.rename r) s t).symm ?_
  refine of_eq (SourceAlgebra.rename_comp out r u).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ e).symm ?_
  exact ForcingRelationGuardProof.chain hZ3 test pe.w pe.z pe.b (e G) (pe.layout 3) (e F)
    hw2 hz2 (typed hG) (typed (.conjR hG0)) (typed hFT) pCtx pF


/-- The original forcing_sound impE case. Construct the shared runtime
with both substitutions at the given condition and apply the forward
implication there. The reflexive order proof is generated internally. -/
theorem forcing_modus_ponens {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j b Big Cr R Base T Table A1 A2 A3 K Term Carrier Pre Member G
      nX nY nI X Y Q Parent Xp F : Fin m) (raw : Fin 16 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hBig : Derives Γ (successor Big b)) (hCr : Derives Γ (successor Cr z))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (ht : Derives Γ (SyntaxTermSyntax.term w z b Term))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hTable : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j Term Table))
    (hV : Derives Γ (StructuralListFieldSyntax.field w Base K Carrier))
    (hMember : Derives Γ (ForcingMemberGuardOpening.result w Term Carrier Member))
    (hPre : Derives Γ (substituted w R Base z f z b (raw 0) Pre))
    (hG : Derives Γ (formulaCode w G z b))
    (pMember : Derives Γ (implication test w z b G Member))
    (pPre : Derives Γ (implication test w z b G Pre))
    (hNX : Derives Γ (formulaCode w nX a z))
    (hNY : Derives Γ (formulaCode w nY a z))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a nX X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a nY Y))
    (hNI : Derives Γ (formulaCode w nI a z))
    (hSourceImp : Derives Γ (binaryCode 2 w nX nY nI))
    (hI : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a nI Q))
    (hParent : Derives Γ (substituted w T Table a f z b Q Parent))
    (hXp : Derives Γ (substituted w T Table a f z b X Xp))
    (hF : Derives Γ (substituted w T Table a f z b Y F))
    (pParent : Derives Γ (implication test w z b G Parent))
    (pXp : Derives Γ (implication test w z b G Xp)) :
    Derives Γ (implication test w z b G F) := by
  let out := implication test w z b G F
  have hImp := ForcingCodeBinary.binary hZ 2 Reln Dom w z f j a A B C nI Q nX nY X Y hw
    (.conjL (FormulaCodeProperties.guards w nI a z hNI)) hA hB hC hSourceImp hI hX hY
  have hParentT := SyntaxMixedFormulaJudgment.target_type w T Table a f z b Q Parent hParent
  have hXpT := SyntaxMixedFormulaJudgment.target_type w T Table a f z b X Xp hXp
  have hBase := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w R Base z f z b (raw 0) Pre hw hPre)
  have hNames := Derives.conjL (Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w T Table
    a f z b Q Parent hw hParent))
  refine with_coded_binary hZ false w z b Parent Xp hw hParentT hXpT out ?_
  intro l Δ r Extra hZ1 lift hExtraCode hExtra
  let p : WitnessRuntimeArgs l := ⟨r w,r z,r a,r f,r j,r b,r Big,r R,r Base,r T,r Table,r Table,
    r A1,r A2,r A3,r K,r Cr,Extra,r Term,r Term,r ∘ raw⟩
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hTable1 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hTable)
  have ht1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht)
  have hTerms (i : Fin 3) : Derives Δ (SyntaxTermSyntax.term p.w p.z p.b (p.terms i)) :=
    Fin.cases ht1 (fun i => Fin.cases ht1 (fun j => Fin.cases ht1 (fun e => e.elim0) j) i) i
  have hp : WitnessRuntimeInput Δ Reln p := ⟨hw1,hz1,
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA1),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA2),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA3),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hK),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hj),
    of_eq (successor_rename _ _ r) (lift hCr), of_eq (successor_rename _ _ r) (lift hBig),
    of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift (.conjL hBase)),
    of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift (.conjR hBase)),
    of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hNames),
    hTable1,hTable1,hExtra,hTerms,of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ r) (lift hRaw)⟩
  have typed {X : Fin m} (h : Derives Γ (formulaCode w X z b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have pExtra := ForcingProofContext.join hZ1 test (r w) (r z) (r b) (r G) (r Parent) (r Xp) Extra
    hw1 hz1 (typed hG) (typed hParentT) (typed hXpT) hExtraCode
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pParent))
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pXp))
  refine with_witness_runtime hZ1 hp (out.rename r) ?_
  intro l1 Δ1 s Refl Pres U0 P images rows layout hZ2 move eR eQ hRuntime hPreQuery
  let e := s ∘ r
  let pe : DensityFrame l1 := ⟨e w,e z,e a,e f,e j,e b,e Big,e R,e Base,e T,e Table,e Table,
    e A1,e A2,e A3,e K,s Extra,e A,e B,e C,e ∘ raw,images,(fun _ => e Cr),Refl,Pres,U0,P,rows,layout⟩
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have proofInput := DensityInputs.of_runtime (p := pe) hZ2 hRuntime
    (of_eq (successor_rename _ _ e) (carry hA))
    (of_eq (successor_rename _ _ e) (carry hB))
    (of_eq (successor_rename _ _ e) (carry hC))
  have hSame : P 0 2 = P 0 1 := eQ.trans eR.symm
  have hMem : Derives Δ1 (ForcingMemberGuardOpening.result pe.w (P 0 1) (e Carrier) (e Member)) := by
    rw [eR]
    exact of_eq (ForcingMemberGuardOpening.result_rename _ _ _ _ e) (carry hMember)
  have eqPre := SyntaxMixedFormulaOutputInduction.unique hZ2 pe.w pe.R pe.S pe.z pe.f pe.z pe.b
    (pe.raw 0) (e Pre) (Pres 0) proofInput.omega
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hPre)) hPreQuery
  have pPre2 := witness_proof_output pe.w pe.z pe.b (e G) (e Pre) (Pres 0) eqPre
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pPre))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ e).symm ?_
  exact force_mp_at_diagonal_runtime proofInput Dom (e G) (e Carrier) (e Member)
    (e nX) (e nY) (e X) (e Y) (e Q) (e Parent) (e Xp) (e F) hSame
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hG))
    (of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ e) (carry hV)) hMem
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pMember)) hPreQuery pPre2
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hNX))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hNY))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ e) (carry hX))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ e) (carry hY))
    (of_eq (ForcingLogicalCode.binary_rename _ _ _ _ _ _ _ _ _ _ e) (carry hImp))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hParent))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hXp))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hF))
    (of_eq (binaryCode_rename 0 _ _ _ _ s) (move hExtraCode))
    (of_eq (implication_rename test _ _ _ _ _ s) (move pExtra))


private def forcingModusPonensInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j b Big Cr R Base T Table A1 A2 A3 K Term Carrier Pre Member G
      nX nY nI X Y Q Parent Xp F : Fin m) (raw : Fin 16 → Fin m) : Formula m :=
  (omega w).conj
  ((empty z).conj
  ((successor A a).conj
  ((successor B A).conj
  ((successor C B).conj
  ((successor Big b).conj
  ((successor Cr z).conj
  ((SyntaxNumeralSyntax.numeral 1 A1).conj
  ((SyntaxNumeralSyntax.numeral 2 A2).conj
  ((SyntaxNumeralSyntax.numeral 3 A3).conj
  ((SyntaxNumeralSyntax.numeral (k+2) f).conj
  ((SyntaxNumeralSyntax.numeral (k+1) j).conj
  ((SyntaxNumeralSyntax.numeral k K).conj
  ((SyntaxTermSyntax.term w z b Term).conj
  ((ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw).conj
  ((ForcingReflexiveImages.replacement w f z b Base j Term Table).conj
  ((StructuralListFieldSyntax.field w Base K Carrier).conj
  ((ForcingMemberGuardOpening.result w Term Carrier Member).conj
  ((substituted w R Base z f z b (raw 0) Pre).conj
  ((formulaCode w G z b).conj
  ((implication test w z b G Member).conj
  ((implication test w z b G Pre).conj
  ((formulaCode w nX a z).conj
  ((formulaCode w nY a z).conj
  ((ForcingCodeRecursion.compiled Reln Dom w z f j a nX X).conj
  ((ForcingCodeRecursion.compiled Reln Dom w z f j a nY Y).conj
  ((formulaCode w nI a z).conj
  ((binaryCode 2 w nX nY nI).conj
  ((ForcingCodeRecursion.compiled Reln Dom w z f j a nI Q).conj
  ((substituted w T Table a f z b Q Parent).conj
  ((substituted w T Table a f z b X Xp).conj
  ((substituted w T Table a f z b Y F).conj
  ((implication test w z b G Parent).conj
  (implication test w z b G Xp)))))))))))))))))))))))))))))))))

/-- Original forcing modus ponens at one actual condition, with the
reflexivity proof and common runtime generated in ordinary native ZF. -/
theorem forcing_modus_ponens_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j b Big Cr R Base T Table A1 A2 A3 K Term Carrier Pre Member G
      nX nY nI X Y Q Parent Xp F : Fin m) (raw : Fin 16 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((forcingModusPonensInput Reln Dom w z a A B C f j b Big Cr R Base T Table A1 A2 A3 K Term Carrier Pre Member G
    nX nY nI X Y Q Parent Xp F raw).imp
        (implication test w z b G F)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := forcingModusPonensInput Reln Dom w z a A B C f j b Big Cr R Base T Table A1 A2 A3 K Term Carrier Pre Member G
    nX nY nI X Y Q Parent Xp F raw
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  have h15 := Derives.conjR h14
  have h16 := Derives.conjR h15
  have h17 := Derives.conjR h16
  have h18 := Derives.conjR h17
  have h19 := Derives.conjR h18
  have h20 := Derives.conjR h19
  have h21 := Derives.conjR h20
  have h22 := Derives.conjR h21
  have h23 := Derives.conjR h22
  have h24 := Derives.conjR h23
  have h25 := Derives.conjR h24
  have h26 := Derives.conjR h25
  have h27 := Derives.conjR h26
  have h28 := Derives.conjR h27
  have h29 := Derives.conjR h28
  have h30 := Derives.conjR h29
  have h31 := Derives.conjR h30
  have h32 := Derives.conjR h31
  have h33 := Derives.conjR h32
  exact forcing_modus_ponens (ZFContext.add (ZFContext.source_ZF m) Input) Reln Dom
    w z a A B C f j b Big Cr R Base T Table A1 A2 A3 K Term Carrier Pre Member G
    nX nY nI X Y Q Parent Xp F raw
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5)
    (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) (.conjL h11)
    (.conjL h12) (.conjL h13) (.conjL h14) (.conjL h15) (.conjL h16) (.conjL h17)
    (.conjL h18) (.conjL h19) (.conjL h20) (.conjL h21) (.conjL h22) (.conjL h23)
    (.conjL h24) (.conjL h25) (.conjL h26) (.conjL h27) (.conjL h28) (.conjL h29)
    (.conjL h30) (.conjL h31) (.conjL h32) h33

/-- Open the actual guarded universal in the same fresh condition and
free table as the normalized negative. Its two guard queries must agree
with those retained by the negative compiler. -/
private theorem with_guarded_implication_tail {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f b c d t R Old Q Body Parent G W H M O Mem OrderCode Tail Inner RightBody Right RightAtP : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m)
    (hOpening : Derives Γ (ForcingFreshParentOpening.data w z a f A b c d t R Old Q Body Parent images opened))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hH : Derives Γ (formulaCode w H z d))
    (hMem : Derives Γ (substituted w (opened 7) (images 9) A f z d M Mem))
    (hOrd : Derives Γ (substituted w (opened 7) (images 9) A f z d O OrderCode))
    (pWeak : Derives Γ (implication test w z d H W))
    (pMem : Derives Γ (implication test w z d H Mem))
    (pOrd : Derives Γ (implication test w z d H OrderCode))
    (hShell : Derives Γ (ForcingRawModalBody.shell w Right M O Tail Inner RightBody))
    (hRight : Derives Γ (substituted w R Old a f z b Right RightAtP))
    (pRight : Derives Γ (implication test w z b G RightAtP))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Rule : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r (opened 7)) (r (images 9)) (r A) (r f) (r z) (r d) (r Tail) Rule) →
      Derives Δ (implication test (r w) (r z) (r d) (r H) Rule) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  have hi := Derives.conjL hOpening
  have hw := Derives.conjL hi
  have hImages := Derives.conjL (.conjR hOpening)
  have hPrefix := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpening)))))))
  have hRightInput : Derives Γ (ForcingFreshParentOpening.input w z a f A b c d t R Old Right RightBody RightAtP) := by
    refine .conjI hw (.conjI (.conjL (.conjR hi)) ?_)
    have hi := Derives.conjR (.conjR hi)
    refine .conjI (.conjL hi) (.conjI (.conjL (.conjR hi)) ?_)
    have hi := Derives.conjR (.conjR hi)
    exact .conjI (.conjL hi) (.conjI (.conjL (.conjR hi))
      (.conjI (.conjL (.conjR (.conjR hi))) (.conjI (.conjL hShell) hRight)))
  have hOpen := ForcingFreshParentOpening.produce_at_images hZ w z a f A b c d t R Old Right RightBody RightAtP
    images hRightInput hImages
  refine eliminate_objects hZ 9 (fun r v => ForcingFreshParentOpening.data (r w) (r z) (r a) (r f) (r A)
    (r b) (r c) (r d) (r t) (r R) (r Old) (r Right) (r RightBody) (r RightAtP) (r ∘ images) v) hOpen out ?_
  intro l Δ r v hZ1 lift hv
  have hs := Derives.conjL hv
  have hw1 := Derives.conjL hs
  have hWeak1 := of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ r) (lift hWeak)
  have pOpen := ForcingOldParentInstance.from_opened hZ1 test (r w) (r z) (r a) (r f) (r A)
    (r b) (r c) (r d) (r t) (r R) (r Old) (r Right) (r RightBody) (r RightAtP)
    (r G) (r W) (r ∘ images) v hv hWeak1
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pRight))
  have hBound := Derives.conjL (SyntaxMixedImageCodePairs.term_lists (r w) (r (images 6)) (r (images 7))
    (r a) (r f) (r z) (r d) (r (images 8)) (r (images 9))
    (.conjR (.conjR (.conjR (.conjR (.conjL (.conjR hv)))))))
  have hTermNat := SyntaxTerms.range hZ1 (r w) (r z) (r d) (r t) hw1
    (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hs)))))))
  have hRest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hv))))))
  have ePrefix := StructuralConsUnique.unique hZ1 (r w) (r t) (r (images 8)) (v 7) (r (opened 7))
    hw1 hTermNat (.conjL (.conjL (.conjR (.conjR hBound)))) (.conjL hRest)
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hPrefix))
  have hRaw := SyntaxMixedFormulaJudgmentSubst.subst_r (r w) (v 7) (r (images 9)) (r A) (r f)
    (r z) (r d) (r RightBody) (v 8) (r (opened 7)) ePrefix (.conjL (.conjR hRest))
  have hShell1 := of_eq (ForcingRawModalBody.shell_rename _ _ _ _ _ _ _ r) (lift hShell)
  have hNested := ForcingRawModalBody.from_query hZ1 (r w) (r (opened 7)) (r (images 9)) (r A) (r f)
    (r z) (r d) (r M) (r O) (r Tail) (r Inner) (r RightBody) (v 8)
    hw1 (.conjL (.conjR hShell1)) (.conjR (.conjR hShell1)) hRaw
  refine eliminate_objects hZ1 4 (fun s x => ForcingRawModalBody.data (s (r w)) (s (r (opened 7)))
    (s (r (images 9))) (s (r A)) (s (r f)) (s (r z)) (s (r d)) (s (r M)) (s (r O))
    (s (r Tail)) (s (r Inner)) (s (v 8)) x) hNested (out.rename r) ?_
  intro l' Δ' s x hZ2 move hx
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ' (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ e) (carry hw)
  have hz2 := of_eq (empty_rename _ e) (carry (Derives.conjL (.conjR hi)))
  have hH2 := of_eq (formulaCode_rename _ _ _ _ e) (carry hH)
  have hLeft := Derives.conjL hx
  have hRight := Derives.conjR hx
  have hMem2 := Derives.conjL (.conjR hLeft)
  have hOrd2 := Derives.conjL (.conjR hRight)
  have hTail := Derives.conjR (.conjR hRight)
  have eMem := SyntaxMixedFormulaOutputInduction.unique hZ2 (e w) (e (opened 7)) (e (images 9)) (e A)
    (e f) (e z) (e d) (e M) (e Mem) (x 1) hw2
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hMem)) hMem2
  have eOrd := SyntaxMixedFormulaOutputInduction.unique hZ2 (e w) (e (opened 7)) (e (images 9)) (e A)
    (e f) (e z) (e d) (e O) (e OrderCode) (x 2) hw2
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hOrd)) hOrd2
  have typed {F Y : Fin l'} (h : Derives Δ' (substituted (e w) (e (opened 7)) (e (images 9))
      (e A) (e f) (e z) (e d) F Y)) :=
    SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ h
  have hW2 := SyntaxWeakenFreeOutput.target_type (e w) (e z) (e b) (e d) (e G) (e W)
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (carry hWeak))
  have hRaw2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hRaw)
  have pBody := ForcingRelationGuardProof.chain hZ2 test (e w) (e z) (e d) (e H) (e W) (s (v 8))
    hw2 hz2 hH2 hW2 (typed hRaw2)
    (of_eq (implication_rename test _ _ _ _ _ e) (carry pWeak))
    (of_eq (implication_rename test _ _ _ _ _ s) (move pOpen))
  have pInner := ForcingDensityGuards.apply_under_background hZ2 (e w) (e z) (e d) (e H) (x 1) (x 0)
    (s (v 8)) hw2 hz2 hH2 (typed hMem2) (typed (.conjR (.conjR hLeft))) (.conjL hLeft)
    (witness_proof_output (e w) (e z) (e d) (e H) (e Mem) (x 1) eMem
      (of_eq (implication_rename test _ _ _ _ _ e) (carry pMem))) pBody
  have pTail := ForcingDensityGuards.apply_under_background hZ2 (e w) (e z) (e d) (e H) (x 2) (x 3)
    (x 0) hw2 hz2 hH2 (typed hOrd2) (typed hTail) (.conjL hRight)
    (witness_proof_output (e w) (e z) (e d) (e H) (e OrderCode) (x 2) eOrd
      (of_eq (implication_rename test _ _ _ _ _ e) (carry pOrd))) pInner
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (use e (x 3) hZ2 carry hTail pTail)

/-- The children of the opened implication are the actual queries of the
original children in the selected-condition table. -/
private theorem selected_implication_code {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A f d L D Current Base j t p S X Y Rx Ry Tail Xq Yq Rule : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ht : Derives Γ (SyntaxTermSyntax.term w z d t))
    (hPrefix : Derives Γ (StructuralListSyntax.consCode w t L D))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j p Current))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j t S))
    (hRx : Derives Γ (ForcingConditionRebind.compiled w a f A j X Rx))
    (hRy : Derives Γ (ForcingConditionRebind.compiled w a f A j Y Ry))
    (hTail : Derives Γ (binaryCode 2 w Rx Ry Tail))
    (hRule : Derives Γ (substituted w D Current A f z d Tail Rule))
    (hXq : Derives Γ (substituted w L S a f z d X Xq))
    (hYq : Derives Γ (substituted w L S a f z d Y Yq)) :
    Derives Γ (binaryCode 2 w Xq Yq Rule) := by
  have he := ForcingFormulaDiagram.binary_output hZ 2 w D Current A f z d Tail Rx Ry Rule hw hTail hRule
  refine eliminate_objects hZ 2 (fun r x =>
    ForcingFormulaDiagram.binaryData 2 (r w) (r D) (r Current) (r A) (r f) (r z) (r d)
      (r Rx) (r Ry) (r Rule) (x 0) (x 1)) he (binaryCode 2 w Xq Yq Rule) ?_
  intro l Δ r x hZ1 lift hx
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have ht1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht)
  have hPrefix1 := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hPrefix)
  have hCurrent1 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hCurrent)
  have hSelected1 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected)
  have same_output (C Cb Cq Copen : Fin l)
      (hRebind : Derives Δ (ForcingConditionRebind.compiled (r w) (r a) (r f) (r A) (r j) C Cb))
      (hOpened : Derives Δ (substituted (r w) (r D) (r Current) (r A) (r f) (r z) (r d) Cb Copen))
      (hQuery : Derives Δ (substituted (r w) (r L) (r S) (r a) (r f) (r z) (r d) C Cq)) :
      Derives Δ (.equal Copen Cq) := by
    have hInputs := SyntaxMixedFormulaOutput.input_of_substituted hZ1 (r w) (r L) (r S)
      (r a) (r f) (r z) (r d) C Cq hw1 hQuery
    have hActual := ForcingRawNegTail.query_after_selected_replacement hZ1 (r w) (r z) (r a) (r A) (r f)
      (r d) (r L) (r D) (r Current) (r Base) (r j) (r t) (r p) (r S) C Cb Copen
      hw1 hz1 ht1 hPrefix1 hCurrent1 hSelected1 (.conjL hInputs) hRebind hOpened (.conjR hInputs)
    exact SyntaxMixedFormulaOutputInduction.unique hZ1 (r w) (r L) (r S) (r a) (r f) (r z) (r d)
      C Copen Cq hw1 hActual hQuery
  have eX := same_output (r X) (r Rx) (r Xq) (x 0)
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRx)) (.conjL (.conjR hx))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hXq))
  have eY := same_output (r Y) (r Ry) (r Yq) (x 1)
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRy)) (.conjR (.conjR hx))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hYq))
  exact of_eq (binaryCode_rename _ _ _ _ _ r).symm
    (SyntaxRenameLogicalSubst.binary_y 2 (r w) (r Xq) (x 1) (r Rule) (r Yq) eY
      (SyntaxRenameLogicalSubst.binary_x 2 (r w) (x 0) (x 1) (r Rule) (r Xq) eX (.conjL hx)))

private theorem rename_opening_conjunction {m l} (xs : List (Formula m)) (tail : Formula m) (r : Fin m → Fin l) :
    (xs.foldr Formula.conj tail).rename r = (xs.map (fun F => F.rename r)).foldr Formula.conj (tail.rename r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, Formula.rename, ih]

private theorem replace_opening_tail {m} {Γ : Context m} (xs : List (Formula m)) {tail next : Formula m}
    (h : Derives Γ (xs.foldr Formula.conj tail)) (f : Derives Γ tail → Derives Γ next) :
    Derives Γ (xs.foldr Formula.conj next) := by
  induction xs with
  | nil => exact f h
  | cons x xs ih => exact .conjI (.conjL h) (ih (.conjR h))

private theorem replay_reverse_opening_under {k m l} {Γ : Context m} {Δ : Context l}
    (hZ1 : ZFContext.Evidence Δ) (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m)
    (hInput : Derives Γ ((reverseImplicationOpeningPrefix Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3
      Bd Refl Pre X Y Neg And Q Parent G W H0 H1 Xq Yq Nq raw Gb H layout U I P N V images opened cv sv point).foldr
      Formula.conj (implication test w z d H1 (layout 3))))
    (r : Fin m → Fin l) (Rule : Fin l)
    (lift : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r))
    (hRule : Derives Δ (binaryCode 2 (r w) (r Xq) (r Yq) Rule))
    (pRule : Derives Δ (implication test (r w) (r z) (r d) (r H1) Rule)) :
    Derives Δ ((implication test w z b G Parent).rename r) := by
  let xs := reverseImplicationOpeningPrefix Reln (r w) (r z) (r a) (r A) (r f) (r b) (r c) (r d) (r j)
    (r R) (r Old) (r p) (r Base) (r S) (r K) (r Extra) (r A1) (r A2) (r A3) (r Bd) (r Refl) (r Pre)
    (r X) (r Y) (r Neg) (r And) (r Q) (r Parent) (r G) (r W) (r H0) (r H1) (r Xq) (r Yq) (r Nq)
    (r ∘ raw) (r ∘ Gb) (r ∘ H) (r ∘ layout) (r ∘ U) (r ∘ I) (r ∘ P) (r ∘ N) (r ∘ V)
    (r ∘ images) (r ∘ opened) (r ∘ cv) (r ∘ sv) (r ∘ point)
  have hInput1 : Derives Δ (xs.foldr Formula.conj (implication test (r w) (r z) (r d) (r H1) (r (layout 3)))) :=
    of_eq (by simp only [rename_opening_conjunction, xs, reverseImplicationOpeningPrefix, List.map_cons,
      List.map_nil, ForcingRawModalBody.negativeRecord_rename, ForcingRawModalBody.data_rename,
      binaryCode_rename, ForcingNegCode.compiled_rename, SyntaxWeakenFreeSyntax.weakened_rename,
      FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map, SyntaxNumeralSyntax.numeral_rename,
      SyntaxMixedImageCodeSyntax.termList_rename, ForcingReflexiveImages.replacement_rename,
      ForcingPreorderLeaves.data_rename, substituted_rename, formulaCode_rename,
      ForcingProofContext.layoutData_rename, implication_rename]; rfl) (lift hInput)
  have hActual := replace_opening_tail xs hInput1 (fun pGlobal => Derives.conjI hRule (.conjI pGlobal pRule))
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (force_implication_reverse_from_opening hZ1 Reln (r w) (r z) (r a) (r A) (r f) (r b) (r c) (r d) (r j)
      (r R) (r Old) (r p) (r Base) (r S) (r K) (r Extra) (r A1) (r A2) (r A3) (r Bd) (r Refl) (r Pre)
      (r X) (r Y) (r Neg) (r And) (r Q) (r Parent) (r G) (r W) (r H0) (r H1) (r Xq) (r Yq) (r Nq) Rule
      (r ∘ raw) (r ∘ Gb) (r ∘ H) (r ∘ layout) (r ∘ U) (r ∘ I) (r ∘ P) (r ∘ N) (r ∘ V)
      (r ∘ images) (r ∘ opened) (r ∘ cv) (r ∘ sv) (r ∘ point) hActual)

/-- Replay the reverse direction of the original forceFormula_imp. The old
universal Root produces the local implication at the exact opening, whose
children are the actual selected-condition queries of X and Y. -/
theorem force_implication_reverse_from_guarded_universal {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rx Ry Tail Inner RightBody Right RightAtP : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m)
    (hInput : Derives Γ ((reverseImplicationOpeningPrefix Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3
      Bd Refl Pre X Y Neg And Q Parent G W H0 H1 Xq Yq Nq raw Gb H layout U I P N V images opened cv sv point).foldr
      Formula.conj (implication test w z d H1 (layout 3))))
    (hRx : Derives Γ (ForcingConditionRebind.compiled w a f A j X Rx))
    (hRy : Derives Γ (ForcingConditionRebind.compiled w a f A j Y Ry))
    (hTail : Derives Γ (binaryCode 2 w Rx Ry Tail))
    (hShell : Derives Γ (ForcingRawModalBody.shell w Right (cv 3) (cv 4) Tail Inner RightBody))
    (hRight : Derives Γ (substituted w R Old a f z b Right RightAtP))
    (pRight : Derives Γ (implication test w z b G RightAtP)) :
    Derives Γ (implication test w z b G Parent) := by
  have hOpening := Derives.conjL (Derives.conjL hInput)
  have hi := Derives.conjL hOpening
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi))))))
  have hPrefix := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpening)))))))
  have args := Derives.conjR hInput
  have hNested := Derives.conjL args
  have hMem := Derives.conjL (.conjR (Derives.conjL hNested))
  have hOrder := Derives.conjL (.conjR (Derives.conjR hNested))
  have args := Derives.conjR (.conjR (.conjR args))
  have hWeak := Derives.conjL args
  have args := Derives.conjR args
  have hAnd0 := Derives.conjL args
  have args := Derives.conjR args
  have hAnd1 := Derives.conjL args
  have args := Derives.conjR (.conjR (.conjR (.conjR (.conjR args))))
  have hOld := Derives.conjL args
  have args := Derives.conjR args
  have hSelected := Derives.conjL args
  have args := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR args))))))
  have hXq := Derives.conjL args
  have hYq := Derives.conjL (.conjR args)
  have hW := SyntaxWeakenFreeOutput.target_type w z b d G W hWeak
  have hM := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hMem
  have hO := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hOrder
  have hH0 := Derives.conjR hAnd0
  have hH1 := Derives.conjR hAnd1
  have pH0 := ForcingRelationGuardProof.project hZ test false w z d H0 (point 2) H1 hw hz hH0 hO hH1 (.conjL hAnd1)
  have pO := ForcingRelationGuardProof.project hZ test true w z d H0 (point 2) H1 hw hz hH0 hO hH1 (.conjL hAnd1)
  have p0W := ForcingRelationGuardProof.project hZ test false w z d W (point 1) H0 hw hz hW hM hH0 (.conjL hAnd0)
  have p0M := ForcingRelationGuardProof.project hZ test true w z d W (point 1) H0 hw hz hW hM hH0 (.conjL hAnd0)
  have pW := ForcingRelationGuardProof.chain hZ test w z d H1 H0 W hw hz hH1 hH0 hW pH0 p0W
  have pM := ForcingRelationGuardProof.chain hZ test w z d H1 H0 (point 1) hw hz hH1 hH0 hM pH0 p0M
  let out := implication test w z b G Parent
  refine with_guarded_implication_tail hZ w z a A f b c d (P 1) R Old Q (sv 3) Parent G W H1
    (cv 3) (cv 4) (point 1) (point 2) Tail Inner RightBody Right RightAtP images opened
    hOpening hWeak hH1 hMem hOrder pW pM pO hShell hRight pRight out ?_
  intro l Δ r Rule hZ1 lift hRuleQuery pRule
  have hRule := selected_implication_code hZ1 (r w) (r z) (r a) (r A) (r f) (r d)
    (r (images 8)) (r (opened 7)) (r (images 9)) (r Base) (r j) (r (P 1)) (r p) (r S)
    (r X) (r Y) (r Rx) (r Ry) (r Tail) (r Xq) (r Yq) Rule
    (of_eq (omega_rename _ r) (lift hw)) (of_eq (empty_rename _ r) (lift hz))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht))
    (of_eq (StructuralListSyntax.consCode_rename _ _ _ _ r) (lift hPrefix))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hOld))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRx))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRy))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hTail)) hRuleQuery
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hXq))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hYq))
  exact replay_reverse_opening_under hZ1 Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3
    Bd Refl Pre X Y Neg And Q Parent G W H0 H1 Xq Yq Nq raw Gb H layout U I P N V images opened cv sv point
    hInput r Rule lift hRule pRule

private def guardedReverseImplicationInput {k m} (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rx Ry Tail Inner RightBody Right RightAtP : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) : Formula m :=
  ((reverseImplicationOpeningPrefix Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3
    Bd Refl Pre X Y Neg And Q Parent G W H0 H1 Xq Yq Nq raw Gb H layout U I P N V images opened cv sv point).foldr
    Formula.conj (implication test w z d H1 (layout 3))).conj
  ((ForcingConditionRebind.compiled w a f A j X Rx).conj
  ((ForcingConditionRebind.compiled w a f A j Y Ry).conj
  ((binaryCode 2 w Rx Ry Tail).conj
  ((ForcingRawModalBody.shell w Right (cv 3) (cv 4) Tail Inner RightBody).conj
  ((substituted w R Old a f z b Right RightAtP).conj (implication test w z b G RightAtP))))))

/-- Native ZF certificate for the reverse implication with the pointwise
implication obtained from the actual guarded universal in the old scope. -/
theorem force_implication_reverse_universal_kernel_certificate {k m} (Reln : Formula (k+2))
    (w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre
      X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rx Ry Tail Inner RightBody Right RightAtP : Fin m)
    (raw : Fin 16 → Fin m) (Gb : Fin 5 → Fin m) (H layout : Fin 6 → Fin m)
    (U I P : Fin 3 → Fin m) (N : Fin 5 → Fin m) (V : Fin 3 → Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((guardedReverseImplicationInput Reln w z a A f b c d j R Old p Base S K Extra
        A1 A2 A3 Bd Refl Pre X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rx Ry Tail Inner RightBody Right RightAtP
        raw Gb H layout U I P N V images opened cv sv point).imp
          (implication test w z b G Parent)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Input := guardedReverseImplicationInput Reln w z a A f b c d j R Old p Base S K Extra
    A1 A2 A3 Bd Refl Pre X Y Neg And Q Parent G W H0 H1 Xq Yq Nq Rx Ry Tail Inner RightBody Right RightAtP
    raw Gb H layout U I P N V images opened cv sv point
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have hInput : Derives Γ Input := .hyp (Or.inl rfl)
  have h := Derives.conjR hInput
  have h1 := Derives.conjR h
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  exact force_implication_reverse_from_guarded_universal (ZFContext.add (ZFContext.source_ZF m) Input)
    Reln w z a A f b c d j R Old p Base S K Extra A1 A2 A3 Bd Refl Pre X Y Neg And Q Parent G W H0 H1
    Xq Yq Nq Rx Ry Tail Inner RightBody Right RightAtP raw Gb H layout U I P N V images opened cv sv point
    (.conjL hInput) (.conjL h) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjR h4)

/-- The selected witness is the middle condition of the existing witness
runtime. Its comparison with the parent is the literal order guard of the
fresh negative opening. -/
private def implicationIntroOpeningPrefix {k m} (Reln : Formula (k+2)) (p : DensityFrame m)
    (b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) :
    List (Formula m) :=
  let row : Fin 24 → Fin m := fun i => p.rows (i.castAdd 24)
  reverseImplicationOpeningPrefix Reln p.w p.z p.a p.A p.f b (p.Cr 0) p.b p.j R Old ParentCondition
    p.S p.SNew p.K p.Extra p.A1 p.A2 p.A3 p.R (p.Refl 0) (p.Pre 0) X Y Neg And Q Parent G p.Extra H0 H1 Xq Yq Nq
    p.raw (ForcingMemberRows.backgroundFields row) (ForcingMemberRows.leafFields row) p.layout
    (ForcingMemberRows.nativeFields (p.U0 0) row) (ForcingMemberRows.proofFields row) (p.P 0)
    (ForcingMemberRows.tailFields row) (ForcingMemberRows.prefixFields row) images opened cv sv point

private def ReverseOpeningContinuation {k m} (Γ : Context m) (Reln : Formula (k+2))
    (w z a A f b j R Old X Y Neg And Q Parent G A1 A2 A3 K : Fin m)
    (raw : Fin 16 → Fin m) (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m) (out : Formula m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l)
    (d Next Bd Base Selected W Condition H0 H1 Xq Yq Nq : Fin l)
    (images runtimeImages : Fin 10 → Fin l) (opened : Fin 9 → Fin l) (point : Fin 4 → Fin l)
    (Cr Refl Pre U0 : Fin 2 → Fin l) (P : Fin 2 → Fin 3 → Fin l)
    (rows : Fin 48 → Fin l) (layout : Fin 6 → Fin l),
    ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
    let frame : DensityFrame l := ⟨r w,r z,r a,r f,r j,d,Next,Bd,Base,images 8,images 9,Selected,
      r A1,r A2,r A3,r K,W,r A,r A,r A,r ∘ raw,runtimeImages,Cr,Refl,Pre,U0,P,rows,layout⟩
    Derives Δ (frame.runtime Reln) →
    Derives Δ ((implicationIntroOpeningPrefix Reln frame (r b) (r R) (r Old) Condition
      (r X) (r Y) (r Neg) (r And) (r Q) (r Parent) (r G) H0 H1 Xq Yq Nq
      images opened (r ∘ cv) (r ∘ sv) point).foldr Formula.conj
      (implication test (r w) (r z) d H1 (layout 3))) →
    Derives Δ (out.rename r)

private theorem with_reverse_selected_preorder {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f j d c Base Bd L Current Selected p t K A1 A2 A3 W H PriorPre Head
      MemberP MemberT OrderT MemberPAt MemberTAt OrderTAt : Fin m)
    (raw : Fin 16 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hc : Derives Γ (successor c z))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hBd : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z d Bd))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w a z d L))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j p Current))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j t Selected))
    (hp : Derives Γ (SyntaxTermSyntax.term w z d p))
    (ht : Derives Γ (SyntaxTermSyntax.term w z d t))
    (hHead : Derives Γ (SyntaxTermSyntax.term w A f Head))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hW : Derives Γ (formulaCode w W z d))
    (hH : Derives Γ (formulaCode w H z d))
    (hPre : Derives Γ (substituted w Bd Base z f z d (raw 0) PriorPre))
    (hMemP : Derives Γ (ForcingGuardOpening.result false Reln w z f d p Current A Head MemberP MemberPAt))
    (hMemT : Derives Γ (ForcingGuardOpening.result false Reln w z f d t Current A Head MemberT MemberTAt))
    (hOrder : Derives Γ (ForcingGuardOpening.result true Reln w z f d t Current A Head OrderT OrderTAt))
    (pW : Derives Γ (implication test w z d H W))
    (pPre : Derives Γ (implication test w z d H PriorPre))
    (pMemP : Derives Γ (implication test w z d H MemberPAt))
    (pMemT : Derives Γ (implication test w z d H MemberTAt))
    (pOrder : Derives Γ (implication test w z d H OrderTAt))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Next : Fin l)
      (Refl Pre U0 : Fin 2 → Fin l) (P : Fin 2 → Fin 3 → Fin l)
      (images : Fin 10 → Fin l) (rows : Fin 48 → Fin l) (layout : Fin 6 → Fin l),
      ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) → P 0 1 = r t →
      Derives Δ (ForcingRawModalBody.globalModalInput test Reln (r w) (r z) (r a) (r f) (r j)
        (r d) Next (r Bd) (r Base) (r L) (r Current) (r Selected) (r A1) (r A2) (r A3) (r K)
        (r W) (r ∘ raw) images (fun _ => r c) Refl Pre U0 P rows layout) →
      Derives Δ (substituted (r w) (r Bd) (r Base) (r z) (r f) (r z) (r d) (r (raw 0)) (Pre 0)) →
      Derives Δ (implication test (r w) (r z) (r d) (r H) (layout 3)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let reverse := ForcingExistGuardsCode.reverseOrder Reln
  have hSelectedType := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hSelected
  refine with_direct_witness_guard hZ true reverse w z A f d Head p Selected hw hf hHead hp
    hSelectedType out ?_
  intro l Δ r Reverse OrderAt hZ1 lift hReverse
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hf1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf)
  have hj1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hj)
  have hBase1 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hBase)
  have ht1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht)
  have hp1 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hp)
  have hCurrent1 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hCurrent)
  have hSelected1 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected)
  have hOrder1 := of_eq (ForcingGuardOpening.result_rename true Reln _ _ _ _ _ _ _ _ _ _ r) (lift hOrder)
  have orderEq := ForcingDensityGuards.rejected_density_orders_agree hZ1 Reln (r w) (r z) (r f) (r d)
    (r Base) (r Current) (r Selected) (r j) (r t) (r p) (r A) (r A) (r Head) (r Head) Reverse
    (r OrderT) OrderAt (r OrderTAt) hw1 hz1 hf1 hj1 hBase1 ht1 hp1 hCurrent1 hSelected1 hReverse hOrder1
  have pOrder1 := witness_proof_output (r w) (r z) (r d) (r H) (r OrderTAt) OrderAt (eq_symm orderEq)
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pOrder))
  have hW1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hW)
  have hd := Derives.conjR (.conjR (FormulaCodeProperties.guards _ _ _ _ hW1))
  refine InternalProofTemplates.eliminate_successor hZ1 (r w) (r d) hw1 hd (out.rename r) ?_
  intro l1 Δ1 s Next hZ2 move hNext
  let e := s ∘ r
  have carry {F : Formula m} (hp : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hp))
  have type {F : Fin m} (h : Derives Γ (formulaCode w F z d)) :=
    of_eq (formulaCode_rename _ _ _ _ e) (carry h)
  have root {F : Fin m} (h : Derives Γ (implication test w z d H F)) :=
    of_eq (implication_rename test _ _ _ _ _ e) (carry h)
  let members (Code At : Fin m) : Fin 4 → Fin l1 :=
    Fin.cases (e A) (Fin.cases (e Head) (SyntaxAtomSyntax.two (e Code) (e At)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_witness_preorder hZ2 Reln (e w) (e z) (e a) (e f) (e j) (e d) Next (e Bd) (e Base) (e L)
    (e Current) (e Selected) (e A1) (e A2) (e A3) (e K) (e c) (e W) (e p) (e t)
    (e A) (e Head) (s Reverse) (s OrderAt) (e Current) (e p) (e ∘ raw) (e H) (e PriorPre)
    (members MemberP MemberPAt) (members MemberT MemberTAt)
    (of_eq (omega_rename _ e) (carry hw)) (of_eq (empty_rename _ e) (carry hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (carry hj))
    (of_eq (successor_rename _ _ e) (carry hc)) hNext
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hBd))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hBase))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hL))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hCurrent))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hSelected))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ e) (carry hCurrent))
    (type hW) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry hp))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry ht))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ e) (carry hRaw))
    (of_eq (ForcingGuardOpening.result_rename true reverse _ _ _ _ _ _ _ _ _ _ s) (move hReverse)) (type hH)
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hPre))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ e) (carry hMemP))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ e) (carry hMemT))
    (root pW) (root pPre) (root pMemP) (root pMemT)
    (of_eq (implication_rename test _ _ _ _ _ s) (move pOrder1)) (out.rename e) ?_
  intro l2 Δ2 u Refl Pre U0 P images rows layout hZ3 finish er _ hRuntime hPreQuery _ pGlobal
  let R := u ∘ e
  have lift2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename R) :=
    of_eq (SourceAlgebra.rename_comp F e u) (finish (carry h))
  exact of_eq (SourceAlgebra.rename_comp out e u).symm
    (use R (u Next) Refl Pre U0 P images rows layout hZ3 lift2 er hRuntime hPreQuery pGlobal)

private theorem with_reverse_selected_queries {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f z d L S X Y Neg : Fin m) (hw : Derives Γ (omega w))
    (hTables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z d L S))
    (hX : Derives Γ (formulaCode w X a f)) (hY : Derives Γ (formulaCode w Y a f))
    (hNeg : Derives Γ (formulaCode w Neg a f)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Xq Yq Nq : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (substituted (r w) (r L) (r S) (r a) (r f) (r z) (r d) (r X) Xq) →
      Derives Δ (substituted (r w) (r L) (r S) (r a) (r f) (r z) (r d) (r Y) Yq) →
      Derives Δ (substituted (r w) (r L) (r S) (r a) (r f) (r z) (r d) (r Neg) Nq) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have query (F : Fin m) (h : Derives Γ (formulaCode w F a f)) :=
    SyntaxMixedFormulaOutputInduction.actual_exists hZ w L S a f z d F hw (.conjI h hTables)
  let instanceData {l} (r : Fin m → Fin l) (F : Fin m) (Q : Fin l) :=
    substituted (r w) (r L) (r S) (r a) (r f) (r z) (r d) (r F) Q
  refine eliminate_objects hZ 1 (fun r x => instanceData r X (x 0)) (query X hX) out ?_
  intro l Δ r x hZ1 lift hx
  refine eliminate_objects hZ1 1 (fun s y => instanceData (s ∘ r) Y (y 0))
    (of_eq (SyntaxMixedFormulaOutputSyntax.existsOutput_rename _ _ _ _ _ _ _ _ r) (lift (query Y hY)))
    (out.rename r) ?_
  intro l1 Δ1 s y hZ2 move hy
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun u n => instanceData (u ∘ e) Neg (n 0))
    (of_eq (SyntaxMixedFormulaOutputSyntax.existsOutput_rename _ _ _ _ _ _ _ _ e) (carry (query Neg hNeg)))
    (out.rename e) ?_
  intro l2 Δ2 u n hZ3 finish hn
  have lift2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename (u ∘ e)) :=
    of_eq (SourceAlgebra.rename_comp F e u) (finish (carry h))
  have hx2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ (u ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s u) (finish (move hx)))
  have hy2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish hy)
  exact of_eq (SourceAlgebra.rename_comp out e u).symm
    (use (u ∘ e) (u (s (x 0))) (u (y 0)) (n 0) hZ3 lift2 hx2 hy2 hn)

private theorem with_reverse_opening_at_selected {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f b c d j R Old p t Base Selected K A1 A2 A3 Bd PriorPre
      X Y Neg And Q Parent G W MemberP MemberPAt : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m)
    (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m)
    (hRecord : Derives Γ (ForcingRawModalBody.negativeRecord Reln w z a f A b c d t R Old j And Q
      (sv 3) Parent images opened cv sv))
    (hGuards : Derives Γ (ForcingRawModalBody.guardData Reln w (opened 7) (images 9) A f z d t
      (cv 1) (cv 3) (cv 4) (sv 1) (sv 2) (opened 8) point))
    (hAnd : Derives Γ (binaryCode 0 w X Neg And))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y Neg))
    (hX : Derives Γ (formulaCode w X a f)) (hY : Derives Γ (formulaCode w Y a f))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hBd : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z d Bd))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j p (images 9)))
    (hSelected : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j t Selected))
    (hp : Derives Γ (SyntaxTermSyntax.term w z d p))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hPre : Derives Γ (substituted w Bd Base z f z d (raw 0) PriorPre))
    (hMemP : Derives Γ (ForcingGuardOpening.result false Reln w z f d p (images 9) A (cv 1) MemberP MemberPAt))
    (pPre : Derives Γ (implication test w z d W PriorPre))
    (pMemP : Derives Γ (implication test w z d W MemberPAt))
    (out : Formula m)
    (use : ReverseOpeningContinuation Γ Reln w z a A f b j R Old X Y Neg And Q Parent G A1 A2 A3 K
      raw cv sv out) : Derives Γ out := by
  have hOpen := Derives.conjL hRecord
  have hi := Derives.conjL hOpen
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have hc := Derives.conjL (.conjR (.conjR (.conjR hi)))
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi))))))
  have hHead := Derives.conjR (.conjR (.conjL (.conjL (.conjR hRecord))))
  have hImages := Derives.conjL (.conjR hOpen)
  have hL := Derives.conjL (SyntaxMixedImageCodePairs.term_lists w (images 6) (images 7) a f z d
    (images 8) (images 9) (.conjR (.conjR (.conjR (.conjR hImages)))))
  have hMem := Derives.conjL (.conjR hGuards)
  have hOrder := Derives.conjR (.conjR hGuards)
  have hW := SyntaxWeakenFreeOutput.target_type w z b d G W hWeak
  have hM := SyntaxMixedFormulaJudgment.target_type w (opened 7) (images 9) A f z d (cv 3) (point 1)
    (.conjL (.conjR (.conjL (.conjL hGuards))))
  have hO := SyntaxMixedFormulaJudgment.target_type w (opened 7) (images 9) A f z d (cv 4) (point 2)
    (.conjL (.conjR (.conjR (.conjL hGuards))))
  have hPreT := SyntaxMixedFormulaJudgment.target_type w Bd Base z f z d (raw 0) PriorPre hPre
  have hMemPT : Derives Γ (formulaCode w MemberPAt z d) := by
    refine eliminate_objects hZ 4 (fun r x => ForcingGuardOpening.data false Reln
      (r w) (r z) (r f) (r d) (r p) (r (images 9)) (r A) (r (cv 1)) (r MemberP) (r MemberPAt) x)
      hMemP (formulaCode w MemberPAt z d) ?_
    intro l Δ r x hZ1 lift hx
    let E := (SyntaxForestSyntax.forest 1 (r w).castSucc (fun _ => (r p).castSucc) (Fin.last l)).conj
      (substituted (r w).castSucc (Fin.last l) (r (images 9)).castSucc (x 0).castSucc
        (r f).castSucc (r z).castSucc (r d).castSucc (x 1).castSucc (r MemberPAt).castSucc)
    apply Derives.exE (p := E) (.conjR hx)
    have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _
      (.conjR (Derives.hyp (Or.inl rfl) : Derives (Context.add E (Context.image Formula.raise Δ)) E))
    simpa only [Formula.raise, formulaCode_rename] using hType
  refine with_outer_guard_context hZ w z d W (point 1) (point 2) hw hW hM hO out ?_
  intro l Δ r H0 H1 hZ1 lift hAnd0 hAnd1
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have typed {F : Fin m} (h : Derives Γ (formulaCode w F z d)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift h)
  have hH0 := Derives.conjR hAnd0
  have hH1 := Derives.conjR hAnd1
  have pH0 := ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r d) H0 (r (point 2)) H1
    hw1 hz1 hH0 (typed hO) hH1 (.conjL hAnd1)
  have pO := ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r d) H0 (r (point 2)) H1
    hw1 hz1 hH0 (typed hO) hH1 (.conjL hAnd1)
  have pW := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H1 H0 (r W)
    hw1 hz1 hH1 hH0 (typed hW) pH0
    (ForcingRelationGuardProof.project hZ1 test false (r w) (r z) (r d) (r W) (r (point 1)) H0
      hw1 hz1 (typed hW) (typed hM) hH0 (.conjL hAnd0))
  have pM := ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H1 H0 (r (point 1))
    hw1 hz1 hH1 hH0 (typed hM) pH0
    (ForcingRelationGuardProof.project hZ1 test true (r w) (r z) (r d) (r W) (r (point 1)) H0
      hw1 hz1 (typed hW) (typed hM) hH0 (.conjL hAnd0))
  have viaWeak {F : Fin m} (h : Derives Γ (formulaCode w F z d)) (p : Derives Γ (implication test w z d W F)) :=
    ForcingRelationGuardProof.chain hZ1 test (r w) (r z) (r d) H1 (r W) (r F) hw1 hz1 hH1
      (typed hW) (typed h) pW (of_eq (implication_rename test _ _ _ _ _ r) (lift p))
  refine with_reverse_selected_preorder hZ1 Reln (r w) (r z) (r a) (r A) (r f) (r j) (r d) (r c)
    (r Base) (r Bd) (r (images 8)) (r (images 9)) (r Selected) (r p) (r t) (r K) (r A1) (r A2) (r A3)
    (r W) H1 (r PriorPre) (r (cv 1)) (r MemberP) (r (cv 3)) (r (cv 4)) (r MemberPAt) (r (point 1)) (r (point 2))
    (r ∘ raw) hw1 hz1
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hA3))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift hj))
    (of_eq (successor_rename _ _ r) (lift hc))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hBase))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hBd))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hL))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hCurrent))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hSelected))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hp))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift ht))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hHead))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ r) (lift hRaw))
    (typed hW) hH1 (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hPre))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ r) (lift hMemP))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ r) (lift hMem))
    (of_eq (ForcingGuardOpening.result_rename true Reln _ _ _ _ _ _ _ _ _ _ r) (lift hOrder))
    pW (viaWeak hPreT pPre) (viaWeak hMemPT pMemP) pM pO (out.rename r) ?_
  intro l1 Δ1 s Next Refl Pre U0 P runtimeImages rows layout hZ2 move eTerm hRuntime hPreQuery pGlobal
  let row : Fin 24 → Fin l1 := fun i => rows (i.castAdd 24)
  have hGlobal := Derives.conjL hRuntime
  have hRow := Derives.conjL (.conjR (.conjL (.conjL hGlobal)))
  have hLayout := Derives.conjR (.conjR (.conjR hGlobal))
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hSelType := ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hSelected
  have hNegType := ForcingNegCode.compiled_type Reln w a A f j Y Neg hNeg
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_reverse_selected_queries hZ2 (e w) (e a) (e f) (e z) (e d) (e (images 8)) (e Selected)
    (e X) (e Y) (e Neg) (of_eq (omega_rename _ e) (carry hw))
    (.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hL))
      (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hSelType)))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hX)) (of_eq (formulaCode_rename _ _ _ _ e) (carry hY))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hNegType)) (out.rename e) ?_
  intro l2 Δ2 u Xq Yq Nq hZ3 finish hXq hYq hNq
  let v := u ∘ e
  let P' := u ∘ P 0
  let row' := u ∘ row
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename v) :=
    of_eq (SourceAlgebra.rename_comp F e u) (finish (carry h))
  have carryGuard {F : Formula l} (h : Derives Δ F) : Derives Δ2 (F.rename (u ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp F s u) (finish (move h))
  have tEq : P' 1 = v t := congrArg u eTerm
  have hRecord2 : Derives Δ2 (ForcingRawModalBody.negativeRecord Reln (v w) (v z) (v a) (v f) (v A)
      (v b) (v c) (v d) (P' 1) (v R) (v Old) (v j) (v And) (v Q) (v (sv 3)) (v Parent)
      (v ∘ images) (v ∘ opened) (v ∘ cv) (v ∘ sv)) := by
    rw [tEq]
    exact of_eq (ForcingRawModalBody.negativeRecord_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      images opened cv sv v) (carry2 hRecord)
  have hNested2 := of_eq (ForcingRawModalBody.data_rename _ _ _ _ _ _ _ _ _ _ _ _ point v)
    (carry2 (.conjL hGuards))
  have hOld2 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ v) (carry2 hCurrent)
  have hSelected2 : Derives Δ2 (ForcingReflexiveImages.replacement (v w) (v f) (v z) (v d)
      (v Base) (v j) (P' 1) (v Selected)) := by
    rw [tEq]
    exact of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ v) (carry2 hSelected)
  have hRow2 := of_eq (ForcingMemberRows.rowData_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u)
    (finish hRow)
  have hLayout2 : Derives Δ2 (ForcingProofContext.layoutData (v w) (v z) (v d) (v W) (u (Pre 0))
      (ForcingMemberRows.leafFields row') (u ∘ layout)) := by
    have mapLeaves : u ∘ ForcingMemberRows.leafFields row = ForcingMemberRows.leafFields row' := by
      funext ⟨i, hi⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← mapLeaves]
    exact of_eq (ForcingProofContext.layoutData_rename _ _ _ _ _ _ _ u) (finish hLayout)
  have hInputs : Derives Δ2 ((reverseImplicationOpeningPrefix Reln (v w) (v z) (v a) (v A) (v f)
      (v b) (v c) (v d) (v j) (v R) (v Old) (v p) (v Base) (v Selected) (v K) (v W)
      (v A1) (v A2) (v A3) (v Bd) (u (Refl 0)) (u (Pre 0)) (v X) (v Y) (v Neg) (v And) (v Q) (v Parent)
      (v G) (v W) (u (s H0)) (u (s H1)) Xq Yq Nq (v ∘ raw)
      (ForcingMemberRows.backgroundFields row') (ForcingMemberRows.leafFields row') (u ∘ layout)
      (ForcingMemberRows.nativeFields (u (U0 0)) row') (ForcingMemberRows.proofFields row') P'
      (ForcingMemberRows.tailFields row') (ForcingMemberRows.prefixFields row')
      (v ∘ images) (v ∘ opened) (v ∘ cv) (v ∘ sv) (v ∘ point)).foldr Formula.conj
      (implication test (v w) (v z) (v d) (u (s H1)) (u (layout 3)))) := by
    refine .conjI hRecord2 (.conjI hNested2 ?_)
    refine .conjI (of_eq (binaryCode_rename _ _ _ _ _ v) (carry2 hAnd))
      (.conjI (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ v) (carry2 hNeg)) ?_)
    refine .conjI (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ v) (carry2 hWeak)) ?_
    refine .conjI (of_eq (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]; rfl)
      (carryGuard hAnd0)) (.conjI (of_eq
        (by simp only [FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]; rfl) (carryGuard hAnd1)) ?_)
    refine .conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (carry2 hK))
      (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (carry2 hf))
        (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (carry2 hj)) ?_))
    refine .conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ v) (carry2 hBase))
      (.conjI hOld2 (.conjI hSelected2 ?_))
    refine .conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (carry2 hA1))
      (.conjI (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ v) (carry2 hA2)) ?_)
    refine .conjI hRow2 (.conjI (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ u) (finish hPreQuery))
      (.conjI (of_eq (formulaCode_rename _ _ _ _ v) (carry2 hW)) (.conjI hLayout2 ?_)))
    exact .conjI hXq (.conjI hYq (.conjI hNq
      (of_eq (implication_rename test _ _ _ _ _ u) (finish pGlobal))))
  refine of_eq (SourceAlgebra.rename_comp out e u).symm ?_
  let frame : DensityFrame l1 := ⟨e w,e z,e a,e f,e j,e d,Next,e Bd,e Base,e (images 8),e (images 9),
    e Selected,e A1,e A2,e A3,e K,e W,e A,e A,e A,e ∘ raw,runtimeImages,fun _ => e c,
    Refl,Pre,U0,P,rows,layout⟩
  have hRuntime2 := of_eq (frame.runtime_rename Reln u) (finish hRuntime)
  exact use v (v d) (u Next) (v Bd) (v Base) (v Selected) (v W) (v p) (u (s H0)) (u (s H1)) Xq Yq Nq
    (v ∘ images) (u ∘ runtimeImages) (v ∘ opened) (v ∘ point) (fun _ => v c)
    (u ∘ Refl) (u ∘ Pre) (u ∘ U0) (fun i => u ∘ P i) (u ∘ rows) (u ∘ layout) hZ3 carry2 hRuntime2 hInputs

private theorem with_reverse_opening_from_fresh_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2))
    (w z a A f b c d j R Old p t Base K A1 A2 A3 Bd PriorPre
      X Y Neg And Q Parent G W MemberP MemberPAt : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m)
    (hOpen : Derives Γ (ForcingFreshParentOpening.input w z a f A b c d t R Old Q (sv 3) Parent))
    (hImages : Derives Γ (ForcingWeakenedImages.data w a f z b d R Old images))
    (hCompiler : Derives Γ (ForcingNegCode.data Reln w a A f j And Q cv))
    (hShell : Derives Γ (ForcingNegCode.shellData w a A f (cv 3) (cv 4) (cv 2) Q sv))
    (hAnd : Derives Γ (binaryCode 0 w X Neg And))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y Neg))
    (hX : Derives Γ (formulaCode w X a f))
    (hY : Derives Γ (formulaCode w Y a f))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hK : Derives Γ (SyntaxNumeralSyntax.numeral k K))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hA1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 A1))
    (hA2 : Derives Γ (SyntaxNumeralSyntax.numeral 2 A2))
    (hA3 : Derives Γ (SyntaxNumeralSyntax.numeral 3 A3))
    (hBase : Derives Γ (SyntaxMixedImageCodeSyntax.termList w f z d Base))
    (hBd : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z d Bd))
    (hCurrent : Derives Γ (ForcingReflexiveImages.replacement w f z d Base j p (images 9)))
    (hp : Derives Γ (SyntaxTermSyntax.term w z d p))
    (hRaw : Derives Γ (ForcingPreorderCode.rawData Reln w z A1 A2 A3 f raw))
    (hPre : Derives Γ (substituted w Bd Base z f z d (raw 0) PriorPre))
    (hMemP : Derives Γ (ForcingGuardOpening.result false Reln w z f d p (images 9) A (cv 1) MemberP MemberPAt))
    (pPre : Derives Γ (implication test w z d W PriorPre))
    (pMemP : Derives Γ (implication test w z d W MemberPAt))
    (out : Formula m)
    (use : ReverseOpeningContinuation Γ Reln w z a A f b j R Old X Y Neg And Q Parent G A1 A2 A3 K
      raw cv sv out) : Derives Γ out := by
  have hi := Derives.conjL hOpen
  have ht := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hOpen))))))
  refine eliminate_objects hZ 9 (fun r u => ForcingFreshParentOpening.data
    (r w) (r z) (r a) (r f) (r A) (r b) (r c) (r d) (r t) (r R) (r Old) (r Q) (r (sv 3)) (r Parent)
    (r ∘ images) u) (ForcingFreshParentOpening.produce_at_images hZ w z a f A b c d t R Old Q (sv 3) Parent images hOpen hImages)
    out ?_
  intro l Δ r u hZ1 lift ho
  have hCompiler1 := of_eq (ForcingNegCode.data_rename Reln _ _ _ _ _ _ _ cv r) (lift hCompiler)
  have hShell1 := of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ sv r) (lift hShell)
  have hRawShell : Derives Δ (ForcingRawModalBody.shell (r w) (r Q) (r (cv 3)) (r (cv 4))
      (r (sv 1)) (r (sv 2)) (r (sv 3))) :=
    .conjI (.conjL (.conjR (.conjR (.conjR (.conjR hShell1)))))
      (.conjI (.conjL (.conjL (.conjR (.conjR (.conjR hShell1)))))
        (.conjL (.conjL (.conjR (.conjR hShell1)))))
  have hGuard := ForcingRawModalBody.from_shell hZ1 Reln (r w) (r z) (r a) (r f) (r A) (r b)
    (r c) (r d) (r t) (r R) (r Old) (r Q) (r (sv 3)) (r Parent) (r (cv 0)) (r (cv 1)) (r (cv 3))
    (r (cv 4)) (r (sv 1)) (r (sv 2)) (r (sv 3)) (r ∘ images) u ho hRawShell (.conjL hCompiler1)
    (.conjL (.conjR (.conjR hCompiler1))) (.conjL (.conjR (.conjR (.conjR hCompiler1))))
  have hRecord : Derives Δ (ForcingRawModalBody.negativeRecord Reln (r w) (r z) (r a) (r f) (r A)
      (r b) (r c) (r d) (r t) (r R) (r Old) (r j) (r And) (r Q) (r (sv 3)) (r Parent)
      (r ∘ images) u (r ∘ cv) (r ∘ sv)) :=
    .conjI ho (.conjI hCompiler1 (.conjI hShell1 hGuard))
  refine eliminate_objects hZ1 4 (fun s point => ForcingRawModalBody.guardData Reln (s (r w))
    (s (u 7)) (s (r (images 9))) (s (r A)) (s (r f)) (s (r z)) (s (r d)) (s (r t)) (s (r (cv 1)))
    (s (r (cv 3))) (s (r (cv 4))) (s (r (sv 1))) (s (r (sv 2))) (s (u 8)) point)
    hGuard (out.rename r) ?_
  intro l1 Δ1 s point hZ2 move hPoint
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have hw2 := of_eq (omega_rename _ e) (carry hi)
  have hBase2 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (carry hBase)
  have ht2 := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ e) (carry ht)
  have hSelected := ForcingReflexiveImages.exists_replacement hZ2 (e w) (e f) (e z) (e d) (e Base)
    (e j) (e t) hw2 hBase2 ht2
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun v S => ForcingReflexiveImages.replacement
    (v (e w)) (v (e f)) (v (e z)) (v (e d)) (v (e Base)) (v (e j)) (v (e t)) (S 0))
    hSelected (out.rename e) ?_
  intro l2 Δ2 v S hZ3 finish hS
  let ρ := v ∘ e
  have carry2 {F : Formula m} (h : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e v) (finish (carry h))
  have carryOpen {F : Formula l} (h : Derives Δ F) : Derives Δ2 (F.rename (v ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp F s v) (finish (move h))
  refine of_eq (SourceAlgebra.rename_comp out e v).symm ?_
  refine with_reverse_opening_at_selected hZ3 Reln (ρ w) (ρ z) (ρ a) (ρ A) (ρ f) (ρ b) (ρ c) (ρ d)
    (ρ j) (ρ R) (ρ Old) (ρ p) (ρ t) (ρ Base) (S 0) (ρ K) (ρ A1) (ρ A2) (ρ A3) (ρ Bd) (ρ PriorPre)
    (ρ X) (ρ Y) (ρ Neg) (ρ And) (ρ Q) (ρ Parent) (ρ G) (ρ W) (ρ MemberP) (ρ MemberPAt)
    (ρ ∘ raw) (ρ ∘ images) (v ∘ s ∘ u)
    (ρ ∘ cv) (ρ ∘ sv) (v ∘ point)
    (of_eq (ForcingRawModalBody.negativeRecord_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (r ∘ images) u (r ∘ cv) (r ∘ sv) (v ∘ s)) (carryOpen hRecord))
    (of_eq (ForcingRawModalBody.guardData_rename Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ point v) (finish hPoint))
    (of_eq (binaryCode_rename _ _ _ _ _ ρ) (carry2 hAnd))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (carry2 hNeg))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hX))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hY))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ ρ) (carry2 hWeak))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 hK))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 hA1))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 hA2))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ ρ) (carry2 hA3))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (carry2 hBase))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (carry2 hBd))
    (of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ ρ) (carry2 hCurrent)) hS
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ ρ) (carry2 hp))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ ρ) (carry2 hRaw))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry2 hPre))
    (of_eq (ForcingGuardOpening.result_rename false Reln _ _ _ _ _ _ _ _ _ _ ρ) (carry2 hMemP))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry2 pPre))
    (of_eq (implication_rename test _ _ _ _ _ ρ) (carry2 pMemP))
    (out.rename ρ) ?_
  intro l3 Δ3 σ d Next Bd Base Selected W Condition H0 H1 Xq Yq Nq images runtimeImages opened point Cr Refl Pre U0 P rows layout hZ4 lift _ hRuntime hInputs
  have advance {F : Formula m} (hF : Derives Γ F) : Derives Δ3 (F.rename (σ ∘ ρ)) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (lift (carry2 hF))
  exact of_eq (SourceAlgebra.rename_comp out ρ σ).symm
    (use (σ ∘ ρ) d Next Bd Base Selected W Condition H0 H1 Xq Yq Nq images runtimeImages opened point
      Cr Refl Pre U0 P rows layout hZ4 advance hRuntime hInputs)

private theorem with_reverse_opening_from_runtime {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p)
    (X Y Neg And Q Parent : Fin m)
    (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m)
    (hX : Derives Γ (formulaCode p.w X p.a p.f)) (hY : Derives Γ (formulaCode p.w Y p.a p.f))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j Y Neg))
    (hAnd : Derives Γ (binaryCode 0 p.w X Neg And))
    (hCompiler : Derives Γ (ForcingNegCode.data Reln p.w p.a p.A p.f p.j And Q cv))
    (hShell : Derives Γ (ForcingNegCode.shellData p.w p.a p.A p.f (cv 3) (cv 4) (cv 2) Q sv))
    (hParent : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent))
    (out : Formula m)
    (use : ReverseOpeningContinuation Γ Reln p.w p.z p.a p.A p.f p.b p.j p.T p.SOld X Y Neg And Q Parent (p.layout 3)
      p.A1 p.A2 p.A3 p.K
      p.raw cv sv out) : Derives Γ out := by
  refine ForcingRawModalBody.with_global_update_frames h.zf test Reln p.w p.z p.a p.f p.j p.b p.Big
    p.R p.S p.T p.SOld p.SNew p.A1 p.A2 p.A3 p.K p.Extra p.raw p.images p.Cr p.Refl p.Pre p.U0 p.P
    p.rows p.layout h.runtime out ?_
  intro l Δ r y base Old New hZ1 lift eBase hGlobal hOld _
  let pr := p.map r
  let row : Fin 24 → Fin l := fun i => pr.rows (i.addNat 24)
  let H := ForcingMemberRows.leafFields row
  let G := ForcingMemberRows.backgroundFields row
  let U := ForcingMemberRows.nativeFields (pr.U0 1) row
  let I := ForcingMemberRows.proofFields row
  let N := ForcingMemberRows.tailFields row
  let V := ForcingMemberRows.prefixFields row
  let W := y 4
  let ctx : Fin 6 → Fin l := fun i => y i.succ
  let parentCondition := pr.P 1 2
  have hFrame := Derives.conjL hGlobal
  have hReln := Derives.conjL hFrame
  have hMembers := Derives.conjL hReln
  have hNumbers := Derives.conjL hMembers
  have hOne := Derives.conjL (.conjR hNumbers)
  have hTwo := Derives.conjL (.conjR (.conjR hNumbers))
  have hThree := Derives.conjR hReln
  have hK := Derives.conjL (.conjR (.conjR (.conjR hNumbers)))
  have hRow : Derives Δ (ForcingMemberRows.rowData test Reln pr.w pr.z pr.A1 pr.A2 pr.A3 pr.f pr.Big
      (pr.Cr 1) (pr.images 8) (pr.images 9) (pr.Refl 1) (pr.Pre 1) (pr.U0 1) pr.raw (pr.P 1) row) :=
    .conjL (.conjR (.conjR hMembers))
  have hFresh := Derives.conjL (.conjR hFrame)
  have hFreshIn := Derives.conjL hFresh
  have hc := Derives.conjL (.conjR hFreshIn)
  have hd := Derives.conjL (.conjR (.conjL (.conjL (.conjR (.conjR hFreshIn)))))
  have hRaw := Derives.conjL (.conjR (.conjR (.conjR hFreshIn)))
  have hVar := Derives.conjL (.conjR hFresh)
  have ht := Derives.conjL (.conjR (.conjR hFresh))
  have hTarget := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR hFresh)))))
  have hPre := Derives.conjL (.conjR hTarget)
  have hPreT := Derives.conjL hTarget
  have hLayout := Derives.conjL (.conjR (.conjR hGlobal))
  have hWeak := Derives.conjR (.conjR (.conjR hGlobal))
  have hExtra := SyntaxWeakenFreeOutput.target_type pr.w pr.z pr.b pr.Big pr.Extra (y 0) (.conjL (.conjR hGlobal))
  have hw := of_eq (omega_rename _ r) (lift h.omega)
  have hz := of_eq (empty_rename _ r) (lift h.zero)
  have hf := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.free)
  have hj := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (lift h.selected)
  have hp := ForcingRelationWeakening.row_term test Reln pr.w pr.z pr.A1 pr.A2 pr.A3 pr.f pr.Big
    (pr.Cr 1) (pr.images 8) (pr.images 9) (pr.Refl 1) (pr.Pre 1) (pr.U0 1) pr.raw (pr.P 1) row hRow 2
  have baseType := Derives.conjR (SyntaxMixedImageCodePairs.term_lists pr.w (base 6) (base 7)
    pr.a pr.f pr.z pr.Big (base 8) (base 9) (.conjR (.conjR (.conjR (.conjR (.conjL hOld))))))
  have eBase1 : base 9 = pr.images 9 := eBase
  have hBase : Derives Δ (SyntaxMixedImageCodeSyntax.termList pr.w pr.f pr.z pr.Big (pr.images 9)) := by
    rw [← eBase1]
    exact baseType
  have hUpdate : Derives Δ (ForcingReflexiveImages.replacement pr.w pr.f pr.z pr.Big
      (pr.images 9) pr.j parentCondition Old) := by
    rw [← eBase1]
    exact .conjL (.conjR (.conjR hOld))
  have hBd := Derives.conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ1 pr.w
    (pr.images 8) (pr.images 9) pr.z pr.f pr.z pr.Big (pr.raw 0) (pr.Pre 1) hw hPre))
  have hCode := of_eq (ForcingNegCode.data_rename Reln _ _ _ _ _ _ _ cv r) (lift hCompiler)
  have hHead := Derives.conjR (.conjR (.conjL hCode))
  have leafType (i : Fin 6) := SyntaxMixedFormulaJudgment.target_type pr.w (V 2) (pr.images 9)
    pr.A3 pr.f pr.z pr.Big _ _
    (ForcingPreorderLeaves.leaf_at pr.w (V 2) (pr.images 9) pr.A3 pr.f pr.z pr.Big pr.raw H N i
      (.conjR (.conjR (.conjR (.conjR hRow)))))
  have hC0 := Derives.conjL hLayout
  have hC1 := Derives.conjL (.conjR hLayout)
  have hC2 := Derives.conjL (.conjR (.conjR hLayout))
  have hC3 := Derives.conjL (.conjR (.conjR (.conjR hLayout)))
  have project (right : Bool) (L M C : Fin l)
      (hL : Derives Δ (formulaCode pr.w L pr.z pr.Big))
      (hM : Derives Δ (formulaCode pr.w M pr.z pr.Big))
      (hC : Derives Δ (FormulaCodeConstructSyntax.typedAt 2 5 pr.w (SyntaxAtomSyntax.two L M) C pr.z pr.Big)) :=
    ForcingRelationGuardProof.project hZ1 test right pr.w pr.z pr.Big L M C hw hz hL hM (.conjR hC) (.conjL hC)
  have chain (A B : Fin l) (hA : Derives Δ (formulaCode pr.w A pr.z pr.Big))
      (hB : Derives Δ (formulaCode pr.w B pr.z pr.Big))
      (pA : Derives Δ (implication test pr.w pr.z pr.Big W A))
      (pB : Derives Δ (implication test pr.w pr.z pr.Big A B)) :=
    ForcingRelationGuardProof.chain hZ1 test pr.w pr.z pr.Big W A B hw hz (.conjR hC3) hA hB pA pB
  have p2 := project true (y 0) (ctx 2) W hExtra (.conjR hC2) hC3
  have pPre := chain (ctx 2) (pr.Pre 1) (.conjR hC2) hPreT p2
    (project false (pr.Pre 1) (ctx 1) (ctx 2) hPreT (.conjR hC1) hC2)
  have p1 := chain (ctx 2) (ctx 1) (.conjR hC2) (.conjR hC1) p2
    (project true (pr.Pre 1) (ctx 1) (ctx 2) hPreT (.conjR hC1) hC2)
  have p0 := chain (ctx 1) (ctx 0) (.conjR hC1) (.conjR hC0) p1
    (project true (H 1) (ctx 0) (ctx 1) (leafType 1) (.conjR hC0) hC1)
  have pMember := chain (ctx 0) (H 2) (.conjR hC0) (leafType 2) p0
    (project false (H 2) (H 4) (ctx 0) (leafType 2) (leafType 4) hC0)
  have hImages := ForcingWeakenedOverwrite.produce hZ1 pr.w pr.a pr.f pr.z pr.b pr.Big pr.T pr.S
    pr.j (pr.P 0 2) parentCondition pr.SOld Old base hOld
  refine eliminate_objects hZ1 2 (fun s x => ForcingWeakenedImages.data (s pr.w) (s pr.a) (s pr.f)
    (s pr.z) (s pr.b) (s pr.Big) (s pr.T) (s pr.SOld)
    (ForcingRawGuardOpening.overwriteImages (s ∘ base) (x 0) (x 1) (s Old)))
    hImages (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hImages1
  let e := s ∘ r
  let pe := p.map e
  let img := ForcingRawGuardOpening.overwriteImages (s ∘ base) (x 0) (x 1) (s Old)
  have hUpdate1 := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ s) (move hUpdate)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_direct_witness_guard hZ2 false Reln pe.w pe.z pe.A pe.f pe.Big (e (cv 1)) (s parentCondition) (s Old)
    (of_eq (omega_rename _ s) (move hw)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (move hf))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move hHead))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (move hp))
    (ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hUpdate1) (out.rename e) ?_
  intro l2 Δ2 u MemberCode MemberAt hZ3 finish hMember
  let aR := u ∘ s
  let ρ := aR ∘ r
  let pp := p.map ρ
  have advanced {F : Formula l} (hF : Derives Δ F) : Derives Δ2 (F.rename aR) :=
    of_eq (SourceAlgebra.rename_comp F s u) (finish (move hF))
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F r aR) (advanced (lift hF))
  have hw2 := of_eq (omega_rename _ aR) (advanced hw)
  have hz2 := of_eq (empty_rename _ aR) (advanced hz)
  have one := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ aR) (advanced hOne)
  have two := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ aR) (advanced hTwo)
  have three := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ aR) (advanced hThree)
  have free := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ aR) (advanced hf)
  have condition := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ aR) (advanced hj)
  have carrier := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ aR) (advanced hK)
  have baseType2 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ aR) (advanced hBase)
  have update := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ aR) (advanced hUpdate)
  have hRow2 := of_eq (ForcingMemberRows.rowData_rename test Reln _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aR)
    (advanced hRow)
  have eMember := ForcingDensityGuards.witness_member_from_updated_row hZ3 Reln 2 pp.w pp.z pp.A1 pp.A2
    pp.A3 pp.f pp.Big (pp.Cr 1) (pp.images 8) (pp.images 9) (aR Old) (pp.Refl 1) (pp.Pre 1)
    pp.A (ρ (cv 1)) MemberCode MemberAt pp.K pp.j (pp.P 1 2) pp.raw (aR ∘ G) (aR ∘ H) (aR ∘ U)
    (aR ∘ I) (pp.P 1) (aR ∘ N) (aR ∘ V) hw2 hz2 one two free carrier baseType2 hRow2 condition update hMember
  have pMem2 := witness_proof_output pp.w pp.z pp.Big (aR W) (aR (H 2)) MemberAt eMember
    (of_eq (implication_rename test _ _ _ _ _ aR) (advanced pMember))
  have hShell2 := of_eq (ForcingNegCode.shellData_rename _ _ _ _ _ _ _ _ sv ρ) (carry hShell)
  have hOpening : Derives Δ2 (ForcingFreshParentOpening.input pp.w pp.z pp.a pp.f pp.A pp.b
      (pp.Cr 1) pp.Big (pp.P 1 0) pp.T pp.SOld (ρ Q) (ρ (sv 3)) (ρ Parent)) := by
    refine .conjI hw2 (.conjI hz2 (.conjI (of_eq (successor_rename _ _ ρ) (carry h.first)) ?_))
    refine .conjI (of_eq (successor_rename _ _ aR) (advanced hc))
      (.conjI (of_eq (successor_rename _ _ aR) (advanced hd)) ?_)
    exact .conjI (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ aR) (advanced hVar))
      (.conjI (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ aR) (advanced ht))
        (.conjI (.conjL (.conjR (.conjR (.conjR (.conjR hShell2)))))
          (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry hParent))))
  refine of_eq (SourceAlgebra.rename_comp out e u).symm ?_
  refine with_reverse_opening_from_fresh_runtime hZ3 Reln pp.w pp.z pp.a pp.A pp.f pp.b (pp.Cr 1) pp.Big
    pp.j pp.T pp.SOld (pp.P 1 2) (pp.P 1 0) (pp.images 9) pp.K pp.A1 pp.A2 pp.A3 (pp.images 8)
    (pp.Pre 1) (ρ X) (ρ Y) (ρ Neg) (ρ And) (ρ Q) (ρ Parent) (pp.layout 3) (aR W) MemberCode MemberAt
    pp.raw (u ∘ img) (ρ ∘ cv) (ρ ∘ sv)
    hOpening (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ img u) (finish hImages1))
    (of_eq (ForcingNegCode.data_rename Reln _ _ _ _ _ _ _ cv ρ) (carry hCompiler)) hShell2
    (of_eq (binaryCode_rename _ _ _ _ _ ρ) (carry hAnd))
    (of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ ρ) (carry hNeg))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hX)) (of_eq (formulaCode_rename _ _ _ _ ρ) (carry hY))
    (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ aR) (advanced hWeak))
    carrier free condition one two three baseType2
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ aR) (advanced hBd))
    update (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ aR) (advanced hp))
    (of_eq (ForcingPreorderCode.rawData_rename Reln _ _ _ _ _ _ _ aR) (advanced hRaw))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ aR) (advanced hPre)) hMember
    (of_eq (implication_rename test _ _ _ _ _ aR) (advanced pPre)) pMem2
    (out.rename ρ) ?_
  intro l3 Δ3 s d Next Bd Base Selected W Condition H0 H1 Xq Yq Nq images runtimeImages opened point Cr Refl Pre U0 P rows layout hZ4 lift _ hRuntime hInputs
  have advance {F : Formula m} (hF : Derives Γ F) : Derives Δ3 (F.rename (s ∘ ρ)) :=
    of_eq (SourceAlgebra.rename_comp F ρ s) (lift (carry hF))
  exact of_eq (SourceAlgebra.rename_comp out ρ s).symm
    (use (s ∘ ρ) d Next Bd Base Selected W Condition H0 H1 Xq Yq Nq images runtimeImages opened point
      Cr Refl Pre U0 P rows layout hZ4 advance hRuntime hInputs)

/-- Consume the same global forcing runtime as the forward direction. The
fresh condition, its image tables and inherited preorder/member proofs are
read from that runtime before the reverse replay constructs its own row. -/
theorem force_implication_reverse_from_runtime {k m} {Γ : Context m} {Reln : Formula (k+2)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p)
    (X Y Neg And Q Parent Rx Ry Tail Inner RightBody Right RightAtP : Fin m)
    (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m)
    (hX : Derives Γ (formulaCode p.w X p.a p.f)) (hY : Derives Γ (formulaCode p.w Y p.a p.f))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j Y Neg))
    (hAnd : Derives Γ (binaryCode 0 p.w X Neg And))
    (hCompiler : Derives Γ (ForcingNegCode.data Reln p.w p.a p.A p.f p.j And Q cv))
    (hShell : Derives Γ (ForcingNegCode.shellData p.w p.a p.A p.f (cv 3) (cv 4) (cv 2) Q sv))
    (hParent : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent))
    (hRx : Derives Γ (ForcingConditionRebind.compiled p.w p.a p.f p.A p.j X Rx))
    (hRy : Derives Γ (ForcingConditionRebind.compiled p.w p.a p.f p.A p.j Y Ry))
    (hTail : Derives Γ (binaryCode 2 p.w Rx Ry Tail))
    (hRightShell : Derives Γ (ForcingRawModalBody.shell p.w Right (cv 3) (cv 4) Tail Inner RightBody))
    (hRight : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Right RightAtP))
    (pRight : Derives Γ (implication test p.w p.z p.b (p.layout 3) RightAtP)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) Parent) := by
  refine with_reverse_opening_from_runtime h X Y Neg And Q Parent cv sv hX hY hNeg hAnd hCompiler hShell hParent
    (implication test p.w p.z p.b (p.layout 3) Parent) ?_
  intro l Δ r d Next Bd Base Selected W Condition H0 H1 Xq Yq Nq images runtimeImages opened point
    Cr Refl Pre U0 P rows layout hZ lift _ _ hInputs
  let row : Fin 24 → Fin l := fun i => rows (i.castAdd 24)
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  exact force_implication_reverse_from_guarded_universal hZ Reln (r p.w) (r p.z) (r p.a) (r p.A) (r p.f)
    (r p.b) (Cr 0) d (r p.j) (r p.T) (r p.SOld) Condition Base Selected (r p.K) W (r p.A1) (r p.A2) (r p.A3)
    Bd (Refl 0) (Pre 0) (r X) (r Y) (r Neg) (r And) (r Q) (r Parent) (r (p.layout 3)) W
    H0 H1 Xq Yq Nq (r Rx) (r Ry) (r Tail) (r Inner) (r RightBody) (r Right) (r RightAtP)
    (r ∘ p.raw) (ForcingMemberRows.backgroundFields row) (ForcingMemberRows.leafFields row) layout
    (ForcingMemberRows.nativeFields (U0 0) row) (ForcingMemberRows.proofFields row) (P 0)
    (ForcingMemberRows.tailFields row) (ForcingMemberRows.prefixFields row) images opened (r ∘ cv) (r ∘ sv) point hInputs
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRx))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hRy))
    (of_eq (binaryCode_rename _ _ _ _ _ r) (lift hTail))
    (of_eq (ForcingRawModalBody.shell_rename _ _ _ _ _ _ _ r) (lift hRightShell))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hRight))
    (of_eq (implication_rename test _ _ _ _ _ r) (lift pRight))

private def forceImplicationReverseRuntimeInput {k m} (Reln : Formula (k+2))
    (p : DensityFrame m) (X Y Neg And Q Parent Rx Ry Tail Inner RightBody Right RightAtP : Fin m)
    (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m) : Formula m :=
  [ p.runtime Reln,
    successor p.A p.a,
    successor p.B p.A,
    successor p.C p.B,
    formulaCode p.w X p.a p.f,
    formulaCode p.w Y p.a p.f,
    ForcingNegCode.compiled Reln p.w p.a p.A p.f p.j Y Neg,
    binaryCode 0 p.w X Neg And,
    ForcingNegCode.data Reln p.w p.a p.A p.f p.j And Q cv,
    ForcingNegCode.shellData p.w p.a p.A p.f (cv 3) (cv 4) (cv 2) Q sv,
    substituted p.w p.T p.SOld p.a p.f p.z p.b Q Parent,
    ForcingConditionRebind.compiled p.w p.a p.f p.A p.j X Rx,
    ForcingConditionRebind.compiled p.w p.a p.f p.A p.j Y Ry,
    binaryCode 2 p.w Rx Ry Tail,
    ForcingRawModalBody.shell p.w Right (cv 3) (cv 4) Tail Inner RightBody,
    substituted p.w p.T p.SOld p.a p.f p.z p.b Right RightAtP ].foldr Formula.conj
      (implication test p.w p.z p.b (p.layout 3) RightAtP)

/-- The reverse direction on the common original forcing runtime. The
object proof produces the fresh opening, both actual queries and the selected
preorder row internally before replay in native ZF. -/
theorem force_implication_reverse_runtime_kernel_certificate {k m} (Reln : Formula (k+2))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C X Y Neg And Q Parent Rx Ry Tail Inner RightBody Right RightAtP : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m) :
    let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
      raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((forceImplicationReverseRuntimeInput Reln p X Y Neg And Q Parent Rx Ry Tail Inner RightBody Right RightAtP cv sv).imp
        (implication test w z b (layout 3) Parent)).close)) := by
  dsimp only
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
    raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
  let Input := forceImplicationReverseRuntimeInput Reln p X Y Neg And Q Parent Rx Ry Tail Inner RightBody Right RightAtP cv sv
  let Γ := Context.add Input (Source.SetLanguage.ZF.at m)
  have h0 : Derives Γ Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have h11 := Derives.conjR h10
  have h12 := Derives.conjR h11
  have h13 := Derives.conjR h12
  have h14 := Derives.conjR h13
  have h15 := Derives.conjR h14
  have h16 := Derives.conjR h15
  have runtime := DensityInputs.of_runtime (p := p) (ZFContext.add (ZFContext.source_ZF m) Input)
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3)
  exact force_implication_reverse_from_runtime runtime X Y Neg And Q Parent Rx Ry Tail Inner RightBody Right RightAtP cv sv
    (.conjL h4) (.conjL h5) (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10)
    (.conjL h11) (.conjL h12) (.conjL h13) (.conjL h14) (.conjL h15) h16

private def forcedPremiseInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (added : Bool) (w z a f j b L S members Ante n F Q : Fin m) : Formula m :=
  (if added then (Formula.mem n members).disj (.equal n Ante) else Formula.mem n members).conj
    ((formulaCode w n a z).conj ((ForcingCodeRecursion.compiled Reln Dom w z f j a n F).conj
      (substituted w L S a f z b F Q)))

private theorem forcedPremiseInput_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (added : Bool) (w z a f j b L S members Ante n F Q : Fin m) (r : Fin m → Fin l) :
    (forcedPremiseInput Reln Dom added w z a f j b L S members Ante n F Q).rename r =
      forcedPremiseInput Reln Dom added (r w) (r z) (r a) (r f) (r j) (r b) (r L) (r S) (r members)
        (r Ante) (r n) (r F) (r Q) := by
  cases added <;> simp only [forcedPremiseInput, Bool.false_eq_true, if_false, if_true, Formula.rename,
    formulaCode_rename, ForcingCodeRecursion.compiled_rename, substituted_rename]

private def forcedPremiseBody {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (added : Bool) (w z a f j b L S G members Ante : Fin m) : Formula (m+3) :=
  (forcedPremiseInput Reln Dom added (old 3 w) (old 3 z) (old 3 a) (old 3 f) (old 3 j) (old 3 b)
    (old 3 L) (old 3 S) (old 3 members) (old 3 Ante) (slot 3 0) (slot 3 1) (slot 3 2)).imp
      (implication test (old 3 w) (old 3 z) (old 3 b) (old 3 G) (slot 3 2))

/-- The premise invariant quantifies over the internal set of source codes
and over every actual forcing compilation and substitution of each member.
The extension in impI adds precisely the original antecedent code. -/
private def forcedPremisesAt {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (added : Bool) (w z a f j b L S G members Ante : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3 (forcedPremiseBody Reln Dom added w z a f j b L S G members Ante)

private theorem forcedPremisesAt_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (added : Bool) (w z a f j b L S G members Ante : Fin m) (r : Fin m → Fin l) :
    (forcedPremisesAt Reln Dom added w z a f j b L S G members Ante).rename r =
      forcedPremisesAt Reln Dom added (r w) (r z) (r a) (r f) (r j) (r b) (r L) (r S) (r G) (r members)
        (r Ante) := by
  simp only [forcedPremisesAt, OriginalUniversalBlock.allMany_rename, forcedPremiseBody, Formula.rename,
    forcedPremiseInput_rename, implication_rename, lift_old, lift_slot]

private theorem forced_premise_at {k m} {Γ : Context m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (added : Bool) (w z a f j b L S G members Ante n F Q : Fin m)
    (h : Derives Γ (forcedPremisesAt Reln Dom added w z a f j b L S G members Ante))
    (hp : Derives Γ (forcedPremiseInput Reln Dom added w z a f j b L S members Ante n F Q)) :
    Derives Γ (implication test w z b G Q) := by
  let v : Fin 3 → Fin m := Fin.cases n (SyntaxAtomSyntax.two F Q)
  have hAt : Derives Γ ((forcedPremiseInput Reln Dom added w z a f j b L S members Ante n F Q).imp
      (implication test w z b G Q)) := by
    exact of_eq (by simp only [forcedPremiseBody, Formula.rename, forcedPremiseInput_rename,
      implication_rename, assign_old, assign_slot]; rfl) (OriginalUniversalBlock.at_many 3 _ v h)
  exact .impE hAt hp

private theorem compiled_source_replace {k m} {Γ : Context m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z f j a n Ante F : Fin m) (he : Derives Γ (.equal n Ante))
    (h : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n F)) :
    Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a Ante F) := by
  let M := ForcingCodeRecursion.compiled Reln Dom w.castSucc z.castSucc f.castSucc j.castSucc
    a.castSucc (Fin.last m) F.castSucc
  have atCode (x : Fin m) : M.instantiate x = ForcingCodeRecursion.compiled Reln Dom w z f j a x F := by
    simp only [M, Formula.instantiate, ForcingCodeRecursion.compiled_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (atCode Ante) (.eqSubst M he (of_eq (atCode n).symm h))

private theorem added_forced_premise {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z a f j b L S G n Ante F X Q Xq : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (formulaCode w n a z))
    (he : Derives Γ (.equal n Ante))
    (hF : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a n F))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom w z f j a Ante X))
    (hQ : Derives Γ (substituted w L S a f z b F Q))
    (hXq : Derives Γ (substituted w L S a f z b X Xq))
    (pX : Derives Γ (implication test w z b G Xq)) :
    Derives Γ (implication test w z b G Q) := by
  have hnNat := Derives.conjL (FormulaCodeProperties.guards w n a z hn)
  have hX' := compiled_source_replace Reln Dom w z f j a Ante n X (eq_symm he) hX
  have eF := ForcingCodeUnique.unique hZ Reln Dom w z f j a n F X hw hnNat hF hX'
  have hQ' := SyntaxMixedFormulaJudgmentSubst.subst_n w L S a f z b F Q X eF hQ
  have eqQuery := SyntaxMixedFormulaOutputInduction.unique hZ w L S a f z b X Xq Q hw hXq hQ'
  exact witness_proof_output w z b G Xq Q eqQuery pX

/-- Raise every original premise Root to its actual weakened query in the
fresh parent frame. The statement remains uniform in the inherited set. -/
private theorem weaken_forced_premises {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z a f j b d R S G W members Ante : Fin m)
    (images : Fin 10 → Fin m)
    (hz : Derives Γ (empty z))
    (hImages : Derives Γ (ForcingWeakenedImages.data w a f z b d R S images))
    (hWeak : Derives Γ (SyntaxWeakenFreeSyntax.weakened w z b d G W))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false w z a f j b R S G members Ante)) :
    Derives Γ (forcedPremisesAt Reln Dom false w z a f j d (images 8) (images 9) W members Ante) := by
  apply OriginalUniversalBlock.intro_many 3
  apply Derives.impI
  let r : Fin m → Fin (m+3) := old 3
  let n := slot (m := m) 3 0
  let F := slot (m := m) 3 1
  let Q := slot (m := m) 3 2
  let E := forcedPremiseInput Reln Dom false (r w) (r z) (r a) (r f) (r j) (r d)
    (r (images 8)) (r (images 9)) (r members) (r Ante) n F Q
  let Δ := Context.add E (raisedContext 3 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hZ1 := HornBinderRules.zf_body 3 hZ E
  have lift {A : Formula m} (hA : Derives Γ A) : Derives Δ (A.rename r) :=
    HornBinderRules.under_body 3 hA E
  have hImages1 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images r) (lift hImages)
  have hw1 := Derives.conjL (.conjL hImages1)
  have hn := Derives.conjL (.conjR hE)
  have hc := Derives.conjL (.conjR (.conjR hE))
  have hQ := Derives.conjR (.conjR (.conjR hE))
  have hFT := ForcingCodeRecursion.target_type Reln Dom (r w) (r z) (r f) (r j) (r a) n F hc
  have hOldQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ1 (r w) (r R) (r S)
    (r a) (r f) (r z) (r b) F hw1 (.conjI hFT (.conjR (.conjR (.conjL hImages1))))
  change Derives Δ (implication test (r w) (r z) (r d) (r W) Q)
  refine eliminate_objects hZ1 1 (fun s x => substituted (s (r w)) (s (r R)) (s (r S))
    (s (r a)) (s (r f)) (s (r z)) (s (r b)) (s F) (x 0))
    hOldQuery (implication test (r w) (r z) (r d) (r W) Q) ?_
  intro l Ξ s x hZ2 move hP
  let e := s ∘ r
  have carry {A : Formula m} (hA : Derives Γ A) : Derives Ξ (A.rename e) :=
    of_eq (SourceAlgebra.rename_comp A r s) (move (lift hA))
  have hImages2 := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images e) (carry hImages)
  have pP := forced_premise_at Reln Dom false (e w) (e z) (e a) (e f) (e j) (e b) (e R) (e S)
    (e G) (e members) (e Ante) (s n) (s F) (x 0)
    (of_eq (forcedPremisesAt_rename Reln Dom false _ _ _ _ _ _ _ _ _ _ _ e) (carry hOld))
    (.conjI (move (.conjL hE)) (.conjI (of_eq (formulaCode_rename _ _ _ _ s) (move hn))
      (.conjI (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ s) (move hc)) hP)))
  have hQ2 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hQ)
  have hWeakQ := ForcingWeakenedImages.from_queries hZ2 (e w) (e a) (e f) (e z) (e b) (e d)
    (e R) (e S) (s F) (x 0) (s Q) (e ∘ images) (.conjI hImages2 (.conjI hP hQ2))
  have hOps := Derives.conjL (.conjR hImages2)
  exact of_eq (implication_rename test _ _ _ _ _ s).symm
    (ForcingOldParentInstance.raise_implication hZ2 test (e w) (e z) (e b) (e d)
      (e G) (x 0) (e W) (s Q) (e (images 0)) (e (images 1))
      (.conjL (.conjL hImages2)) (of_eq (empty_rename _ e) (carry hz))
      (.conjL (.conjR (.conjL hImages2))) (.conjL hOps) (.conjL (.conjR hOps))
      (of_eq (SyntaxWeakenFreeSyntax.weakened_rename _ _ _ _ _ _ e) (carry hWeak)) hWeakQ pP)

private theorem inherited_forced_premise {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (members Ante Local n F Q : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hr : Derives Γ (p.runtime Reln))
    (hLocal : Derives Γ (formulaCode p.w Local p.z p.b))
    (pGlobal : Derives Γ (implication test p.w p.z p.b Local (p.layout 3)))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j p.b
      p.T p.SOld p.Extra members Ante))
    (hn : Derives Γ (formulaCode p.w n p.a p.z))
    (hm : Derives Γ (.mem n members))
    (hc : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a n F))
    (hq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b F Q)) :
    Derives Γ (implication test p.w p.z p.b Local Q) := by
  have hGlobal := Derives.conjL hr
  have hExtra := Derives.conjL (.conjR (.conjR hGlobal))
  have hLayout := Derives.conjR (.conjR (.conjR hGlobal))
  have hC2 := Derives.conjL (.conjR (.conjR hLayout))
  have hC3 := Derives.conjL (.conjR (.conjR (.conjR hLayout)))
  have pExtra := ForcingRelationGuardProof.project hZ test false p.w p.z p.b
    p.Extra (p.layout 2) (p.layout 3) hw hz hExtra (.conjR hC2) (.conjR hC3) (.conjL hC3)
  have hAux := Derives.conjR hr
  have hUpdate := Derives.conjL (.conjR (.conjR hAux))
  have hQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ p.w p.T p.SOld p.a p.f p.z p.b F hw
    (.conjI (ForcingCodeRecursion.target_type Reln Dom p.w p.z p.f p.j p.a n F hc)
      (.conjI (.conjL hAux) (ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hUpdate)))
  let out := implication test p.w p.z p.b Local Q
  refine eliminate_objects hZ 1 (fun r v => substituted (r p.w) (r p.T) (r p.SOld)
    (r p.a) (r p.f) (r p.z) (r p.b) (r F) (v 0)) hQuery out ?_
  intro l Δ r v hZ1 lift hP
  let pr := p.map r
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have typed {V : Fin m} (hV : Derives Γ (formulaCode p.w V p.z p.b)) :=
    of_eq (formulaCode_rename _ _ _ _ r) (lift hV)
  have root {A B : Fin m} (hV : Derives Γ (implication test p.w p.z p.b A B)) :=
    of_eq (implication_rename test _ _ _ _ _ r) (lift hV)
  have hn1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hn)
  have hc1 := of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hc)
  have hq1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hq)
  have pP := forced_premise_at Reln Dom false pr.w pr.z pr.a pr.f pr.j pr.b pr.T pr.SOld pr.Extra
    (r members) (r Ante) (r n) (r F) (v 0)
    (of_eq (forcedPremisesAt_rename Reln Dom false _ _ _ _ _ _ _ _ _ _ _ r) (lift hOld))
    (.conjI (lift hm) (.conjI hn1 (.conjI hc1 hP)))
  have hPT := SyntaxMixedFormulaJudgment.target_type pr.w pr.T pr.SOld pr.a pr.f pr.z pr.b (r F) (v 0) hP
  have pOld := ForcingRelationGuardProof.chain hZ1 test pr.w pr.z pr.b (pr.layout 3) pr.Extra (v 0)
    hw1 hz1 (typed (.conjR hC3)) (typed hExtra) hPT (root pExtra) pP
  have hMono := ForcingSourceMonoInduction.at_code hZ1 Reln Dom pr.w pr.z pr.a pr.f pr.j pr.b pr.Big
    pr.R pr.S pr.T pr.SOld pr.SNew pr.A1 pr.A2 pr.A3 pr.K pr.Extra (r n)
    pr.raw pr.images pr.Cr pr.Refl pr.Pre pr.U0 pr.P pr.rows pr.layout
    (of_eq (p.runtime_rename Reln r) (lift hr)) hn1
  let bound : Fin 2 → Fin l := fun _ => pr.T
  let free := SyntaxAtomSyntax.two pr.SOld pr.SNew
  have hTransfer := ForcingSourceMono.apply_atSource test Reln Dom pr.w pr.z pr.f pr.j pr.a pr.b
    (pr.layout 3) bound free (r n) (r F) hMono hc1
  have pNew := ForcingConjunctionMono.apply_transfer test pr.w pr.z pr.a pr.f pr.b (pr.layout 3)
    bound free (r F) (v 0) (r Q) hTransfer hP hq1 pOld
  have hQT := SyntaxMixedFormulaJudgment.target_type pr.w pr.T pr.SNew pr.a pr.f pr.z pr.b (r F) (r Q) hq1
  exact of_eq (implication_rename test _ _ _ _ _ r).symm
    (ForcingRelationGuardProof.chain hZ1 test pr.w pr.z pr.b (r Local) (pr.layout 3) (r Q)
      hw1 hz1 (typed hLocal) (typed (.conjR hC3)) hQT (root pGlobal) pNew)

/-- Move every inherited member of the internal source context to the
selected condition and add the exact antecedent as a new premise. -/
private theorem extend_forced_premises {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (members Ante X Xq Local : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hr : Derives Γ (p.runtime Reln))
    (hLocal : Derives Γ (formulaCode p.w Local p.z p.b))
    (pGlobal : Derives Γ (implication test p.w p.z p.b Local (p.layout 3)))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j p.b
      p.T p.SOld p.Extra members Ante))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X))
    (hXq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X Xq))
    (pX : Derives Γ (implication test p.w p.z p.b Local Xq)) :
    Derives Γ (forcedPremisesAt Reln Dom true p.w p.z p.a p.f p.j p.b p.T p.SNew Local members Ante) := by
  apply OriginalUniversalBlock.intro_many 3
  apply Derives.impI
  let r : Fin m → Fin (m+3) := old 3
  let pr := p.map r
  let n := slot (m := m) 3 0
  let F := slot (m := m) 3 1
  let Q := slot (m := m) 3 2
  let E := forcedPremiseInput Reln Dom true pr.w pr.z pr.a pr.f pr.j pr.b pr.T pr.SNew (r members) (r Ante) n F Q
  let Δ := Context.add E (raisedContext 3 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hn := Derives.conjL (.conjR hE)
  have hc := Derives.conjL (.conjR (.conjR hE))
  have hq := Derives.conjR (.conjR (.conjR hE))
  have hZ1 := HornBinderRules.zf_body 3 hZ E
  have lift {A : Formula m} (hA : Derives Γ A) : Derives Δ (A.rename r) :=
    HornBinderRules.under_body 3 hA E
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hOld1 := of_eq (forcedPremisesAt_rename Reln Dom false _ _ _ _ _ _ _ _ _ _ _ r) (lift hOld)
  change Derives Δ (implication test pr.w pr.z pr.b (r Local) Q)
  apply Derives.disjE (.conjL hE)
  · exact inherited_forced_premise (ZFContext.add hZ1 _) Reln Dom pr (r members) (r Ante) (r Local) n F Q
      (add hw1 _) (add hz1 _) (add (of_eq (p.runtime_rename Reln r) (lift hr)) _)
      (add (of_eq (formulaCode_rename _ _ _ _ r) (lift hLocal)) _)
      (add (of_eq (implication_rename test _ _ _ _ _ r) (lift pGlobal)) _)
      (add hOld1 _) (add hn _) (.hyp (Or.inl rfl)) (add hc _) (add hq _)
  · exact added_forced_premise (ZFContext.add hZ1 _) Reln Dom pr.w pr.z pr.a pr.f pr.j pr.b
      pr.T pr.SNew (r Local) n (r Ante) F (r X) Q (r Xq) (add hw1 _) (add hn _) (.hyp (Or.inl rfl))
      (add hc _) (add (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX)) _)
      (add hq _) (add (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hXq)) _)
      (add (of_eq (implication_rename test _ _ _ _ _ r) (lift pX)) _)

private def implicationIntroChildPoint {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b L S members Ante Consequent Local Y Yq : Fin m) (support : Option (Fin m)) : Formula m :=
  let step := ((formulaCode w Local z b).conj
    ((forcedPremisesAt Reln Dom true w z a f j b L S Local members Ante).conj
      ((ForcingCodeRecursion.compiled Reln Dom w z f j a Consequent Y).conj
        (substituted w L S a f z b Y Yq)))).imp (implication test w z b Local Yq)
  match support with
  | none => step
  | some G => (implication test w z b Local G).imp step

private theorem implicationIntroChildPoint_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b L S members Ante Consequent Local Y Yq : Fin m) (support : Option (Fin m)) (r : Fin m → Fin l) :
    (implicationIntroChildPoint Reln Dom w z a f j b L S members Ante Consequent Local Y Yq support).rename r =
      implicationIntroChildPoint Reln Dom (r w) (r z) (r a) (r f) (r j) (r b) (r L) (r S)
        (r members) (r Ante) (r Consequent) (r Local) (r Y) (r Yq) (support.map r) := by
  cases support <;> simp only [implicationIntroChildPoint, Option.map, Formula.rename, formulaCode_rename,
    forcedPremisesAt_rename, ForcingCodeRecursion.compiled_rename, substituted_rename, implication_rename]

private def implicationIntroChildBody {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b L S members Ante Consequent : Fin m) (support : Option (Fin m)) : Formula (m+3) :=
  implicationIntroChildPoint Reln Dom (old 3 w) (old 3 z) (old 3 a) (old 3 f) (old 3 j) (old 3 b)
    (old 3 L) (old 3 S) (old 3 members) (old 3 Ante) (old 3 Consequent) (slot 3 0) (slot 3 1) (slot 3 2)
    (support.map (old 3))

private def implicationIntroChild {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b L S members Ante Consequent : Fin m) (support : Option (Fin m) := none) : Formula m :=
  OriginalUniversalBlock.allMany 3 (implicationIntroChildBody Reln Dom w z a f j b L S members Ante Consequent support)

private theorem implicationIntroChild_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b L S members Ante Consequent : Fin m) (r : Fin m → Fin l) (support : Option (Fin m) := none) :
    (implicationIntroChild Reln Dom w z a f j b L S members Ante Consequent support).rename r =
      implicationIntroChild Reln Dom (r w) (r z) (r a) (r f) (r j) (r b) (r L) (r S)
        (r members) (r Ante) (r Consequent) (support.map r) := by
  cases support <;> simp only [implicationIntroChild, OriginalUniversalBlock.allMany_rename, implicationIntroChildBody,
    implicationIntroChildPoint_rename, lift_old, lift_slot, Option.map]

private theorem implication_intro_child_instance {k m} {Γ : Context m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z a f j b L S members Ante Consequent : Fin m)
    (support : Option (Fin m)) (v : Fin 3 → Fin m)
    (hi : Derives Γ (implicationIntroChild Reln Dom w z a f j b L S members Ante Consequent support)) :
    Derives Γ (implicationIntroChildPoint Reln Dom w z a f j b L S members Ante Consequent (v 0) (v 1) (v 2) support) :=
  of_eq (by cases support <;> simp only [implicationIntroChildBody, implicationIntroChildPoint_rename,
    assign_old, assign_slot, Option.map]) (OriginalUniversalBlock.at_many 3 _ v hi)

private theorem guard_implication_intro_child {k m} {Γ : Context m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (w z a f j b L S members Ante Consequent G : Fin m)
    (hi : Derives Γ (implicationIntroChild Reln Dom w z a f j b L S members Ante Consequent)) :
    Derives Γ (implicationIntroChild Reln Dom w z a f j b L S members Ante Consequent (some G)) := by
  apply OriginalUniversalBlock.intro_many 3
  have hRaised := of_eq (implicationIntroChild_rename Reln Dom w z a f j b L S members Ante Consequent (old 3))
    (HornBinderRules.under_many 3 hi)
  have hAt := implication_intro_child_instance Reln Dom (old 3 w) (old 3 z) (old 3 a) (old 3 f) (old 3 j)
    (old 3 b) (old 3 L) (old 3 S) (old 3 members) (old 3 Ante) (old 3 Consequent) none (slot 3) hRaised
  exact .impI (SourceLogic.add hAt _)

private theorem with_implication_intro_rule {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (members Ante Consequent X Y Xq Yq Guard : Fin m)
    (hw : Derives Γ (omega p.w)) (hz : Derives Γ (empty p.z))
    (hr : Derives Γ (p.runtime Reln))
    (hGuard : Derives Γ (formulaCode p.w Guard p.z p.b))
    (pGlobal : Derives Γ (implication test p.w p.z p.b Guard (p.layout 3)))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Consequent Y))
    (hXq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X Xq))
    (hYq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b Y Yq))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j p.b p.T p.SOld p.Extra members Ante))
    (hIH : Derives Γ (implicationIntroChild Reln Dom p.w p.z p.a p.f p.j p.b p.T p.SNew members Ante Consequent (some (p.layout 3))))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (Rule : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (binaryCode 2 (r p.w) (r Xq) (r Yq) Rule) →
      Derives Δ (implication test (r p.w) (r p.z) (r p.b) (r Guard) Rule) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hXT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hXq
  have hYT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hYq
  refine with_coded_binary hZ false p.w p.z p.b Guard Xq hw hGuard hXT out ?_
  intro l Δ r Local hZ1 lift hPair hLocal
  let pr := p.map r
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename _ r) (lift hz)
  have hGuard1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hGuard)
  have hXT1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hXT)
  have hYT1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hYT)
  have pGuard := ForcingRelationGuardProof.project hZ1 test false pr.w pr.z pr.b (r Guard) (r Xq) Local
    hw1 hz1 hGuard1 hXT1 hLocal hPair
  have pX := ForcingRelationGuardProof.project hZ1 test true pr.w pr.z pr.b (r Guard) (r Xq) Local
    hw1 hz1 hGuard1 hXT1 hLocal hPair
  have hRun := of_eq (p.runtime_rename Reln r) (lift hr)
  have hLayout := Derives.conjR (.conjR (.conjR (Derives.conjL hRun)))
  have hGlobal := Derives.conjR (.conjL (.conjR (.conjR (.conjR hLayout))))
  have pLocalGlobal := ForcingRelationGuardProof.chain hZ1 test pr.w pr.z pr.b Local (r Guard) (pr.layout 3)
    hw1 hz1 hLocal hGuard1 hGlobal pGuard (of_eq (implication_rename test _ _ _ _ _ r) (lift pGlobal))
  have hExtended := extend_forced_premises hZ1 Reln Dom pr (r members) (r Ante) (r X) (r Xq) Local
    hw1 hz1 hRun hLocal pLocalGlobal
    (of_eq (forcedPremisesAt_rename Reln Dom false _ _ _ _ _ _ _ _ _ _ _ r) (lift hOld))
    (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hX))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hXq)) pX
  have hChild := of_eq (implicationIntroChild_rename Reln Dom _ _ _ _ _ _ _ _ _ _ _ r
    (some (p.layout 3))) (lift hIH)
  have hStep := implication_intro_child_instance Reln Dom pr.w pr.z pr.a pr.f pr.j pr.b pr.T pr.SNew
    (r members) (r Ante) (r Consequent) (some (pr.layout 3))
    (Fin.cases Local (SyntaxAtomSyntax.two (r Y) (r Yq))) hChild
  have pY := Derives.impE (Derives.impE hStep pLocalGlobal) (.conjI hLocal (.conjI hExtended
    (.conjI (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (lift hY))
      (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hYq)))))
  refine with_coded_binary hZ1 true pr.w pr.z pr.b (r Xq) (r Yq) hw1 hXT1 hYT1 (out.rename r) ?_
  intro l1 Δ1 s Rule hZ2 move hRule _
  let e := s ∘ r
  have carry {F : Formula m} (h : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift h))
  have pRule := curry_into hZ2 (e p.w) (e p.z) (e p.b) (e Guard) (e Xq) (s Local) (e Yq) Rule
    (of_eq (omega_rename _ e) (carry hw)) (of_eq (empty_rename _ e) (carry hz))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hGuard)) (of_eq (formulaCode_rename _ _ _ _ e) (carry hXT))
    (of_eq (formulaCode_rename _ _ _ _ e) (carry hYT))
    (of_eq (binaryCode_rename _ _ _ _ _ s) (move hPair)) hRule
    (of_eq (implication_rename test _ _ _ _ _ s) (move pY))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (use e Rule hZ2 carry hRule pRule)

private theorem opening_final_conjunct {m} {Γ : Context m} (xs : List (Formula m)) (tail : Formula m)
    (h : Derives Γ (xs.foldr Formula.conj tail)) : Derives Γ tail := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ih (.conjR h)

/-- Replay the source impI case at the actual opening. Every inherited
source premise is carried to the selected condition by all-code monotonicity.
The consequent induction hypothesis is then used under the added antecedent,
which is discharged by the same reverse opening proof. -/
private theorem forcing_implication_introduction_at_opening {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m)
    (eBound : p.T = images 8)
    (hRun : Derives Γ (p.runtime Reln))
    (hInput : Derives Γ ((implicationIntroOpeningPrefix Reln p b R Old ParentCondition X Y Neg And Q Parent
      G H0 H1 Xq Yq Nq images opened cv sv point).foldr Formula.conj
      (implication test p.w p.z p.b H1 (p.layout 3))))
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Consequent Y))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j p.b
      p.T p.SOld p.Extra members Ante))
    (hIH : Derives Γ (implicationIntroChild Reln Dom p.w p.z p.a p.f p.j p.b p.T p.SNew members Ante Consequent (some (p.layout 3)))) :
    Derives Γ (implication test p.w p.z b G Parent) := by
  let row : Fin 24 → Fin m := fun i => p.rows (i.castAdd 24)
  have hOpen := Derives.conjL (Derives.conjL hInput)
  have hi := Derives.conjL hOpen
  have hw := Derives.conjL hi
  have hz := Derives.conjL (.conjR hi)
  have rest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hInput)))))
  have hH1 := Derives.conjR (.conjL rest)
  have rest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR rest)))))
  have rest := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR rest))))))
  have hXq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b X Xq) := by
    rw [eBound]
    exact .conjL rest
  have hYq : Derives Γ (substituted p.w p.T p.SNew p.a p.f p.z p.b Y Yq) := by
    rw [eBound]
    exact .conjL (.conjR rest)
  have pGlobal := opening_final_conjunct _ _ hInput
  refine with_implication_intro_rule hZ Reln Dom p members Ante Consequent X Y Xq Yq H1
    hw hz hRun hH1 pGlobal hX hY hXq hYq hOld hIH (implication test p.w p.z b G Parent) ?_
  intro l Δ r Rule hZ1 lift hRule pRule
  exact replay_reverse_opening_under hZ1 Reln p.w p.z p.a p.A p.f b (p.Cr 0) p.b p.j R Old ParentCondition p.S
    p.SNew p.K p.Extra p.A1 p.A2 p.A3 p.R (p.Refl 0) (p.Pre 0) X Y Neg And Q Parent G p.Extra H0 H1 Xq Yq Nq
    p.raw (ForcingMemberRows.backgroundFields row) (ForcingMemberRows.leafFields row) p.layout
    (ForcingMemberRows.nativeFields (p.U0 0) row) (ForcingMemberRows.proofFields row) (p.P 0)
    (ForcingMemberRows.tailFields row) (ForcingMemberRows.prefixFields row) images opened cv sv point
    hInput r Rule lift hRule pRule

private def implicationIntroOpeningInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) (supported : Bool) : Formula m :=
  (p.runtime Reln).conj
    (((implicationIntroOpeningPrefix Reln p b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq
      images opened cv sv point).foldr Formula.conj (implication test p.w p.z p.b H1 (p.layout 3))).conj
      ((ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X).conj
      ((ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Consequent Y).conj
      ((forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j b R Old G members Ante).conj
        (implicationIntroChild Reln Dom p.w p.z p.a p.f p.j p.b p.T p.SNew members Ante Consequent (if supported then some (p.layout 3) else none))))))

/-- Compare the normalized implication used by the reverse opening with the
original source constructor's recorded compilation. -/
private theorem normalized_implication_from_record {k m} {Γ : Context m}
    (Reln : Formula (k+2)) (w a A f j X Y Neg And Q : Fin m) (cv : Fin 5 → Fin m)
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+1) j))
    (hNeg : Derives Γ (ForcingNegCode.compiled Reln w a A f j Y Neg))
    (hAnd : Derives Γ (FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two X Neg) And a f))
    (hQ : Derives Γ (ForcingNegCode.data Reln w a A f j And Q cv)) :
    Derives Γ (ForcingLogicalCode.binary 2 Reln w a A f j X Y Q) := by
  have hNegAnd : Derives Γ (ForcingNegCode.compiled Reln w a A f j And Q) := by
    refine .conjI hj ?_
    apply HornBinderRules.intro_many 5 _ cv
    exact of_eq (by simp only [ForcingNegCode.body, ForcingNegCode.data_rename, assign_old, assign_slot]) hQ
  let B := (ForcingNegCode.compiled Reln (old 2 w) (old 2 a) (old 2 A) (old 2 f) (old 2 j) (old 2 Y) (slot 2 0)).conj
    ((FormulaCodeConstructSyntax.typedAt 2 5 (old 2 w) (SyntaxAtomSyntax.two (old 2 X) (slot 2 0))
      (slot 2 1) (old 2 a) (old 2 f)).conj
      (ForcingNegCode.compiled Reln (old 2 w) (old 2 a) (old 2 A) (old 2 f) (old 2 j) (slot 2 1) (old 2 Q)))
  change Derives Γ (existsMany 2 B)
  apply HornBinderRules.intro_many 2 B (SyntaxAtomSyntax.two Neg And)
  exact of_eq (by simp only [B, Formula.rename, ForcingNegCode.compiled_rename,
    FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map, assign_old, assign_slot]; rfl)
    (.conjI hNeg (.conjI hAnd hNegAnd))

private def implicationIntroductionInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent
      SourceImp ActualCode ActualParent : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) (supported : Bool := false) : Formula m :=
  [ implicationIntroOpeningInput Reln Dom p b R Old ParentCondition X Y Neg And Q Parent
      G H0 H1 Xq Yq Nq members Ante Consequent images opened cv sv point supported,
    successor p.B p.A,
    successor p.C p.B,
    formulaCode p.w SourceImp p.a p.z,
    binaryCode 2 p.w Ante Consequent SourceImp,
    ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a SourceImp ActualCode ].foldr Formula.conj
      (substituted p.w R Old p.a p.f p.z b ActualCode ActualParent)

private theorem forcing_implication_introduction_with_support {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent
      SourceImp ActualCode ActualParent : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m)
    (eBound : p.T = images 8) (eFree : p.SOld = images 9)
    (supported : Bool)
    (hInput : Derives Γ (implicationIntroductionInput Reln Dom p b R Old ParentCondition X Y Neg And Q Parent
      G H0 H1 Xq Yq Nq members Ante Consequent SourceImp ActualCode ActualParent images opened cv sv point supported)) :
    Derives Γ (implication test p.w p.z b G ActualParent) := by
  have hOpening := Derives.conjL hInput
  have h1 := Derives.conjR hInput
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have openRest := Derives.conjR hOpening
  have hFrame := Derives.conjL openRest
  have hCompiles := Derives.conjR openRest
  have hX := Derives.conjL hCompiles
  have hY := Derives.conjL (.conjR hCompiles)
  have hProofs := Derives.conjR (.conjR hCompiles)
  have hRecord := Derives.conjL hFrame
  have hOpen := Derives.conjL hRecord
  have hi := Derives.conjL hOpen
  have hw := Derives.conjL hi
  have hA := Derives.conjL (.conjR (.conjR hi))
  have rest := Derives.conjR (.conjR (.conjR hFrame))
  have rest := Derives.conjR (.conjR (.conjR rest))
  have hj := Derives.conjL (.conjR (.conjR (.conjR rest)))
  have hWeak := Derives.conjL (.conjR (.conjR (.conjR (.conjR hFrame))))
  have hOldWeak : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j p.b p.T p.SOld
      p.Extra members Ante) := by
    rw [eBound, eFree]
    exact weaken_forced_premises hZ Reln Dom p.w p.z p.a p.f p.j b p.b R Old G p.Extra members Ante
      images (.conjL (.conjR hi)) (.conjL (.conjR hOpen)) hWeak (.conjL hProofs)
  have hChild : Derives Γ (implicationIntroChild Reln Dom p.w p.z p.a p.f p.j p.b p.T p.SNew
      members Ante Consequent (some (p.layout 3))) := by
    cases supported
    · exact guard_implication_intro_child Reln Dom _ _ _ _ _ _ _ _ _ _ _ _ (.conjR hProofs)
    · exact .conjR hProofs
  have pParent := forcing_implication_introduction_at_opening hZ Reln Dom p b R Old ParentCondition
    X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent images opened cv sv point
    eBound (.conjL hOpening) hFrame hX hY hOldWeak hChild
  have hAnd := Derives.conjL (.conjR (.conjR hFrame))
  have hNeg := Derives.conjL (.conjR (.conjR (.conjR hFrame)))
  have hXT := ForcingCodeRecursion.target_type Reln Dom p.w p.z p.f p.j p.a Ante X hX
  have hNT := ForcingNegCode.compiled_type Reln p.w p.a p.A p.f p.j Y Neg hNeg
  have hAndT := Derives.impE (.conjR (FormulaCodeKnownLogical.binary0_iff hZ p.w p.a p.f X Neg And hw hAnd))
    (.conjI (.conjR (FormulaCodeProperties.guards p.w X p.a p.f hXT)) (.conjI hXT hNT))
  have hNormalized := normalized_implication_from_record Reln p.w p.a p.A p.f p.j X Y Neg And Q cv
    hj hNeg (.conjI hAnd hAndT) (.conjL (.conjR hRecord))
  have hn := Derives.conjL (FormulaCodeProperties.guards p.w SourceImp p.a p.z (.conjL h3))
  have hActual := ForcingCodeBinary.binary hZ 2 Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C
    SourceImp ActualCode Ante Consequent X Y hw hn hA (.conjL h1) (.conjL h2)
    (.conjL h4) (.conjL h5) hX hY
  have eCode := ForcingLogicalCode.binary_unique hZ 2 Reln p.w p.a p.A p.f p.j X Y Q ActualCode hw
    hNormalized hActual
  have hParentQ := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi)))))))
  have hParentAt := SyntaxMixedFormulaJudgmentSubst.subst_n p.w R Old p.a p.f p.z b Q Parent ActualCode
    eCode hParentQ
  have eParent := SyntaxMixedFormulaOutputInduction.unique hZ p.w R Old p.a p.f p.z b ActualCode Parent ActualParent
    hw hParentAt h6
  exact witness_proof_output p.w p.z b G Parent ActualParent eParent pParent

/-- Replay forcing_sound.impI at its actual compiled opening and return
the proof for the original source implication's recorded query. -/
theorem forcing_implication_introduction {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent
      SourceImp ActualCode ActualParent : Fin m)
    (images : Fin 10 → Fin m) (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m)
    (eBound : p.T = images 8) (eFree : p.SOld = images 9)
    (hInput : Derives Γ (implicationIntroductionInput Reln Dom p b R Old ParentCondition X Y Neg And Q Parent
      G H0 H1 Xq Yq Nq members Ante Consequent SourceImp ActualCode ActualParent images opened cv sv point)) :
    Derives Γ (implication test p.w p.z b G ActualParent) :=
  forcing_implication_introduction_with_support hZ Reln Dom p b R Old ParentCondition
    X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent SourceImp ActualCode ActualParent
    images opened cv sv point eBound eFree false hInput

/-- Native ZF replay of the source implication-introduction case from its
actual fresh opening. The selected runtime uses the same bound and current
free tables as that opening, and the input retains the original source
constructor and its actual compiler and substitution results. -/
theorem forcing_implication_introduction_kernel_certificate {k m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C f j b d Big R Old ParentCondition Bd Base Selected A1 A2 A3 K W
      X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent SourceImp ActualCode ActualParent : Fin m)
    (raw : Fin 16 → Fin m) (runtimeImages images : Fin 10 → Fin m)
    (Cr Refl Pre U0 : Fin 2 → Fin m) (P : Fin 2 → Fin 3 → Fin m)
    (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (opened : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv point : Fin 4 → Fin m) :
    let p : DensityFrame m := ⟨w,z,a,f,j,d,Big,Bd,Base,images 8,images 9,Selected,A1,A2,A3,K,W,
      A,B,C,raw,runtimeImages,Cr,Refl,Pre,U0,P,rows,layout⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((implicationIntroductionInput Reln Dom p b R Old ParentCondition X Y Neg And Q Parent
        G H0 H1 Xq Yq Nq members Ante Consequent SourceImp ActualCode ActualParent images opened cv sv point).imp
        (implication test w z b G ActualParent)).close)) := by
  dsimp only
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let p : DensityFrame m := ⟨w,z,a,f,j,d,Big,Bd,Base,images 8,images 9,Selected,A1,A2,A3,K,W,
    A,B,C,raw,runtimeImages,Cr,Refl,Pre,U0,P,rows,layout⟩
  let Input := implicationIntroductionInput Reln Dom p b R Old ParentCondition X Y Neg And Q Parent
    G H0 H1 Xq Yq Nq members Ante Consequent SourceImp ActualCode ActualParent images opened cv sv point
  exact forcing_implication_introduction (ZFContext.add (ZFContext.source_ZF m) Input) Reln Dom p
    b R Old ParentCondition X Y Neg And Q Parent G H0 H1 Xq Yq Nq members Ante Consequent SourceImp ActualCode
    ActualParent images opened cv sv point rfl rfl (.hyp (Or.inl rfl))


private def implicationIntroChildAtAnyTables {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j members Ante Consequent : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3
    (implicationIntroChild Reln Dom (old 3 w) (old 3 z) (old 3 a) (old 3 f) (old 3 j)
      (slot 3 0) (slot 3 1) (slot 3 2) (old 3 members) (old 3 Ante) (old 3 Consequent))

private theorem implicationIntroChildAtAnyTables_rename {k m l} (Reln : Formula (k+2))
    (Dom : Formula (k+1)) (w z a f j members Ante Consequent : Fin m) (r : Fin m → Fin l) :
    (implicationIntroChildAtAnyTables Reln Dom w z a f j members Ante Consequent).rename r =
      implicationIntroChildAtAnyTables Reln Dom (r w) (r z) (r a) (r f) (r j)
        (r members) (r Ante) (r Consequent) := by
  simp only [implicationIntroChildAtAnyTables, OriginalUniversalBlock.allMany_rename,
    implicationIntroChild_rename, lift_old, lift_slot, Option.map]


/-- The varying fields of the generated runtime. The source compiler and raw
preorder code stay fixed across the condition change. -/
private def implicationIntroRuntimeFrame {m} (p : DensityFrame m) (v : Fin 86 → Fin m) : DensityFrame m :=
  let scalar (i : Fin 8) := v (i.castAdd 78)
  { p with
    b := scalar 0
    Big := scalar 1
    R := scalar 2
    S := scalar 3
    T := scalar 4
    SOld := scalar 5
    SNew := scalar 6
    Extra := scalar 7
    images := fun i => v ((i.castAdd 68).natAdd 8)
    Cr := fun i => v (((i.castAdd 66).natAdd 10).natAdd 8)
    Refl := fun i => v ((((i.castAdd 64).natAdd 2).natAdd 10).natAdd 8)
    Pre := fun i => v (((((i.castAdd 62).natAdd 2).natAdd 2).natAdd 10).natAdd 8)
    U0 := fun i => v ((((((i.castAdd 60).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8)
    P := Fin.cases (fun i => v (((((((i.castAdd 57).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8)) (fun _ i => v ((((((((i.castAdd 54).natAdd 3).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8))
    rows := fun i => v (((((((((i.castAdd 6).natAdd 3).natAdd 3).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8)
    layout := fun i => v (((((((((i.natAdd 48).natAdd 3).natAdd 3).natAdd 2).natAdd 2).natAdd 2).natAdd 2).natAdd 10).natAdd 8) }

private def implicationIntroRuntimeValues {m} (p : DensityFrame m) : Fin 86 → Fin m :=
  let header : Fin 8 → Fin m :=
    Fin.cases p.b (Fin.cases p.Big (Fin.cases p.R (Fin.cases p.S (Fin.cases p.T
      (Fin.cases p.SOld (SyntaxAtomSyntax.two p.SNew p.Extra))))))
  Fin.addCases (motive := fun _ => Fin m) (header)
    (Fin.addCases (motive := fun _ => Fin m) (p.images)
    (Fin.addCases (motive := fun _ => Fin m) (p.Cr)
    (Fin.addCases (motive := fun _ => Fin m) (p.Refl)
    (Fin.addCases (motive := fun _ => Fin m) (p.Pre)
    (Fin.addCases (motive := fun _ => Fin m) (p.U0)
    (Fin.addCases (motive := fun _ => Fin m) (p.P 0)
    (Fin.addCases (motive := fun _ => Fin m) (p.P 1)
    (Fin.addCases (motive := fun _ => Fin m) (p.rows) (p.layout)))))))))

private theorem implicationIntroRuntimeFrame_values {m} (p q : DensityFrame m) :
    implicationIntroRuntimeFrame p (implicationIntroRuntimeValues q) =
      {p with
        b := q.b
        Big := q.Big
        R := q.R
        S := q.S
        T := q.T
        SOld := q.SOld
        SNew := q.SNew
        Extra := q.Extra
        images := q.images
        Cr := q.Cr
        Refl := q.Refl
        Pre := q.Pre
        U0 := q.U0
        P := q.P
        rows := q.rows
        layout := q.layout} := by
  have hp : (Fin.cases (q.P 0) (fun _ => q.P 1)) = q.P := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    have : j = 0 := Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
    subst j
    rfl
  simp only [implicationIntroRuntimeFrame, implicationIntroRuntimeValues, Fin.addCases_left, Fin.addCases_right, hp] <;> rfl

private def implicationIntroRuntimeChildPoint {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (members Ante Consequent : Fin m) (v : Fin 86 → Fin m) : Formula m :=
  let q := implicationIntroRuntimeFrame p v
  (q.runtime Reln).imp (implicationIntroChild Reln Dom q.w q.z q.a q.f q.j q.b q.T q.SNew
    members Ante Consequent (some (q.layout 3)))

private theorem implicationIntroRuntimeFrame_map {m l} (p : DensityFrame m)
    (v : Fin 86 → Fin m) (r : Fin m → Fin l) :
    (implicationIntroRuntimeFrame p v).map r = implicationIntroRuntimeFrame (p.map r) (r ∘ v) := by
  have hp : (fun i => r ∘ (implicationIntroRuntimeFrame p v).P i) =
      (implicationIntroRuntimeFrame (p.map r) (r ∘ v)).P := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  simp only [DensityFrame.map, implicationIntroRuntimeFrame] at hp ⊢
  rw [hp]
  rfl

private theorem implicationIntroRuntimeChildPoint_rename {k m l}
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (members Ante Consequent : Fin m) (v : Fin 86 → Fin m) (r : Fin m → Fin l) :
    (implicationIntroRuntimeChildPoint Reln Dom p members Ante Consequent v).rename r =
      implicationIntroRuntimeChildPoint Reln Dom (p.map r) (r members) (r Ante) (r Consequent) (r ∘ v) := by
  simp only [implicationIntroRuntimeChildPoint, Formula.rename, DensityFrame.runtime_rename,
    implicationIntroChild_rename, Option.map_some]
  let statement (q : DensityFrame l) := (q.runtime Reln).imp
    (implicationIntroChild Reln Dom q.w q.z q.a q.f q.j q.b q.T q.SNew
      (r members) (r Ante) (r Consequent) (some (q.layout 3)))
  exact congrArg statement (implicationIntroRuntimeFrame_map p v r)

/-- The child is required only under a valid runtime and a local proof of
that runtime's global background. -/
private def implicationIntroChildAtValidRuntime {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (members Ante Consequent : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 86 (implicationIntroRuntimeChildPoint Reln Dom (p.map (old 86))
    (old 86 members) (old 86 Ante) (old 86 Consequent) (slot 86))

private theorem implicationIntroChildAtValidRuntime_rename {k m l} (Reln : Formula (k+2))
    (Dom : Formula (k+1)) (p : DensityFrame m) (members Ante Consequent : Fin m) (r : Fin m → Fin l) :
    (implicationIntroChildAtValidRuntime Reln Dom p members Ante Consequent).rename r =
      implicationIntroChildAtValidRuntime Reln Dom (p.map r) (r members) (r Ante) (r Consequent) := by
  have hp : (p.map (old 86)).map (lift 86 r) = (p.map r).map (old 86) := by
    simp only [DensityFrame.map, Function.comp_def, lift_old]
  let body := implicationIntroRuntimeChildPoint Reln Dom (p.map (old 86))
    (old 86 members) (old 86 Ante) (old 86 Consequent) (slot 86)
  have hv : lift 86 r ∘ slot 86 = slot 86 := funext (lift_slot 86 r)
  have hb : body.rename (lift 86 r) = implicationIntroRuntimeChildPoint Reln Dom
      ((p.map r).map (old 86)) (old 86 (r members)) (old 86 (r Ante)) (old 86 (r Consequent)) (slot 86) := by
    simp only [body, implicationIntroRuntimeChildPoint_rename, hp, lift_old, hv]
  exact (OriginalUniversalBlock.allMany_rename 86 body r).trans (congrArg (OriginalUniversalBlock.allMany 86) hb)

private theorem implication_intro_child_at_valid_runtime {k m} {Γ : Context m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (members Ante Consequent : Fin m) (v : Fin 86 → Fin m)
    (h : Derives Γ (implicationIntroChildAtValidRuntime Reln Dom p members Ante Consequent)) :
    Derives Γ (implicationIntroRuntimeChildPoint Reln Dom p members Ante Consequent v) := by
  have hp : (p.map (old 86)).map (assign 86 v) = p := by
    cases p
    simp only [DensityFrame.map, Function.comp_def, assign_old]
  let body := implicationIntroRuntimeChildPoint Reln Dom (p.map (old 86))
    (old 86 members) (old 86 Ante) (old 86 Consequent) (slot 86)
  have hv : assign 86 v ∘ slot 86 = v := funext (assign_slot 86 v)
  have hb : body.rename (assign 86 v) = implicationIntroRuntimeChildPoint Reln Dom p members Ante Consequent v := by
    simp only [body, implicationIntroRuntimeChildPoint_rename, hp, assign_old, hv]
  exact of_eq hb (OriginalUniversalBlock.at_many 86 body v h)

private def implicationIntroRuntimeHypothesis {k m} (supported : Bool) (Reln : Formula (k+2))
    (Dom : Formula (k+1)) (p : DensityFrame m) (members Ante Consequent : Fin m) : Formula m :=
  if supported then implicationIntroChildAtValidRuntime Reln Dom p members Ante Consequent
  else implicationIntroChildAtAnyTables Reln Dom p.w p.z p.a p.f p.j members Ante Consequent

private theorem forcing_implication_introduction_from_runtime_using {k m} {Γ : Context m}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p)
    (members Ante Consequent X Y SourceImp ActualCode ActualParent : Fin m)
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Consequent Y))
    (hSource : Derives Γ (formulaCode p.w SourceImp p.a p.z))
    (hImp : Derives Γ (binaryCode 2 p.w Ante Consequent SourceImp))
    (hCompile : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a SourceImp ActualCode))
    (hAt : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b ActualCode ActualParent))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j
      p.b p.T p.SOld (p.layout 3) members Ante))
    (supported : Bool)
    (hIH : Derives Γ (implicationIntroRuntimeHypothesis supported Reln Dom p members Ante Consequent)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) ActualParent) := by
  let out := implication test p.w p.z p.b (p.layout 3) ActualParent
  have hBound := Derives.conjL (FormulaCodeProperties.guards p.w SourceImp p.a p.z hSource)
  have hLogical := ForcingCodeBinary.binary h.zf 2 Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C
    SourceImp ActualCode Ante Consequent X Y h.omega hBound h.first h.second h.third hImp hCompile hX hY
  refine eliminate_objects h.zf 2 (fun r v =>
    (ForcingNegCode.compiled Reln (r p.w) (r p.a) (r p.A) (r p.f) (r p.j) (r Y) (v 0)).conj
      ((FormulaCodeConstructSyntax.typedAt 2 5 (r p.w) (SyntaxAtomSyntax.two (r X) (v 0)) (v 1)
        (r p.a) (r p.f)).conj
        (ForcingNegCode.compiled Reln (r p.w) (r p.a) (r p.A) (r p.f) (r p.j) (v 1) (r ActualCode))))
    hLogical out ?_
  intro l Δ r v hZ1 lift hBinary
  let pr := p.map r
  have hNegAnd := Derives.conjR (.conjR hBinary)
  refine eliminate_objects hZ1 5 (fun s c => ForcingNegCode.data Reln (s pr.w) (s pr.a) (s pr.A) (s pr.f)
    (s pr.j) (s (v 1)) (s (r ActualCode)) c) (.conjR hNegAnd) (out.rename r) ?_
  intro l1 Δ1 s cv hZ2 move hCompiler
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 4 (fun u sv => ForcingNegCode.shellData (u (e p.w)) (u (e p.a)) (u (e p.A))
    (u (e p.f)) (u (cv 3)) (u (cv 4)) (u (cv 2)) (u (e ActualCode)) sv)
    (.conjR (.conjR (.conjR (.conjR hCompiler)))) (out.rename e) ?_
  intro l2 Δ2 u sv hZ3 finish hShell
  let ρ := u ∘ e
  have carry2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e u) (finish (carry hF))
  have h2 := h.map ρ hZ3 carry2
  have liftBinary {F : Formula l} (hF : Derives Δ F) : Derives Δ2 (F.rename (u ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp F s u) (finish (move hF))
  have hNeg := of_eq (ForcingNegCode.compiled_rename _ _ _ _ _ _ _ _ (u ∘ s)) (liftBinary (.conjL hBinary))
  have hAnd0 : Derives Δ (binaryCode 0 (r p.w) (r X) (v 0) (v 1)) := .conjL (.conjL (.conjR hBinary))
  have hAnd := of_eq (binaryCode_rename _ _ _ _ _ (u ∘ s)) (liftBinary hAnd0)
  have hCompiler2 := of_eq (ForcingNegCode.data_rename Reln _ _ _ _ _ _ _ cv u) (finish hCompiler)
  have hXT := ForcingCodeRecursion.target_type Reln Dom p.w p.z p.f p.j p.a Ante X hX
  have hYT := ForcingCodeRecursion.target_type Reln Dom p.w p.z p.f p.j p.a Consequent Y hY
  refine of_eq (SourceAlgebra.rename_comp out e u).symm ?_
  refine with_reverse_opening_from_runtime h2 (ρ X) (ρ Y) (u (s (v 0))) (u (s (v 1)))
    (ρ ActualCode) (ρ ActualParent) (u ∘ cv) sv
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hXT))
    (of_eq (formulaCode_rename _ _ _ _ ρ) (carry2 hYT))
    hNeg hAnd hCompiler2 hShell (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (carry2 hAt))
    (out.rename ρ) ?_
  intro l3 Δ3 t d Next Bd Base Selected W Condition H0 H1 Xq Yq Nq images runtimeImages opened point
    Cr Refl Pre U0 P rows layout hZ4 advance _ hRuntime hInputs
  let σ := t ∘ ρ
  let frame : DensityFrame l3 := ⟨σ p.w,σ p.z,σ p.a,σ p.f,σ p.j,d,Next,Bd,Base,images 8,images 9,Selected,
    σ p.A1,σ p.A2,σ p.A3,σ p.K,W,σ p.A,σ p.B,σ p.C,σ ∘ p.raw,runtimeImages,Cr,Refl,Pre,U0,P,rows,layout⟩
  have lift3 {F : Formula m} (hF : Derives Γ F) : Derives Δ3 (F.rename σ) :=
    of_eq (SourceAlgebra.rename_comp F ρ t) (advance (carry2 hF))
  have hChild : Derives Δ3 (implicationIntroChild Reln Dom frame.w frame.z frame.a frame.f frame.j
      frame.b frame.T frame.SNew (σ members) (σ Ante) (σ Consequent)
        (if supported then some (frame.layout 3) else none)) := by
    cases supported
    · let tables : Fin 3 → Fin l3 := Fin.cases d (SyntaxAtomSyntax.two (images 8) Selected)
      have hIH3 := of_eq (implicationIntroChildAtAnyTables_rename Reln Dom _ _ _ _ _ _ _ _ σ) (lift3 hIH)
      exact of_eq (by simp only [implicationIntroChild_rename, assign_old, assign_slot]; rfl)
        (OriginalUniversalBlock.at_many 3 _ tables hIH3)
    · have hIH3 := of_eq (implicationIntroChildAtValidRuntime_rename Reln Dom p members Ante Consequent σ)
        (lift3 hIH)
      have hPoint := implication_intro_child_at_valid_runtime Reln Dom (p.map σ) (σ members) (σ Ante)
        (σ Consequent) (implicationIntroRuntimeValues frame) hIH3
      have same : implicationIntroRuntimeFrame (p.map σ) (implicationIntroRuntimeValues frame) = frame :=
        (implicationIntroRuntimeFrame_values (p.map σ) frame).trans (by rfl)
      simp only [implicationIntroRuntimeChildPoint, same] at hPoint
      exact .impE hPoint hRuntime
  have hOpening := Derives.conjI hRuntime (.conjI hInputs
    (.conjI (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ σ) (lift3 hX))
      (.conjI (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ σ) (lift3 hY))
        (.conjI (of_eq (forcedPremisesAt_rename Reln Dom false _ _ _ _ _ _ _ _ _ _ _ σ) (lift3 hOld)) hChild))))
  refine of_eq (SourceAlgebra.rename_comp out ρ t).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ σ).symm ?_
  refine forcing_implication_introduction_with_support hZ4 Reln Dom frame (σ p.b) (σ p.T) (σ p.SOld) Condition
    (σ X) (σ Y) (t (u (s (v 0)))) (t (u (s (v 1)))) (σ ActualCode) (σ ActualParent)
    (σ (p.layout 3)) H0 H1 Xq Yq Nq (σ members) (σ Ante) (σ Consequent)
    (σ SourceImp) (σ ActualCode) (σ ActualParent) images opened (t ∘ u ∘ cv) (t ∘ sv) point rfl rfl supported ?_
  exact .conjI hOpening
    (.conjI (of_eq (successor_rename _ _ σ) (lift3 h.second))
      (.conjI (of_eq (successor_rename _ _ σ) (lift3 h.third))
        (.conjI (of_eq (formulaCode_rename _ _ _ _ σ) (lift3 hSource))
          (.conjI (of_eq (binaryCode_rename _ _ _ _ _ σ) (lift3 hImp))
            (.conjI (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ σ) (lift3 hCompile))
              (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ σ) (lift3 hAt)))))))

/-- Replay the original implication-introduction rule from the common runtime
and its actual source compilation. The normalized compiler records and the
selected runtime are opened internally. -/
theorem forcing_implication_introduction_from_runtime {k m} {Γ : Context m}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p)
    (members Ante Consequent X Y SourceImp ActualCode ActualParent : Fin m)
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Consequent Y))
    (hSource : Derives Γ (formulaCode p.w SourceImp p.a p.z))
    (hImp : Derives Γ (binaryCode 2 p.w Ante Consequent SourceImp))
    (hCompile : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a SourceImp ActualCode))
    (hAt : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b ActualCode ActualParent))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j
      p.b p.T p.SOld (p.layout 3) members Ante))
    (hIH : Derives Γ (implicationIntroChildAtAnyTables Reln Dom p.w p.z p.a p.f p.j members Ante Consequent)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) ActualParent) :=
  forcing_implication_introduction_from_runtime_using h members Ante Consequent X Y SourceImp ActualCode ActualParent
    hX hY hSource hImp hCompile hAt hOld false hIH

/-- Replay impI using only the consequent hypothesis at valid runtimes. -/
theorem forcing_implication_introduction_at_valid_runtime {k m} {Γ : Context m}
    {Reln : Formula (k+2)} {Dom : Formula (k+1)} {p : DensityFrame m}
    (h : DensityInputs Γ Reln p)
    (members Ante Consequent X Y SourceImp ActualCode ActualParent : Fin m)
    (hX : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X))
    (hY : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Consequent Y))
    (hSource : Derives Γ (formulaCode p.w SourceImp p.a p.z))
    (hImp : Derives Γ (binaryCode 2 p.w Ante Consequent SourceImp))
    (hCompile : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a SourceImp ActualCode))
    (hAt : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b ActualCode ActualParent))
    (hOld : Derives Γ (forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j
      p.b p.T p.SOld (p.layout 3) members Ante))
    (hIH : Derives Γ (implicationIntroChildAtValidRuntime Reln Dom p members Ante Consequent)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) ActualParent) :=
  forcing_implication_introduction_from_runtime_using h members Ante Consequent X Y SourceImp ActualCode ActualParent
    hX hY hSource hImp hCompile hAt hOld true hIH

private def implicationIntroductionRuntimeInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (members Ante Consequent X Y SourceImp ActualCode ActualParent : Fin m) (supported : Bool := false) : Formula m :=
  [ p.runtime Reln,
    successor p.A p.a,
    successor p.B p.A,
    successor p.C p.B,
    ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Ante X,
    ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a Consequent Y,
    formulaCode p.w SourceImp p.a p.z,
    binaryCode 2 p.w Ante Consequent SourceImp,
    ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a SourceImp ActualCode,
    substituted p.w p.T p.SOld p.a p.f p.z p.b ActualCode ActualParent,
    forcedPremisesAt Reln Dom false p.w p.z p.a p.f p.j p.b p.T p.SOld (p.layout 3) members Ante
  ].foldr Formula.conj (implicationIntroRuntimeHypothesis supported Reln Dom p members Ante Consequent)

private theorem forcing_implication_introduction_runtime_kernel_certificate_using {k m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C
      members Ante Consequent X Y SourceImp ActualCode ActualParent : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) (supported : Bool) :
    let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
      raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((implicationIntroductionRuntimeInput Reln Dom p members Ante Consequent
        X Y SourceImp ActualCode ActualParent supported).imp (implication test w z b (layout 3) ActualParent)).close)) := by
  dsimp only
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
    raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
  let Input := implicationIntroductionRuntimeInput Reln Dom p members Ante Consequent X Y SourceImp ActualCode ActualParent supported
  have h0 : Derives (Context.add Input (Source.SetLanguage.ZF.at m)) Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have h7 := Derives.conjR h6
  have h8 := Derives.conjR h7
  have h9 := Derives.conjR h8
  have h10 := Derives.conjR h9
  have runtime := DensityInputs.of_runtime (p := p) (ZFContext.add (ZFContext.source_ZF m) Input)
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3)
  exact forcing_implication_introduction_from_runtime_using runtime members Ante Consequent X Y SourceImp ActualCode ActualParent
    (.conjL h4) (.conjL h5) (.conjL h6) (.conjL h7) (.conjL h8) (.conjL h9) (.conjL h10) supported (.conjR h10)

/-- Native ZF replay of the source implication-introduction rule using its
actual compiled implication and the common original forcing runtime. -/
theorem forcing_implication_introduction_runtime_kernel_certificate {k m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C
      members Ante Consequent X Y SourceImp ActualCode ActualParent : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
      raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((implicationIntroductionRuntimeInput Reln Dom p members Ante Consequent
        X Y SourceImp ActualCode ActualParent).imp (implication test w z b (layout 3) ActualParent)).close)) :=
  forcing_implication_introduction_runtime_kernel_certificate_using Reln Dom w z a f j b Big R S T SOld SNew
    A1 A2 A3 K Extra A B C members Ante Consequent X Y SourceImp ActualCode ActualParent
    raw images Cr Refl Pre U0 P rows layout false

/-- Native ZF replay of the source rule at the actual supported runtime. -/
theorem forcing_implication_introduction_valid_runtime_kernel_certificate {k m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a f j b Big R S T SOld SNew A1 A2 A3 K Extra A B C
      members Ante Consequent X Y SourceImp ActualCode ActualParent : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m) :
    let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,SOld,SNew,A1,A2,A3,K,Extra,A,B,C,
      raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((implicationIntroductionRuntimeInput Reln Dom p members Ante Consequent
        X Y SourceImp ActualCode ActualParent true).imp (implication test w z b (layout 3) ActualParent)).close)) :=
  forcing_implication_introduction_runtime_kernel_certificate_using Reln Dom w z a f j b Big R S T SOld SNew
    A1 A2 A3 K Extra A B C members Ante Consequent X Y SourceImp ActualCode ActualParent
    raw images Cr Refl Pre U0 P rows layout true


/-- The actual open native formula is reified, compiled and evaluated at
the current condition's table before its predecessor hypothesis is used. -/
private def proofNodeForcingQuery {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (node n N C Q : Fin m) : Formula m :=
  (RawCodeFieldSyntax.field p.w node p.z p.a).conj
    ((ProofSubstitutionProjectionSyntax.atOne p.w node n).conj
      ((ForcingOpenCode.reified p.w p.z p.a n N).conj
        ((p.compiled Reln Dom N C).conj (substituted p.w p.T p.SOld p.a p.f p.z p.b C Q))))

private def proofNodeForcingPoint {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (node n N C Q : Fin m) : Formula m :=
  (proofNodeForcingQuery Reln Dom p node n N C Q).imp
    (implication test p.w p.z p.b (p.layout 3) Q)

private theorem proofNodeForcingPoint_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (node n N C Q : Fin m) (r : Fin m → Fin l) :
    (proofNodeForcingPoint Reln Dom p node n N C Q).rename r =
      proofNodeForcingPoint Reln Dom (p.map r) (r node) (r n) (r N) (r C) (r Q) := by
  simp only [proofNodeForcingPoint, proofNodeForcingQuery, Formula.rename, RawCodeFieldSyntax.field_rename,
    ProofSubstitutionProjectionSyntax.atOne_rename, ForcingOpenCode.reified_rename, p.compiled_rename,
    substituted_rename, implication_rename, DensityFrame.map, Function.comp_apply]

private def proofNodeForcingAt {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (node : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 4 (proofNodeForcingPoint Reln Dom (p.map (old 4))
    (old 4 node) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3))

private theorem proofNodeForcingAt_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (node : Fin m) (r : Fin m → Fin l) :
    (proofNodeForcingAt Reln Dom p node).rename r = proofNodeForcingAt Reln Dom (p.map r) (r node) := by
  have hp : (p.map (old 4)).map (lift 4 r) = (p.map r).map (old 4) := by
    simp only [DensityFrame.map, Function.comp_def, lift_old]
  simp only [proofNodeForcingAt, OriginalUniversalBlock.allMany_rename, proofNodeForcingPoint_rename,
    hp, lift_old, lift_slot]

private theorem proof_node_forcing_at {k m} {Γ : Context m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m)
    (node n N C Q : Fin m) (h : Derives Γ (proofNodeForcingAt Reln Dom p node)) :
    Derives Γ (proofNodeForcingPoint Reln Dom p node n N C Q) := by
  let v : Fin 4 → Fin m := Fin.cases n (Fin.cases N (SyntaxAtomSyntax.two C Q))
  have hp : (p.map (old 4)).map (assign 4 v) = p := by
    cases p
    simp only [DensityFrame.map, Function.comp_def, assign_old]
  exact of_eq (by simp only [proofNodeForcingPoint_rename, hp, assign_old, assign_slot]; rfl)
    (OriginalUniversalBlock.at_many 4 _ v h)

private theorem with_proof_node_query {k m} {Γ : Context m}
    {Reln : Formula (k+2)} (Dom : Formula (k+1)) {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (n : Fin m) (hn : Derives Γ (formulaCode p.w n p.z p.a)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (N C Q : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ForcingOpenCode.reified (r p.w) (r p.z) (r p.a) (r n) N) →
      Derives Δ ((p.map r).compiled Reln Dom N C) →
      Derives Δ (substituted (r p.w) (r p.T) (r p.SOld) (r p.a) (r p.f) (r p.z) (r p.b) C Q) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have reify := ForcingOpenCode.reify_total h.zf p.w p.z p.a n h.omega hn
  refine eliminate_objects h.zf 1 (fun r x => ForcingOpenCode.reified (r p.w) (r p.z) (r p.a) (r n) (x 0))
    reify out ?_
  intro l Δ r x hZ1 lift hr
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  have hN := ForcingOpenCode.reified_type pr.w pr.z pr.a (r n) (x 0) hr
  have hTotal := ForcingCodeTotal.total hZ1 Reln Dom pr.w pr.z pr.f pr.j pr.a (x 0)
    h1.omega h1.zero h1.free h1.selected hN
  refine eliminate_objects hZ1 1 (fun s c => (pr.map s).compiled Reln Dom (s (x 0)) (c 0))
    hTotal (out.rename r) ?_
  intro l1 Δ1 s c hZ2 move hc
  let e := s ∘ r
  let pe := p.map e
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have h2 := h.map e hZ2 carry
  have hAux := Derives.conjR h2.runtime
  have hT := Derives.conjL hAux
  have hOld := Derives.conjL (.conjR (.conjR hAux))
  have hCT := ForcingCodeRecursion.target_type Reln Dom pe.w pe.z pe.f pe.j pe.a (s (x 0)) (c 0) hc
  have hQuery := SyntaxMixedFormulaOutputInduction.actual_exists hZ2 pe.w pe.T pe.SOld pe.a pe.f pe.z pe.b
    (c 0) h2.omega (.conjI hCT (.conjI hT (ForcingReflexiveImages.target_type _ _ _ _ _ _ _ _ hOld)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 1 (fun t q => substituted (t pe.w) (t pe.T) (t pe.SOld) (t pe.a) (t pe.f)
    (t pe.z) (t pe.b) (t (c 0)) (q 0)) hQuery (out.rename e) ?_
  intro l2 Δ2 t q hZ3 finish hq
  let ρ := t ∘ e
  have lift2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e t) (finish (carry hF))
  have hR2 := of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (finish (move hr)))
  have hC2 := of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ t) (finish hc)
  exact of_eq (SourceAlgebra.rename_comp out e t).symm
    (use ρ (t (s (x 0))) (t (c 0)) (q 0) hZ3 lift2 hR2 hC2 hq)

private theorem forcing_mp_from_actual_queries {k m} {Γ : Context m}
    {Reln : Formula (k+2)} (Dom : Formula (k+1)) {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (same : p.SOld = p.SNew) (nX nY nI NX NY NI X Y I Xq Yq Iq : Fin m)
    (hImp : Derives Γ (binaryCode 2 p.w nX nY nI))
    (hRX : Derives Γ (ForcingOpenCode.reified p.w p.z p.a nX NX))
    (hRY : Derives Γ (ForcingOpenCode.reified p.w p.z p.a nY NY))
    (hRI : Derives Γ (ForcingOpenCode.reified p.w p.z p.a nI NI))
    (hX : Derives Γ (p.compiled Reln Dom NX X)) (hY : Derives Γ (p.compiled Reln Dom NY Y))
    (hI : Derives Γ (p.compiled Reln Dom NI I))
    (hXq : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b X Xq))
    (hYq : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Y Yq))
    (hIq : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b I Iq))
    (pX : Derives Γ (implication test p.w p.z p.b (p.layout 3) Xq))
    (pI : Derives Γ (implication test p.w p.z p.b (p.layout 3) Iq)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) Yq) := by
  have sourceImp := ForcingOpenCode.reified_binary h.zf 2 p.w p.z p.a nI nX nY NI NX NY h.omega hImp hRI hRX hRY
  have hNX := ForcingOpenCode.reified_type p.w p.z p.a nX NX hRX
  have hNY := ForcingOpenCode.reified_type p.w p.z p.a nY NY hRY
  have hNI := ForcingOpenCode.reified_type p.w p.z p.a nI NI hRI
  have codeImp := ForcingCodeBinary.binary h.zf 2 Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C NI I NX NY X Y h.omega
    (.conjL (FormulaCodeProperties.guards _ _ _ _ hNI)) h.first h.second h.third sourceImp hI hX hY
  exact force_implication_forward_from_runtime h Dom NX NY X Y I Iq Xq Yq hNX hNY hX hY codeImp hIq
    (same ▸ hXq) pI pX (same ▸ hYq)

private theorem forcing_mp_from_specification {k m} {Γ : Context m}
    {Reln : Formula (k+2)} (Dom : Formula (k+1)) {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (same : p.SOld = p.SNew) (nX nY NY Y Yq left right : Fin m)
    (hs : Derives Γ (ProofMPAllQueries.specification p.w p.z
      (Fin.cases p.a (Fin.cases nY (Fin.cases left (SyntaxAtomSyntax.two right nX))))))
    (hRY : Derives Γ (ForcingOpenCode.reified p.w p.z p.a nY NY))
    (hY : Derives Γ (p.compiled Reln Dom NY Y))
    (hYq : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Y Yq))
    (leftIH : Derives Γ (proofNodeForcingAt Reln Dom p left))
    (rightIH : Derives Γ (proofNodeForcingAt Reln Dom p right)) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) Yq) := by
  let out := implication test p.w p.z p.b (p.layout 3) Yq
  have types := Derives.conjL hs
  have metadata := Derives.conjR hs
  have hX : Derives Γ (formulaCode p.w nX p.z p.a) := .conjR types
  have hY0 : Derives Γ (formulaCode p.w nY p.z p.a) := .conjL types
  have hLeftScope : Derives Γ (RawCodeFieldSyntax.field p.w left p.z p.a) := .conjL metadata
  have hLeft : Derives Γ (ProofSubstitutionProjectionSyntax.atOne p.w left nX) := .conjL (.conjR metadata)
  have hRightScope : Derives Γ (RawCodeFieldSyntax.field p.w right p.z p.a) := .conjL (.conjR (.conjR metadata))
  refine eliminate_objects h.zf 1 (fun r v => (binaryCode 2 (r p.w) (r nX) (r nY) (v 0)).conj
    (ProofSubstitutionProjectionSyntax.atOne (r p.w) (r right) (v 0)))
    (.conjR (.conjR (.conjR metadata))) out ?_
  intro l Δ r v hZ1 lift hRight
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  have hX1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hX)
  have hY1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hY0)
  have hI1 := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ1 pr.w pr.z pr.a (r nX) (r nY)
    (v 0) h1.omega (.conjL hRight))) (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ hX1)) (.conjI hX1 hY1))
  refine with_proof_node_query Dom h1 (r nX) hX1 (out.rename r) ?_
  intro l1 Δ1 s NX X Xq hZ2 move hRX hCX hQX
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  let pe := p.map e
  have h2 := h.map e hZ2 carry
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_proof_node_query Dom h2 (s (v 0)) (of_eq (formulaCode_rename _ _ _ _ s) (move hI1)) (out.rename e) ?_
  intro l2 Δ2 t NI I Iq hZ3 finish hRI hCI hQI
  let ρ := t ∘ e
  let frame := p.map ρ
  have lift2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e t) (finish (carry hF))
  have fromRight {F : Formula l} (hF : Derives Δ F) : Derives Δ2 (F.rename (t ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp F s t) (finish (move hF))
  have h3 := h.map ρ hZ3 lift2
  have hRX3 := of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ t) (finish hRX)
  have hCX3 := of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ t) (finish hCX)
  have hQX3 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (finish hQX)
  have child (node n N C Q : Fin l2)
      (ih : Derives Δ2 (proofNodeForcingAt Reln Dom frame node))
      (scope : Derives Δ2 (RawCodeFieldSyntax.field frame.w node frame.z frame.a))
      (payload : Derives Δ2 (ProofSubstitutionProjectionSyntax.atOne frame.w node n))
      (hr : Derives Δ2 (ForcingOpenCode.reified frame.w frame.z frame.a n N))
      (hc : Derives Δ2 (frame.compiled Reln Dom N C))
      (hq : Derives Δ2 (substituted frame.w frame.T frame.SOld frame.a frame.f frame.z frame.b C Q)) :=
    Derives.impE (proof_node_forcing_at Reln Dom frame node n N C Q ih)
      (.conjI scope (.conjI payload (.conjI hr (.conjI hc hq))))
  have pX := child (ρ left) (ρ nX) (t NX) (t X) (t Xq)
    (of_eq (proofNodeForcingAt_rename Reln Dom p left ρ) (lift2 leftIH))
    (of_eq (RawCodeFieldSyntax.field_rename _ _ _ _ ρ) (lift2 hLeftScope))
    (of_eq (ProofSubstitutionProjectionSyntax.atOne_rename _ _ _ ρ) (lift2 hLeft))
    hRX3 hCX3 hQX3
  have pI := child (ρ right) (t (s (v 0))) NI I Iq
    (of_eq (proofNodeForcingAt_rename Reln Dom p right ρ) (lift2 rightIH))
    (of_eq (RawCodeFieldSyntax.field_rename _ _ _ _ ρ) (lift2 hRightScope))
    (of_eq (ProofSubstitutionProjectionSyntax.atOne_rename _ _ _ (t ∘ s)) (fromRight (.conjR hRight)))
    hRI hCI hQI
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (implication_rename test _ _ _ _ _ ρ).symm ?_
  exact forcing_mp_from_actual_queries Dom h3 (congrArg ρ same)
    (ρ nX) (ρ nY) (t (s (v 0))) (t NX) (ρ NY) NI (t X) (ρ Y) I (t Xq) (ρ Yq) Iq
    (of_eq (binaryCode_rename _ _ _ _ _ (t ∘ s)) (fromRight (.conjL hRight)))
    hRX3 (of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ ρ) (lift2 hRY)) hRI
    hCX3 (of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ ρ) (lift2 hY)) hCI
    hQX3 (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ ρ) (lift2 hYq)) hQI pX pI



private theorem checked_node_specification {arity m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (test : Formula 1) (kind : Fin 6) (w z node : Fin m) (env : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hCtor : Derives Γ (SyntaxNodeSyntax.constructor arity kind.val w env node))
    (hTable : Derives Γ (ProofAllNodeSyntax.table test w node)) :
    Derives Γ ((ProofAllNodeSyntax.specificationNodes test w z node)[kind.val]'(by exact kind.isLt)) := by
  have choices := Derives.impE (.conjL (ProofAllNodes.table_iff test hZ w z node hw hz)) hTable
  apply ProofTreeRootSyntax.disjoin_elim (ProofAllNodeSyntax.specificationNodes test w z node) _ choices
  intro alt hAlt
  let out := (ProofAllNodeSyntax.specificationNodes test w z node)[kind.val]'(by exact kind.isLt)
  have reject (k : Nat) (data : ∀ {l}, (Fin m → Fin l) → (Fin k → Fin l) → Formula l)
      (h : Derives (Context.add alt Γ) (existsMany k (data (old k) (slot k))))
      (bad : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin k → Fin l),
        ZFContext.Evidence Δ → Derives Δ (omega (r w)) →
        Derives Δ (SyntaxNodeSyntax.constructor arity kind.val (r w) (r ∘ env) (r node)) →
        Derives Δ (data r v) → Derives Δ .bot) : Derives Γ (alt.imp out) := by
    apply Derives.impI
    refine eliminate_objects (ZFContext.add hZ alt) k data h out ?_
    intro l Δ r v hZ1 lift hData
    exact .botE (bad r v hZ1 (of_eq (omega_rename _ r) (lift (add hw alt)))
      (of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ r) (lift (add hCtor alt))) hData)
  simp only [ProofAllNodeSyntax.specificationNodes, List.mem_cons, List.not_mem_nil, or_false] at hAlt
  rcases hAlt with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases same : kind = 0
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 0 := fun e => same (Fin.ext e)
      refine reject 3 (fun r v => ProofLogicalNodeSyntax.normalizedMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      exact SyntaxConstructors.disjoint hZ1 arity 3 kind.val 0 different (r w) (r ∘ env) v (r node)
         hw1 ctor (.conjL (.conjR hV))
  · by_cases same : kind = 1
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 1 := fun e => same (Fin.ext e)
      refine reject 3 (fun r v => ProofTheoryNodeSyntax.normalizedMatrix test (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      exact SyntaxConstructors.disjoint hZ1 arity 3 kind.val 1 different (r w) (r ∘ env) v (r node)
         hw1 ctor (.conjL (.conjR hV))
  · by_cases same : kind = 2
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 2 := fun e => same (Fin.ext e)
      refine reject 5 (fun r v => ProofMPNodeSyntax.specificationMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      have other := Derives.impE (.conjL (ProofMPBounds.head_constructor_iff hZ1 (r w) (r node) v
        hw1 (.conjL hV))) (.conjL (.conjR hV))
      exact SyntaxConstructors.disjoint hZ1 arity 4 kind.val 2 different (r w) (r ∘ env) (fun i => v i.castSucc) (r node)
        hw1 ctor other
  · by_cases same : kind = 3
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 3 := fun e => same (Fin.ext e)
      refine reject 4 (fun r v => ProofForallNode.normalizedMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      refine eliminate_objects hZ1 1
         (fun s q => ProofForallHead.atQuantifier (s (r w)) (s (r node)) (q 0) (s ∘ v))
         (.conjL (.conjR hV)) .bot ?_
      intro l1 Δ1 s q hZ2 lift hHead
      exact SyntaxConstructors.disjoint hZ2 arity 3 kind.val 3 different (s (r w)) (s ∘ r ∘ env)
         (ProofForallHead.fields (s ∘ v) (q 0)) (s (r node)) (of_eq (omega_rename _ s) (lift hw1))
         (of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ s) (lift ctor)) (.conjR hHead)
  · by_cases same : kind = 4
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 4 := fun e => same (Fin.ext e)
      refine reject 4 (fun r v => ProofStrengtheningNodeSyntax.specificationMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      have other := Derives.impE (.conjL (ProofStrengtheningBounds.head_constructor_iff hZ1 (r w) (r node) v
         hw1 (.conjL hV))) (.conjL (.conjR hV))
      exact SyntaxConstructors.disjoint hZ1 arity 3 kind.val 4 different (r w) (r ∘ env) (fun i => v i.castSucc) (r node)
         hw1 ctor other
  · by_cases same : kind = 5
    · subst kind
      exact .impI (.hyp (Or.inl rfl))
    · have different : kind.val ≠ 5 := fun e => same (Fin.ext e)
      refine reject 6 (fun r v => ProofSubstitutionNodeSyntax.specificationMatrix (r w) (r z) (r node) v)
        (.hyp (Or.inl rfl)) ?_
      intro l Δ r v hZ1 hw1 ctor hV
      have other := Derives.impE (.conjL (ProofSubstitutionBounds.head_constructor_iff hZ1 (r w) (r node) v
         hw1 (.conjL hV))) (.conjL (.conjR hV))
      exact SyntaxConstructors.disjoint hZ1 arity 5 kind.val 5 different (r w) (r ∘ env) (fun i => v i.castSucc) (r node)
         hw1 ctor other

private theorem replace_mp_specification_field {m} {Γ : Context m}
    (w z : Fin m) (env : Fin 5 → Fin m) (i : Fin 5) (y : Fin m)
    (he : Derives Γ (.equal (env i) y)) (hs : Derives Γ (ProofMPAllQueries.specification w z env)) :
    Derives Γ (ProofMPAllQueries.specification w z (fun j => if j = i then y else env j)) := by
  let P := ProofMPAllQueries.specification w.castSucc z.castSucc
    (fun j => if j = i then Fin.last m else (env j).castSucc)
  have atField (v : Fin m) : P.instantiate v =
      ProofMPAllQueries.specification w z (fun j => if j = i then v else env j) := by
    simp only [P, Formula.instantiate, ProofMPAllQueries.specification_rename, Fin.lastCases_castSucc, id_eq]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]
  have same : (fun j => if j = i then env i else env j) = env := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have h0 : Derives Γ (P.instantiate (env i)) := of_eq ((atField _).trans (congrArg _ same)).symm hs
  exact of_eq (atField y) (.eqSubst P he h0)

private theorem mp_tree_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z code a n : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 4 2 w env code))
    (ha : Derives Γ (RawCodeFieldSyntax.field w code z a))
    (hn : Derives Γ (ProofSubstitutionProjectionSyntax.atOne w code n)) :
    Derives Γ ((Formula.equal (env 0) a).conj (.equal (env 1) n)) := by
  have zero := Derives.impE (.conjL (RawCodeFieldAtConstructor.constructor_at hZ 4 2 w env code 0 z a hw hc hz)) ha
  have one : Derives Γ (.equal n (env 1)) := by
    refine eliminate_objects hZ 1 (fun r v => (SyntaxNumeralSyntax.numeral 1 (v 0)).conj
      (RawCodeFieldSyntax.field (r w) (r code) (v 0) (r n))) hn (.equal n (env 1)) ?_
    intro l Δ r v hZ1 lift h1
    exact .impE (.conjL (RawCodeFieldAtConstructor.constructor_at hZ1 4 2 (r w) (r ∘ env) (r code) 1
      (v 0) (r n) (of_eq (omega_rename _ r) (lift hw))
      (of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ r) (lift hc)) (.conjL h1))) (.conjR h1)
  exact .conjI (eq_symm zero) (eq_symm one)

/-- Replay a checked original MP row using its actual structural predecessor
nodes and their formula fields. -/
private theorem forcing_modus_ponens_at_tree_node {k m} {Γ : Context m} {Reln : Formula (k+2)}
    (Dom : Formula (k+1)) {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (same : p.SOld = p.SNew) (target : Bool) (node n NY Y Yq : Fin m) (children : Fin 4 → Fin m)
    (hCtor : Derives Γ (SyntaxNodeSyntax.constructor 4 2 p.w children node))
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) p.w node))
    (hScope : Derives Γ (RawCodeFieldSyntax.field p.w node p.z p.a))
    (hField : Derives Γ (ProofSubstitutionProjectionSyntax.atOne p.w node n))
    (hRY : Derives Γ (ForcingOpenCode.reified p.w p.z p.a n NY))
    (hY : Derives Γ (p.compiled Reln Dom NY Y))
    (hYq : Derives Γ (substituted p.w p.T p.SOld p.a p.f p.z p.b Y Yq))
    (leftIH : Derives Γ (proofNodeForcingAt Reln Dom p (children 2)))
    (rightIH : Derives Γ (proofNodeForcingAt Reln Dom p (children 3))) :
    Derives Γ (implication test p.w p.z p.b (p.layout 3) Yq) := by
  let out := implication test p.w p.z p.b (p.layout 3) Yq
  have hFields := mp_tree_fields h.zf p.w p.z node p.a n children h.omega h.zero hCtor hScope hField
  have hSpec := checked_node_specification h.zf (OriginalAxiomCodeTest.test target) 2 p.w p.z node children
    h.omega h.zero hCtor hTable
  refine eliminate_objects h.zf 5 (fun r v => ProofMPNodeSyntax.specificationMatrix (r p.w) (r p.z) (r node) v)
    hSpec out ?_
  intro l Δ r v hZ1 lift h1
  let pr := p.map r
  have h2 := h.map r hZ1 lift
  have actual := Derives.impE (.conjL (ProofMPBounds.head_constructor_iff hZ1 pr.w (r node) v h2.omega (.conjL h1)))
    (.conjL (.conjR h1))
  have ctor := of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ r) (lift hCtor)
  have align (i : Fin 4) : Derives Δ (.equal (v i.castSucc) (r (children i))) :=
    SyntaxNodeInjective.constructor_input_eq hZ1 4 2 2 pr.w (fun i => v i.castSucc) (r ∘ children)
      (r node) i h2.omega actual ctor
  have fields : Derives Δ ((Formula.equal (r (children 0)) pr.a).conj (.equal (r (children 1)) (r n))) :=
    lift hFields
  have h0 : Derives Δ (ProofMPAllQueries.specification pr.w pr.z v) := .conjR (.conjR h1)
  let v0 (i : Fin 5) := if i = 0 then pr.a else v i
  let v1 (i : Fin 5) := if i = 1 then r n else v0 i
  let v2 (i : Fin 5) := if i = 2 then r (children 2) else v1 i
  have ha := replace_mp_specification_field pr.w pr.z v 0 pr.a (eq_trans (align 0) (.conjL fields)) h0
  have hn := replace_mp_specification_field pr.w pr.z v0 1 (r n)
    (show Derives Δ (.equal (v0 1) (r n)) from eq_trans (align 1) (.conjR fields)) ha
  have hl := replace_mp_specification_field pr.w pr.z v1 2 (r (children 2))
    (show Derives Δ (.equal (v1 2) (r (children 2))) from align 2) hn
  have hr := replace_mp_specification_field pr.w pr.z v2 3 (r (children 3))
    (show Derives Δ (.equal (v2 3) (r (children 3))) from align 3) hl
  have env_eq :
      (fun i : Fin 5 => if i = 3 then r (children 3) else v2 i) =
      Fin.cases pr.a (Fin.cases (r n) (Fin.cases (r (children 2)) (SyntaxAtomSyntax.two (r (children 3)) (v 4)))) := by
    funext i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine of_eq (implication_rename test _ _ _ _ _ r).symm ?_
  exact forcing_mp_from_specification Dom h2 (congrArg r same)
    (v 4) (r n) (r NY) (r Y) (r Yq) (r (children 2)) (r (children 3))
    (of_eq (congrArg (ProofMPAllQueries.specification pr.w pr.z) env_eq) hr)
    (of_eq (ForcingOpenCode.reified_rename _ _ _ _ _ r) (lift hRY))
    (of_eq (p.compiled_rename Reln Dom NY Y r) (lift hY))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hYq))
    (of_eq (proofNodeForcingAt_rename Reln Dom p (children 2) r) (lift leftIH))
    (of_eq (proofNodeForcingAt_rename Reln Dom p (children 3) r) (lift rightIH))


private theorem forcing_mp_preserves_constructor {k m} {Γ : Context m} {Reln : Formula (k+2)}
    (Dom : Formula (k+1)) {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (same : p.SOld = p.SNew) (target : Bool) (node : Fin m) (children : Fin 4 → Fin m)
    (hCtor : Derives Γ (SyntaxNodeSyntax.constructor 4 2 p.w children node))
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) p.w node))
    (leftIH : Derives Γ (proofNodeForcingAt Reln Dom p (children 2)))
    (rightIH : Derives Γ (proofNodeForcingAt Reln Dom p (children 3))) :
    Derives Γ (proofNodeForcingAt Reln Dom p node) := by
  apply OriginalUniversalBlock.intro_many 4
  let r := old (m := m) 4
  let pr := p.map r
  let v := slot (m := m) 4
  let E := proofNodeForcingQuery Reln Dom pr (r node) (v 0) (v 1) (v 2) (v 3)
  change Derives (raisedContext 4 Γ) (E.imp (implication test pr.w pr.z pr.b (pr.layout 3) (v 3)))
  apply Derives.impI
  let Δ := Context.add E (raisedContext 4 Γ)
  have he : Derives Δ E := .hyp (Or.inl rfl)
  have carry {F : Formula m} (hF : Derives Γ F) := HornBinderRules.under_body 4 hF E
  have h1 := h.map r (HornBinderRules.zf_body 4 h.zf E) (fun hF => carry hF)
  have hc := Derives.conjR (.conjR he)
  exact forcing_modus_ponens_at_tree_node Dom h1 (congrArg r same) target (r node) (v 0) (v 1) (v 2) (v 3)
    (r ∘ children)
    (of_eq (SyntaxNodeSyntax.constructor_rename 4 2 _ _ _ r) (carry hCtor))
    (of_eq (ProofAllTableRenaming.table_rename (OriginalAxiomCodeTest.test target) _ _ r) (carry hTable))
    (.conjL he) (.conjL (.conjR he)) (.conjL hc) (.conjL (.conjR hc)) (.conjR (.conjR hc))
    (of_eq (proofNodeForcingAt_rename Reln Dom p (children 2) r) (carry leftIH))
    (of_eq (proofNodeForcingAt_rename Reln Dom p (children 3) r) (carry rightIH))

/-- The modus-ponens closure at a common condition, for every actual parent
reification, compilation and query. Both hypotheses belong to the children
of the accepted structural node. -/
theorem forcing_mp_preserves_node {k m} {Γ : Context m} {Reln : Formula (k+2)}
    (Dom : Formula (k+1)) {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (same : p.SOld = p.SNew) (target : Bool) (node : Fin m) (children : Fin 4 → Fin m)
    (hNode : Derives Γ (ProofTreeNodeSyntax.matrix (OriginalAxiomCodeTest.test target) 2 p.w node children))
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) p.w node))
    (leftIH : Derives Γ (proofNodeForcingAt Reln Dom p (children 2)))
    (rightIH : Derives Γ (proofNodeForcingAt Reln Dom p (children 3))) :
    Derives Γ (proofNodeForcingAt Reln Dom p node) :=
  forcing_mp_preserves_constructor Dom h same target node children (.conjL (.conjR hNode)) hTable leftIH rightIH

private def forcingMPNodeInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (target : Bool) (p : DensityFrame m) (node : Fin m) (children : Fin 4 → Fin m) : Formula m :=
  [ p.runtime Reln,
    successor p.A p.a,
    successor p.B p.A,
    successor p.C p.B,
    ProofTreeNodeSyntax.matrix (OriginalAxiomCodeTest.test target) 2 p.w node children,
    ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) p.w node,
    proofNodeForcingAt Reln Dom p (children 2)
  ].foldr Formula.conj (proofNodeForcingAt Reln Dom p (children 3))

/-- Native ZF replay of the accepted original MP proof-tree branch. The
condition table is shared by both predecessor queries and the conclusion. -/
theorem forcing_mp_tree_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1)) (target : Bool)
    (w z a f j b Big R S T Table A1 A2 A3 K Extra A B C node : Fin m)
    (raw : Fin 16 → Fin m) (images : Fin 10 → Fin m) (Cr Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (children : Fin 4 → Fin m) :
    let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,Table,Table,A1,A2,A3,K,Extra,A,B,C,
      raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((forcingMPNodeInput Reln Dom target p node children).imp
        (proofNodeForcingAt Reln Dom p node)).close)) := by
  dsimp only
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let p : DensityFrame m := ⟨w,z,a,f,j,b,Big,R,S,T,Table,Table,A1,A2,A3,K,Extra,A,B,C,
    raw,images,Cr,Refl,Pre,U0,P,rows,layout⟩
  let Input := forcingMPNodeInput Reln Dom target p node children
  have h0 : Derives (Context.add Input (Source.SetLanguage.ZF.at m)) Input := .hyp (Or.inl rfl)
  have h1 := Derives.conjR h0
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  have h4 := Derives.conjR h3
  have h5 := Derives.conjR h4
  have h6 := Derives.conjR h5
  have runtime := DensityInputs.of_runtime (p := p) (ZFContext.add (ZFContext.source_ZF m) Input)
    (.conjL h0) (.conjL h1) (.conjL h2) (.conjL h3)
  exact forcing_mp_preserves_node Dom runtime rfl target node children (.conjL h4) (.conjL h5) (.conjL h6) (.conjR h6)


/-- The original forcing record with every variable other than omega supplied
by an object quantifier. The record layout reuses the runtime of impI. -/
private def proofTreeRuntimeFrame {m} (w : Fin m) (v : Fin 113 → Fin m) : DensityFrame m :=
  let x (i : Fin 11) := v (i.castAdd 102)
  let raw (i : Fin 16) := v ((i.castAdd 86).natAdd 11)
  let base : DensityFrame m := ⟨w,x 0,x 1,x 2,x 3,w,w,w,w,w,w,w,x 4,x 5,x 6,x 7,w,x 8,x 9,x 10,
    raw,fun _ => w,fun _ => w,fun _ => w,fun _ => w,fun _ => w,fun _ _ => w,fun _ => w,fun _ => w⟩
  implicationIntroRuntimeFrame base (fun i => v ((i.natAdd 16).natAdd 11))

private def proofTreeRuntimeValues {m} (p : DensityFrame m) : Fin 113 → Fin m :=
  let header : Fin 11 → Fin m := Fin.cases p.z (Fin.cases p.a (Fin.cases p.f (Fin.cases p.j
    (Fin.cases p.A1 (Fin.cases p.A2 (Fin.cases p.A3 (Fin.cases p.K
      (Fin.cases p.A (SyntaxAtomSyntax.two p.B p.C)))))))))
  Fin.addCases (motive := fun _ => Fin m) header
    (Fin.addCases (motive := fun _ => Fin m) p.raw (implicationIntroRuntimeValues p))

private theorem proofTreeRuntimeFrame_values {m} (p : DensityFrame m) :
    proofTreeRuntimeFrame p.w (proofTreeRuntimeValues p) = p := by
  simp only [proofTreeRuntimeFrame, proofTreeRuntimeValues, Fin.addCases_left, Fin.addCases_right,
    implicationIntroRuntimeFrame_values]
  cases p
  rfl

private theorem proofTreeRuntimeFrame_map {m l} (w : Fin m) (v : Fin 113 → Fin m) (r : Fin m → Fin l) :
    (proofTreeRuntimeFrame w v).map r = proofTreeRuntimeFrame (r w) (r ∘ v) := by
  unfold proofTreeRuntimeFrame
  rw [implicationIntroRuntimeFrame_map]
  rfl

private def proofTreeRuntimeInput {k m} (Reln : Formula (k+2)) (p : DensityFrame m) : Formula m :=
  (p.runtime Reln).conj ((successor p.A p.a).conj ((successor p.B p.A).conj ((successor p.C p.B).conj
    (.equal p.SNew p.SOld))))

private theorem proofTreeRuntimeInput_rename {k m l} (Reln : Formula (k+2)) (p : DensityFrame m)
    (r : Fin m → Fin l) : (proofTreeRuntimeInput Reln p).rename r = proofTreeRuntimeInput Reln (p.map r) := by
  simp only [proofTreeRuntimeInput, Formula.rename, DensityFrame.runtime_rename, successor_rename, DensityFrame.map]

private theorem proof_tree_diagonal_inputs {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (p : DensityFrame m) (h : Derives Γ (proofTreeRuntimeInput Reln p)) :
    DensityInputs Γ Reln {p with SNew := p.SOld} := by
  let M := ({p.map Fin.castSucc with SNew := Fin.last m} : DensityFrame (m+1)).runtime Reln
  have atTable (S : Fin m) : M.instantiate S = ({p with SNew := S} : DensityFrame m).runtime Reln := by
    simp only [M, Formula.instantiate, DensityFrame.runtime_rename, DensityFrame.map,
      Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_def, id_eq]
  have hr : Derives Γ (M.instantiate p.SNew) := of_eq (atTable _).symm (.conjL h)
  have h1 := Derives.conjR h
  have h2 := Derives.conjR h1
  have h3 := Derives.conjR h2
  exact DensityInputs.of_runtime hZ (of_eq (atTable _) (.eqSubst M (.conjR h3) hr))
    (.conjL h1) (.conjL h2) (.conjL h3)

private def proofTreeForcingPoint {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w node : Fin m) (v : Fin 113 → Fin m) : Formula m :=
  let p := proofTreeRuntimeFrame w v
  (proofTreeRuntimeInput Reln p).imp (proofNodeForcingAt Reln Dom p node)

private theorem proofTreeForcingPoint_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w node : Fin m) (v : Fin 113 → Fin m) (r : Fin m → Fin l) :
    (proofTreeForcingPoint Reln Dom w node v).rename r =
      proofTreeForcingPoint Reln Dom (r w) (r node) (r ∘ v) := by
  simp only [proofTreeForcingPoint, Formula.rename, proofTreeRuntimeInput_rename,
    proofNodeForcingAt_rename, proofTreeRuntimeFrame_map]

private def proofTreeForcingUniform {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w node : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 113 (proofTreeForcingPoint Reln Dom (old 113 w) (old 113 node) (slot 113))

private theorem proofTreeForcingUniform_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w node : Fin m) (r : Fin m → Fin l) :
    (proofTreeForcingUniform Reln Dom w node).rename r = proofTreeForcingUniform Reln Dom (r w) (r node) := by
  let B := proofTreeForcingPoint Reln Dom (old 113 w) (old 113 node) (slot 113)
  have slotMap : lift 113 r ∘ slot 113 = slot 113 := funext (lift_slot 113 r)
  have bodyMap : B.rename (lift 113 r) =
      proofTreeForcingPoint Reln Dom (old 113 (r w)) (old 113 (r node)) (slot 113) := by
    simp only [B, proofTreeForcingPoint_rename, lift_old, slotMap]
  exact (OriginalUniversalBlock.allMany_rename 113 B r).trans (congrArg (OriginalUniversalBlock.allMany 113) bodyMap)

/-- The two-variable object property for the original six-rule induction.
Each accepted native node is interpreted at every valid shared condition. -/
def proofTreeForcingProperty {k} (Reln : Formula (k+2)) (Dom : Formula (k+1)) : Formula 2 :=
  proofTreeForcingUniform Reln Dom 0 1

private theorem proofTreeForcingProperty_at {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w node : Fin m) :
    ProofTreeInductionSyntax.property (proofTreeForcingProperty Reln Dom) w node =
      proofTreeForcingUniform Reln Dom w node :=
  proofTreeForcingUniform_rename Reln Dom 0 1 (Source.SetLanguage.args2 w node)

private theorem proof_tree_forcing_at_runtime {k m} {Γ : Context m}
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : DensityFrame m) (node : Fin m)
    (h : Derives Γ (ProofTreeInductionSyntax.property (proofTreeForcingProperty Reln Dom) p.w node))
    (hr : Derives Γ (proofTreeRuntimeInput Reln p)) :
    Derives Γ (proofNodeForcingAt Reln Dom p node) := by
  let B := proofTreeForcingPoint Reln Dom (old 113 p.w) (old 113 node) (slot 113)
  let v := proofTreeRuntimeValues p
  have hv : assign 113 v ∘ slot 113 = v := funext (assign_slot 113 v)
  have hB : B.rename (assign 113 v) =
      (proofTreeRuntimeInput Reln p).imp (proofNodeForcingAt Reln Dom p node) := by
    simp only [B, proofTreeForcingPoint_rename, assign_old, hv]
    unfold proofTreeForcingPoint
    exact congrArg (fun q => (proofTreeRuntimeInput Reln q).imp (proofNodeForcingAt Reln Dom q node))
      (proofTreeRuntimeFrame_values p)
  have hAll : Derives Γ (OriginalUniversalBlock.allMany 113 B) :=
    of_eq (proofTreeForcingProperty_at Reln Dom p.w node) h
  exact .impE (of_eq hB (OriginalUniversalBlock.at_many 113 B v hAll)) hr


private theorem forcing_mp_matrix_at_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (target : Bool)
    (p : DensityFrame m) (node : Fin m) (children : Fin 4 → Fin m)
    (hr : Derives Γ (proofTreeRuntimeInput Reln p))
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) p.w node))
    (hMatrix : Derives Γ (ProofTreeInductionSyntax.matrix (proofTreeForcingProperty Reln Dom) 2 p.w node children)) :
    Derives Γ (proofNodeForcingAt Reln Dom p node) := by
  have runtime := proof_tree_diagonal_inputs hZ Reln p hr
  have ctor := Derives.conjL (.conjR hMatrix)
  have child := Derives.conjR (.conjR hMatrix)
  have left := proof_tree_forcing_at_runtime Reln Dom p (children 2) (.conjL child) hr
  have right := proof_tree_forcing_at_runtime Reln Dom p (children 3) (.conjL (.conjR child)) hr
  exact forcing_mp_preserves_constructor Dom runtime rfl target node children ctor hTable left right

/-- The MP case of the original six-rule induction matrix. Its two child
properties are specialized to the same arbitrary valid runtime. -/
theorem forcing_mp_induction_matrix {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (target : Bool)
    (w node : Fin m) (children : Fin 4 → Fin m)
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) w node))
    (hMatrix : Derives Γ (ProofTreeInductionSyntax.matrix (proofTreeForcingProperty Reln Dom) 2 w node children)) :
    Derives Γ (ProofTreeInductionSyntax.property (proofTreeForcingProperty Reln Dom) w node) := by
  let r := old (m := m) 113
  let p := proofTreeRuntimeFrame (r w) (slot 113)
  let E := proofTreeRuntimeInput Reln p
  let body := proofTreeForcingPoint Reln Dom (r w) (r node) (slot 113)
  let Δ := Context.add E (raisedContext 113 Γ)
  have hTable1 : Derives Δ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) (r w) (r node)) :=
    of_eq (ProofAllTableRenaming.table_rename (OriginalAxiomCodeTest.test target) w node r)
      (HornBinderRules.under_body 113 hTable E)
  have hMatrix1 : Derives Δ (ProofTreeInductionSyntax.matrix (proofTreeForcingProperty Reln Dom) 2
      (r w) (r node) (r ∘ children)) :=
    of_eq (ProofTreeInductionSyntax.matrix_rename (proofTreeForcingProperty Reln Dom) 2 w node children r)
      (HornBinderRules.under_body 113 hMatrix E)
  have hBody : Derives (raisedContext 113 Γ) body :=
    .impI (forcing_mp_matrix_at_runtime (HornBinderRules.zf_body 113 hZ E) Reln Dom target p (r node)
      (r ∘ children) (.hyp (Or.inl rfl)) hTable1 hMatrix1)
  exact of_eq (proofTreeForcingProperty_at Reln Dom w node).symm (OriginalUniversalBlock.intro_many 113 body hBody)

/-- Close the MP disjunct of the induction closure, with its actual payload
introduced by the object existential in the original branch formula. -/
theorem forcing_mp_induction_branch {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (target : Bool) (w node : Fin m)
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) w node))
    (hBranch : Derives Γ (ProofTreeInductionSyntax.branch (proofTreeForcingProperty Reln Dom) 2 w node)) :
    Derives Γ (ProofTreeInductionSyntax.property (proofTreeForcingProperty Reln Dom) w node) := by
  let P := proofTreeForcingProperty Reln Dom
  refine eliminate_objects hZ 4 (fun r v => ProofTreeInductionSyntax.matrix P 2 (r w) (r node) v)
    hBranch (ProofTreeInductionSyntax.property P w node) ?_
  intro l Δ r v hZ1 lift hm
  exact of_eq (ProofTreeInductionSyntax.property_rename P w node r).symm
    (forcing_mp_induction_matrix hZ1 Reln Dom target (r w) (r node) v
      (of_eq (ProofAllTableRenaming.table_rename (OriginalAxiomCodeTest.test target) w node r) (lift hTable)) hm)

/-- In the actual MP node, the original smaller-code induction supplies
both child properties and feeds them to the original induction matrix. -/
theorem forcing_mp_from_proof_induction {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (target : Bool)
    (w node : Fin m) (children : Fin 4 → Fin m)
    (hw : Derives Γ (omega w))
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) w node))
    (hNode : Derives Γ (ProofTreeNodeSyntax.matrix (OriginalAxiomCodeTest.test target) 2 w node children))
    (hIH : Derives Γ (ProofTreeInductionSyntax.allIH (OriginalAxiomCodeTest.test target)
      (proofTreeForcingProperty Reln Dom) w node)) :
    Derives Γ (ProofTreeInductionSyntax.property (proofTreeForcingProperty Reln Dom) w node) := by
  let P := proofTreeForcingProperty Reln Dom
  let test := OriginalAxiomCodeTest.test target
  have ctor := Derives.conjL (.conjR hNode)
  have hc := ProofTreeInductionChildren.payload_children test P hZ 2 w node children hw hIH ctor (.conjR (.conjR hNode))
  have hm : Derives Γ (ProofTreeInductionSyntax.matrix P 2 w node children) :=
    .conjI (.conjL hNode) (.conjI ctor hc)
  exact forcing_mp_induction_matrix hZ Reln Dom target w node children hTable hm

private def forcingMPInductionInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (target : Bool) (w node : Fin m) (children : Fin 4 → Fin m) : Formula m :=
  let test := OriginalAxiomCodeTest.test target
  (omega w).conj ((ProofAllNodeSyntax.table test w node).conj ((ProofTreeNodeSyntax.matrix test 2 w node children).conj
    (ProofTreeInductionSyntax.allIH test (proofTreeForcingProperty Reln Dom) w node)))

/-- Native ZF certificate for the actual MP case under smaller-code induction.
The conclusion is the uniform object property of the actual parent. -/
theorem forcing_mp_proof_induction_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (target : Bool) (w node : Fin m) (children : Fin 4 → Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((forcingMPInductionInput Reln Dom target w node children).imp
        (ProofTreeInductionSyntax.property (proofTreeForcingProperty Reln Dom) w node)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := forcingMPInductionInput Reln Dom target w node children
  have he : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  exact forcing_mp_from_proof_induction (ZFContext.add (ZFContext.source_ZF m) E) Reln Dom target w node children
    (.conjL he) (.conjL (.conjR he)) (.conjL (.conjR (.conjR he))) (.conjR (.conjR (.conjR he)))


private def DensityFrame.strengtheningChild {m} (p : DensityFrame m) (names next : Fin m) :
    DensityFrame m :=
  {p with a := p.A, T := names, A := p.B, B := p.C, C := next}

private theorem DensityFrame.strengtheningChild_map {m l} (p : DensityFrame m)
    (names next : Fin m) (r : Fin m → Fin l) :
    (p.strengtheningChild names next).map r = (p.map r).strengtheningChild (r names) (r next) := rfl

private theorem with_strengthening_runtime {k m} {Γ : Context m} {Reln : Formula (k+2)}
    {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (same : Derives Γ (.equal p.SNew p.SOld)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (names next : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (StructuralListSyntax.consCode (r p.w) (r (p.P 0 2)) (r p.T) names) →
      Derives Δ (proofTreeRuntimeInput Reln ((p.map r).strengtheningChild names next)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let row : Fin 24 → Fin m := fun i => p.rows (i.castAdd 24)
  have hRows := Derives.conjL (.conjL (.conjL h.runtime))
  have hRow : Derives Γ (ForcingMemberRows.rowData test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b
      (p.Cr 0) p.R p.S (p.Refl 0) (p.Pre 0) (p.U0 0) p.raw (p.P 0) row) :=
    .conjL (.conjR hRows)
  have hTerm := ForcingRelationWeakening.row_term test Reln p.w p.z p.A1 p.A2 p.A3 p.f p.b
    (p.Cr 0) p.R p.S (p.Refl 0) (p.Pre 0) (p.U0 0) p.raw (p.P 0) row hRow 2
  have hNames : Derives Γ (SyntaxMixedImageCodeSyntax.termList p.w p.a p.z p.b p.T) :=
    .conjL (.conjR h.runtime)
  have member {x y : Fin m} (hx : Derives Γ (.mem x p.w)) (hs : Derives Γ (successor y x)) :=
    OmegaStructureAlgebra.successor_member p.w y x (ZFContext.arithmetic h.zf).base.extensionality h.omega hx hs
  have hC := member (member (member (.conjL hNames) h.first) h.second) h.third
  have hCons := StructuralConsCore.exists_cons h.zf p.w (p.P 0 2) p.T h.omega
    (SyntaxTerms.range h.zf p.w p.z p.b (p.P 0 2) h.omega hTerm) (.conjL (.conjL (.conjR (.conjR hNames))))
  refine eliminate_objects h.zf 1
    (fun r v => (Formula.mem (v 0) (r p.w)).conj
      (StructuralListSyntax.consCode (r p.w) (r (p.P 0 2)) (r p.T) (v 0))) hCons out ?_
  intro l Δ r v hZ1 lift hConsData
  have hCons1 := Derives.conjR hConsData
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  have names := TypedArgumentListConstruction.cons_list hZ1 pr.w pr.a pr.A pr.z pr.b
    (pr.P 0 2) pr.T (v 0) h1.omega
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (lift hTerm)) (.conjL (.conjR h1.runtime)) hCons1 h1.first
  refine InternalProofTemplates.eliminate_successor hZ1 pr.w pr.C h1.omega (lift hC) (out.rename r) ?_
  intro l1 Δ1 s next hZ2 move hNext
  let e := s ∘ r
  let pe := p.map e
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have h2 := h.map e hZ2 carry
  have hNames2 := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ s) (move names)
  have hRuntime : Derives Δ1 ((pe.strengtheningChild (s (v 0)) next).runtime Reln) :=
    .conjI (.conjL h2.runtime) (.conjI hNames2 (.conjR (.conjR h2.runtime)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm (use e (s (v 0)) next hZ2 carry ?_ ?_)
  · exact of_eq (StructuralListSyntax.consCode_rename _ _ _ _ s) (move hCons1)
  · exact .conjI hRuntime (.conjI h2.second (.conjI h2.third (.conjI hNext (carry same))))

private theorem replace_strengthening_field {m} {Γ : Context m}
    (w z : Fin m) (env : Fin 4 → Fin m) (i : Fin 4) (y : Fin m)
    (he : Derives Γ (.equal (env i) y)) (hs : Derives Γ (ProofStrengtheningSyntax.specification w z env)) :
    Derives Γ (ProofStrengtheningSyntax.specification w z (fun j => if j = i then y else env j)) := by
  let P := ProofStrengtheningSyntax.specification w.castSucc z.castSucc
    (fun j => if j = i then Fin.last m else (env j).castSucc)
  have atField (v : Fin m) : P.instantiate v =
      ProofStrengtheningSyntax.specification w z (fun j => if j = i then v else env j) := by
    simp only [P, Formula.instantiate, ProofStrengtheningSyntax.specification_rename, Fin.lastCases_castSucc, id_eq]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj]
  have same : (fun j => if j = i then env i else env j) = env := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have h0 : Derives Γ (P.instantiate (env i)) := of_eq ((atField _).trans (congrArg _ same)).symm hs
  exact of_eq (atField y) (.eqSubst P he h0)

private def strengtheningEnv {m} (a : Fin m) (env : Fin 3 → Fin m) (n : Fin m) : Fin 4 → Fin m :=
  Fin.cases a (Fin.cases (env 1) (SyntaxAtomSyntax.two (env 2) n))

private theorem with_strengthening_specification {k m} {Γ : Context m} {Reln : Formula (k+2)}
    {p : DensityFrame m} (h : DensityInputs Γ Reln p)
    (target : Bool) (node : Fin m) (env : Fin 3 → Fin m)
    (hScope : Derives Γ (RawCodeFieldSyntax.field p.w node p.z p.a))
    (hCtor : Derives Γ (SyntaxNodeSyntax.constructor 3 4 p.w env node))
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) p.w node))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (n : Fin l),
      ZFContext.Evidence Δ → (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (ProofStrengtheningSyntax.atSuccessor (r p.w) (r p.z) (r p.A)
        (strengtheningEnv (r p.a) (r ∘ env) n)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have scope := Derives.impE (.conjL (RawCodeFieldAtConstructor.constructor_at h.zf 3 4 p.w env node 0
    p.z p.a h.omega hCtor h.zero)) hScope
  have hSpec : Derives Γ (ProofStrengtheningNodeSyntax.specification p.w p.z node) :=
    checked_node_specification h.zf (OriginalAxiomCodeTest.test target) 4 p.w p.z node env h.omega h.zero hCtor hTable
  refine eliminate_objects h.zf 4
    (fun r v => ProofStrengtheningNodeSyntax.specificationMatrix (r p.w) (r p.z) (r node) v) hSpec out ?_
  intro l Δ r v hZ1 lift hMatrix
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  have actual := Derives.impE (.conjL (ProofStrengtheningBounds.head_constructor_iff hZ1 pr.w (r node)
    v h1.omega (.conjL hMatrix))) (.conjL (.conjR hMatrix))
  have ctor := of_eq (SyntaxNodeSyntax.constructor_rename _ _ _ _ _ r) (lift hCtor)
  have align (i : Fin 3) : Derives Δ (.equal (v i.castSucc) (r (env i))) :=
    SyntaxNodeInjective.constructor_input_eq hZ1 3 4 4 pr.w (fun i => v i.castSucc) (r ∘ env)
      (r node) i h1.omega actual ctor
  let v0 (i : Fin 4) := if i = 0 then pr.a else v i
  let v1 (i : Fin 4) := if i = 1 then r (env 1) else v0 i
  have hs : Derives Δ (ProofStrengtheningSyntax.specification pr.w pr.z v) := .conjR (.conjR hMatrix)
  have ha := replace_strengthening_field pr.w pr.z v 0 pr.a (eq_trans (align 0) (eq_symm (lift scope))) hs
  have hn := replace_strengthening_field pr.w pr.z v0 1 (r (env 1))
    (show Derives Δ (.equal (v0 1) (r (env 1))) from align 1) ha
  have hc := replace_strengthening_field pr.w pr.z v1 2 (r (env 2))
    (show Derives Δ (.equal (v1 2) (r (env 2))) from align 2) hn
  let fields := strengtheningEnv pr.a (r ∘ env) (v 3)
  have fields_eq : (fun i : Fin 4 => if i = 2 then r (env 2) else v1 i) = fields := by
    funext i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  have hf := of_eq (congrArg (ProofStrengtheningSyntax.specification pr.w pr.z) fields_eq) hc
  refine eliminate_objects hZ1 1 (fun s x => (successor (x 0) (s pr.a)).conj
    (ProofStrengtheningSyntax.atSuccessor (s pr.w) (s pr.z) (x 0) (s ∘ fields))) hf (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hx
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have mapped : s ∘ fields = strengtheningEnv (e p.a) (e ∘ env) (s (v 3)) := by
    funext i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  let P := ProofStrengtheningSyntax.atSuccessor (e p.w).castSucc (e p.z).castSucc (Fin.last l1)
    (Fin.castSucc ∘ s ∘ fields)
  have atScope (B : Fin l1) : P.instantiate B =
      ProofStrengtheningSyntax.atSuccessor (e p.w) (e p.z) B (s ∘ fields) := by
    simp only [P, Formula.instantiate, ProofStrengtheningSyntax.atSuccessor_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, Function.comp_def, id_eq]
  have eqScope := OmegaUniversal.successor_unique (x 0) (e p.A) (e p.a)
    (ZFContext.arithmetic hZ2).base.extensionality (.conjL hx)
    (of_eq (successor_rename _ _ e) (carry h.first))
  have before := of_eq (atScope _).symm (.conjR hx)
  have after := of_eq (atScope _) (.eqSubst P eqScope before)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm (use e (s (v 3)) hZ2 carry ?_)
  exact of_eq (congrArg (ProofStrengtheningSyntax.atSuccessor (e p.w) (e p.z) (e p.A)) mapped) after


private theorem strengtheningEnv_map {m l} (a n : Fin m) (env : Fin 3 → Fin m) (r : Fin m → Fin l) :
    r ∘ strengtheningEnv a env n = strengtheningEnv (r a) (r ∘ env) (r n) := by
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> rfl

private def strengtheningChildData {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (env : Fin 3 → Fin m) (v : Fin 6 → Fin m) : Formula m :=
  let child := p.strengtheningChild (v 1) (v 2)
  (ProofStrengtheningSyntax.atSuccessor p.w p.z p.A (strengtheningEnv p.a env (v 0))).conj
    ((StructuralListSyntax.consCode p.w (p.P 0 2) p.T (v 1)).conj
      ((proofTreeRuntimeInput Reln child).conj
        ((proofNodeForcingQuery Reln Dom child (env 2) (v 0) (v 3) (v 4) (v 5)).conj
          (implication test child.w child.z child.b (child.layout 3) (v 5)))))

private theorem strengtheningChildData_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (env : Fin 3 → Fin m) (v : Fin 6 → Fin m) (r : Fin m → Fin l) :
    (strengtheningChildData Reln Dom p env v).rename r =
      strengtheningChildData Reln Dom (p.map r) (r ∘ env) (r ∘ v) := by
  simp only [strengtheningChildData, Formula.rename, ProofStrengtheningSyntax.atSuccessor_rename,
    StructuralListSyntax.consCode_rename, proofTreeRuntimeInput_rename,
    proofNodeForcingQuery, RawCodeFieldSyntax.field_rename, ProofSubstitutionProjectionSyntax.atOne_rename,
    ForcingOpenCode.reified_rename, DensityFrame.compiled_rename, substituted_rename, implication_rename,
    DensityFrame.strengtheningChild_map, Function.comp_apply]
  rfl

private def strengtheningChildOutput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (env : Fin 3 → Fin m) : Formula m :=
  existsMany 6 (strengtheningChildData Reln Dom (p.map (old 6)) (old 6 ∘ env) (slot 6))

private theorem strengtheningChildOutput_rename {k m l} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : DensityFrame m) (env : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (strengtheningChildOutput Reln Dom p env).rename r =
      strengtheningChildOutput Reln Dom (p.map r) (r ∘ env) := by
  have oldMap : lift 6 r ∘ old 6 = old 6 ∘ r := funext (lift_old 6 r)
  have slotMap : lift 6 r ∘ slot 6 = slot 6 := funext (lift_slot 6 r)
  have envMap : lift 6 r ∘ (old 6 ∘ env) = old 6 ∘ (r ∘ env) :=
    funext (fun i => lift_old 6 r (env i))
  simp only [strengtheningChildOutput, existsMany_rename, strengtheningChildData_rename, DensityFrame.map_comp,
    oldMap, slotMap, envMap]

private theorem strengthening_child_at_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (Reln : Formula (k+2)) (Dom : Formula (k+1)) (target : Bool)
    (p : DensityFrame m) (node : Fin m) (env : Fin 3 → Fin m)
    (hRuntime : Derives Γ (proofTreeRuntimeInput Reln p))
    (hScope : Derives Γ (RawCodeFieldSyntax.field p.w node p.z p.a))
    (hTable : Derives Γ (ProofAllNodeSyntax.table (OriginalAxiomCodeTest.test target) p.w node))
    (hNode : Derives Γ (ProofTreeNodeSyntax.matrix (OriginalAxiomCodeTest.test target) 4 p.w node env))
    (hIH : Derives Γ (ProofTreeInductionSyntax.allIH (OriginalAxiomCodeTest.test target)
      (proofTreeForcingProperty Reln Dom) p.w node)) :
    Derives Γ (strengtheningChildOutput Reln Dom p env) := by
  let P := proofTreeForcingProperty Reln Dom
  let out := strengtheningChildOutput Reln Dom p env
  have hR := Derives.conjR hRuntime
  have h := DensityInputs.of_runtime (p := p) hZ (.conjL hRuntime) (.conjL hR)
    (.conjL (.conjR hR)) (.conjL (.conjR (.conjR hR)))
  have ctor := Derives.conjL (.conjR hNode)
  have child := Derives.conjL (ProofTreeInductionChildren.payload_children
    (OriginalAxiomCodeTest.test target) P hZ 4 p.w node env h.omega hIH ctor (.conjR (.conjR hNode)))
  refine with_strengthening_specification h target node env hScope ctor hTable out ?_
  intro l Δ r n hZ1 lift hSpec
  let pr := p.map r
  have h1 := h.map r hZ1 lift
  refine with_strengthening_runtime h1 (lift (.conjR (.conjR (.conjR hR)))) (out.rename r) ?_
  intro l1 Δ1 s names next hZ2 move hCons hc
  let e := s ∘ r
  let pe := p.map e
  let pc := pe.strengtheningChild names next
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hChildRuntime : Derives Δ1 (proofTreeRuntimeInput Reln pc) :=
    of_eq (congrArg (proofTreeRuntimeInput Reln) (by rw [DensityFrame.map_comp])) hc
  have hA : Derives Δ1 (ProofStrengtheningSyntax.atSuccessor pe.w pe.z pe.A
      (strengtheningEnv pe.a (e ∘ env) (s n))) :=
    of_eq (by rw [ProofStrengtheningSyntax.atSuccessor_rename]; exact congrArg _ (strengtheningEnv_map _ _ _ _))
      (move hSpec)
  have h2 := h.map e hZ2 carry
  have hType := WeakenFreeProgramValue.target_type hZ2 pe.w pe.z pe.a pe.A (e (env 1)) (s n) h2.omega
    (.conjR (.conjR (.conjR hA)))
  have hChild := proof_tree_forcing_at_runtime Reln Dom pc (e (env 2))
    (of_eq (ProofTreeInductionSyntax.property_rename P p.w (env 2) e) (carry child)) hChildRuntime
  have hC := Derives.conjR hChildRuntime
  have h3 := DensityInputs.of_runtime (p := pc) hZ2 (.conjL hChildRuntime) (.conjL hC)
    (.conjL (.conjR hC)) (.conjL (.conjR (.conjR hC)))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_proof_node_query Dom h3 (s n) hType (out.rename e) ?_
  intro l2 Δ2 t N C Q hZ3 finish hReify hCompiled hQuery
  let ρ := t ∘ e
  let pρ := p.map ρ
  let pChild := pρ.strengtheningChild (t names) (t next)
  have hAt := of_eq (proofNodeForcingAt_rename Reln Dom pc (e (env 2)) t) (finish hChild)
  have hA1 := of_eq ((ProofStrengtheningSyntax.atSuccessor_rename _ _ _ _ t).trans
    (congrArg _ (strengtheningEnv_map pe.a (s n) (e ∘ env) t))) (finish hA)
  have hp : pc.map t = pChild := by
    rw [DensityFrame.strengtheningChild_map, DensityFrame.map_comp]
  have hQ : Derives Δ2 (proofNodeForcingQuery Reln Dom pChild (ρ (env 2)) (t (s n)) N C Q) :=
    .conjI (.conjL (.conjR hA1)) (.conjI (.conjL (.conjR (.conjR hA1)))
      (.conjI (hp ▸ hReify) (.conjI (hp ▸ hCompiled) (hp ▸ hQuery))))
  have hRoot := Derives.impE
    (proof_node_forcing_at Reln Dom pChild (ρ (env 2)) (t (s n)) N C Q (hp ▸ hAt)) hQ
  let v : Fin 6 → Fin l2 :=
    Fin.cases (t (s n)) (Fin.cases (t names) (Fin.cases (t next) (Fin.cases N (SyntaxAtomSyntax.two C Q))))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (strengtheningChildOutput_rename Reln Dom p env ρ).symm ?_
  apply HornBinderRules.intro_many 6 _ v
  have hCons1 := of_eq (StructuralListSyntax.consCode_rename _ _ _ _ t) (finish hCons)
  have hr := of_eq (proofTreeRuntimeInput_rename Reln pc t) (finish hChildRuntime)
  have result : Derives Δ2 (strengtheningChildData Reln Dom pρ (ρ ∘ env) v) :=
    .conjI hA1 (.conjI hCons1 (.conjI (of_eq (congrArg (proofTreeRuntimeInput Reln) hp) hr) (.conjI hQ hRoot)))
  exact of_eq (by simp only [strengtheningChildData_rename, DensityFrame.map_comp,
    assign_old, assign_slot, Function.comp_def]; rfl) result

/-- At an original accepted strengthening node, internally construct the
actual predecessor's extended name list and forcing query. The smaller-code
induction supplies its Root proof in the same shared condition and background. -/
theorem strengthening_child_query_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (target : Bool) (w node : Fin m) (runtime : Fin 113 → Fin m) (env : Fin 3 → Fin m) :
    let p := proofTreeRuntimeFrame w runtime
    let check := OriginalAxiomCodeTest.test target
    let E := (proofTreeRuntimeInput Reln p).conj ((RawCodeFieldSyntax.field w node p.z p.a).conj
      ((ProofAllNodeSyntax.table check w node).conj ((ProofTreeNodeSyntax.matrix check 4 w node env).conj
        (ProofTreeInductionSyntax.allIH check (proofTreeForcingProperty Reln Dom) w node))))
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence ((E.imp (strengtheningChildOutput Reln Dom p env)).close)) := by
  intro p check E
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have row := Derives.conjR (.conjR h)
  exact strengthening_child_at_runtime (ZFContext.add (ZFContext.source_ZF m) E) Reln Dom target p node env
    (.conjL h) (.conjL (.conjR h)) (.conjL row) (.conjL (.conjR row)) (.conjR (.conjR row))


private def weakeningReificationInputs {m} (w z a A : Fin m) (v : Fin 8 → Fin m) : Formula m :=
  (omega w).conj ((empty z).conj
    ((SyntaxMapCodeSyntax.encoded w (v 1) a A (v 0)).conj
      ((SyntaxFreeShiftSyntax.shiftMap w a A (v 1)).conj
        ((IndexTermImageCodeSyntax.converted false w (v 0) (v 3) a z A).conj
          ((SyntaxVariableTableSyntax.identity true w A z (v 4)).conj
            ((SyntaxMixedImageCodeSyntax.encoded w (v 4) A A z (v 6)).conj
              (IndexTermImageCodeSyntax.converted true w (v 0) (v 7) a A z)))))))

private theorem weakeningReificationInputs_rename {m l} (w z a A : Fin m) (v : Fin 8 → Fin m)
    (r : Fin m → Fin l) :
    (weakeningReificationInputs w z a A v).rename r =
      weakeningReificationInputs (r w) (r z) (r a) (r A) (r ∘ v) := by
  simp only [weakeningReificationInputs, Formula.rename, omega_rename, empty_rename,
    SyntaxMapCodeSyntax.encoded_rename, SyntaxFreeShiftSyntax.shiftMap_rename,
    IndexTermImageCodeSyntax.converted_rename, SyntaxVariableTableSyntax.identity_rename,
    SyntaxMixedImageCodeSyntax.encoded_rename, Function.comp_apply]

private theorem weakening_reification_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A x u t o : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (weakeningReificationInputs w z a A v))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w (v 2) (v 3) z a z A x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w (v 5) (v 6) z A A z u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w (v 5) (v 7) z a A z x o)) :
    Derives Γ (.equal t o) := by
  have hx := SyntaxCodedMixedTermTyping.source_type w (v 2) (v 3) z a z A x u h0
  apply Derives.disjE (.conjR hx)
  · let B := SyntaxTermSyntax.branch true w z x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r z)).conj (SyntaxVariableSyntax.code true (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i hZ1 lift hCode
    have hz := of_eq (empty_rename z r) (lift (add (.conjL (.conjR h)) B))
    exact .botE (.impE (empty_at (r z) (i 0) hz) (.conjL hCode))
  · let B := SyntaxTermSyntax.branch false w a x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r a)).conj (SyntaxVariableSyntax.code false (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i hZ1 lift hxCode
    have hR := of_eq (weakeningReificationInputs_rename w z a A v r) (lift (add h B))
    have hw := Derives.conjL hR
    have hi := SyntaxVariableDecode.index_natural false (r w) (i 0) (r x) (.conjR hxCode)
    refine InternalProofTemplates.eliminate_successor hZ1 (r w) (i 0) hw hi (.equal (r t) (r o)) ?_
    intro l1 Δ1 s j hZ2 move hj
    let e := s ∘ r
    let v1 := e ∘ v
    have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
      of_eq (SourceAlgebra.rename_comp F r s) (move (lift (add hF B)))
    have h2 := of_eq (weakeningReificationInputs_rename w z a A v e) (carry h)
    have hw2 := Derives.conjL h2
    have hMaps := Derives.conjR (.conjR h2)
    have hEncoded := Derives.conjL hMaps
    have hMove := Derives.conjL (.conjR hMaps)
    have hWeak := Derives.conjL (.conjR (.conjR hMaps))
    have hTables := Derives.conjR (.conjR (.conjR hMaps))
    have hFree := Derives.conjR (.conjR hTables)
    have he := Derives.impE (.conjR (SyntaxFreeShiftGraph.edge_iff (e a) (v1 1) (s (i 0)) j
      (SyntaxFreeShiftGraph.to_graph _ _ _ _ hMove))) (.conjI (move (.conjL hxCode)) hj)
    have hx2 := of_eq (SyntaxVariableSyntax.code_rename false _ _ _ s) (move (.conjR hxCode))
    have h0' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h0)
    have h1' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h1)
    have h3' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ e) (carry h3)
    have lists {R S a b c d n q : Fin l1}
        (hq : Derives Δ1 (SyntaxCodedMixedTermSyntax.substituted (e w) R S a b c d n q)) :=
      Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
    have huField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 false
      (e w) (v1 2) (v1 3) (e z) (e a) (e z) (e A) (e x) (e u) (s (i 0)) hw2 (lists h0') hx2)) h0'
    have hu := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 false
      (e w) (v1 0) (v1 3) (e a) (e z) (e A) (v1 1) (s (i 0)) j (e u) hWeak hEncoded he)) huField
    have htField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 false
      (e w) (v1 5) (v1 6) (e z) (e A) (e A) (e z) (e u) (e t) j hw2 (lists h1') hu)) h1'
    have htEdge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges (e w) (v1 4)
      (e A) (e A) (e z) (v1 6) j (e t) (.conjL (.conjR hTables)))) htField
    have ht := Derives.impE (.conjL (SyntaxVariableTableFields.identity_at hZ2 true
      (e w) (e A) (e z) (v1 4) j (e t) (.conjL hTables) (.conjL htField))) htEdge
    have hoField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 false
      (e w) (v1 5) (v1 7) (e z) (e a) (e A) (e z) (e x) (e o) (s (i 0)) hw2 (lists h3') hx2)) h3'
    have ho := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 true
      (e w) (v1 0) (v1 7) (e a) (e A) (e z) (v1 1) (s (i 0)) j (e o) hFree hEncoded he)) hoField
    exact SyntaxVariables.unique hZ2 true (e w) j (e t) (e o) hw2 ht ho

private def reifyFour {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

private theorem weakening_reification_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A I J U V : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (weakeningReificationInputs w z a A v))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z)) :
    Derives Γ (ForcingTermDiagram.diagram w (reifyFour z z A A) (reifyFour a A z z)
      (reifyFour (v 2) (v 5) U (v 5)) (reifyFour (v 3) (v 6) V (v 7))) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let b := reifyFour (r z) (r z) (r A) (r A)
  let f := reifyFour (r a) (r A) (r z) (r z)
  let R := reifyFour (r (v 2)) (r (v 5)) (r U) (r (v 5))
  let S := reifyFour (r (v 3)) (r (v 6)) (r V) (r (v 7))
  let E := (ForcingTermDiagram.step (r w) b f R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step (r w) b f R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step (r w) b f R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step (r w) b f R S 3 (s 0) (s 4))))
  let Δ := Context.add E (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have h1 := of_eq (weakeningReificationInputs_rename w z a A v r) (HornBinderRules.under_body 5 h E)
  have hZ1 := HornBinderRules.zf_body 5 hZ E
  have hId := ForcingBinderFormula.identity_term_output hZ1 (r w) (r A) (r z) (r I) (r J) (r U) (r V)
    (s 2) (s 3) (.conjL h1)
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (HornBinderRules.under_body 5 hI E))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (HornBinderRules.under_body 5 hJ E))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r)
      (HornBinderRules.under_body 5 hEnv E)) (.conjL (.conjR (.conjR hE)))
  exact eq_trans (eq_symm hId) (weakening_reification_term hZ1 (r w) (r z) (r a) (r A)
    (s 0) (s 1) (s 2) (s 4) (r ∘ v) h1 (.conjL hE) (.conjL (.conjR hE)) (.conjR (.conjR (.conjR hE))))


private def shiftedReificationData {m} (w z a A n N : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)).conj
    ((SyntaxMixedImageCodeSyntax.termList w z A z (v 1)).conj
      ((IndexTermImageCodeSyntax.converted true w (v 0) (v 2) a A z).conj
        (substituted w (v 1) (v 2) z a A z n N)))

private theorem shiftedReificationData_rename {m l} (w z a A n N : Fin m) (v : Fin 3 → Fin m)
    (r : Fin m → Fin l) :
    (shiftedReificationData w z a A n N v).rename r =
      shiftedReificationData (r w) (r z) (r a) (r A) (r n) (r N) (r ∘ v) := by
  simp only [shiftedReificationData, Formula.rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    SyntaxMixedImageCodeSyntax.termList_rename, IndexTermImageCodeSyntax.converted_rename,
    substituted_rename, Function.comp_apply]

private def shiftedReification {m} (w z a A n N : Fin m) : Formula m :=
  existsMany 3 (shiftedReificationData (old 3 w) (old 3 z) (old 3 a) (old 3 A) (old 3 n) (old 3 N) (slot 3))

private theorem shiftedReification_rename {m l} (w z a A n N : Fin m) (r : Fin m → Fin l) :
    (shiftedReification w z a A n N).rename r = shiftedReification (r w) (r z) (r a) (r A) (r n) (r N) := by
  have h : lift 3 r ∘ slot 3 = slot 3 := funext (lift_slot 3 r)
  simp only [shiftedReification, existsMany_rename, shiftedReificationData_rename, lift_old, h]

private theorem with_reification_identity {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z A J : Fin m) (hw : Derives Γ (omega w)) (hA : Derives Γ (.mem A w))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (I U V : Fin l),
      ZFContext.Evidence Δ → (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) →
      Derives Δ (SyntaxIdentityMapSyntax.identityCode (r w) (r A) I) →
      Derives Δ (IndexTermImageCodeSyntax.environment (r w) I (r J) U V (r A) (r z) (r A) (r z)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r i => SyntaxIdentityMapSyntax.identityCode (r w) (r A) (i 0))
    (SyntaxIdentityCode.exists_code hZ w A hw hA) out ?_
  intro l Δ r i hZ1 lift hI
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w z J r) (lift hJ)
  have he := IndexTermImageEnvironment.exists_environment hZ1 (r w) (i 0) (r J) (r A) (r z) (r A) (r z)
    hw1 (SyntaxIdentityCode.map_code _ _ _ hI) (SyntaxIdentityCode.map_code _ _ _ hJ1)
  refine eliminate_objects hZ1 2 (fun s uv => IndexTermImageCodeSyntax.environment
    (s (r w)) (s (i 0)) (s (r J)) (uv 0) (uv 1) (s (r A)) (s (r z)) (s (r A)) (s (r z))) he (out.rename r) ?_
  intro l1 Δ1 s uv hZ2 move hEnv
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename (s ∘ r)) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (use (s ∘ r) (s (i 0)) (uv 0) (uv 1) hZ2 carry
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hI)) hEnv)

private theorem reify_weak_from_images {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N I J U V : Fin m) (v : Fin 8 → Fin m)
    (h : Derives Γ (weakeningReificationInputs w z a A v))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)))
    (hZero : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z A z (v 5)))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hId : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z))
    (hW : Derives Γ (substituted w (v 2) (v 3) z a z A n child))
    (hR : Derives Γ (substituted w (v 5) (v 6) z A A z child N)) :
    Derives Γ (shiftedReification w z a A n N) := by
  let out := shiftedReification w z a A n N
  have hw := Derives.conjL h
  have hDirect := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h))))))
  have hList := IndexTermImageCodeTyping.term_list true w (v 0) (v 7) a A z hDirect
  have hType := SyntaxMixedFormulaRecursive.source_type hZ w (v 2) (v 3) z a z A n child hw hW
  have hCandidate := SyntaxMixedFormulaOutputInduction.actual_exists hZ w (v 5) (v 7) z a A z n hw
    (.conjI hType (.conjI hZero hList))
  refine eliminate_objects hZ 1 (fun r x => substituted (r w) (r (v 5)) (r (v 7)) (r z) (r a) (r A)
    (r z) (r n) (x 0)) hCandidate out ?_
  intro l Δ r x hZ1 lift hX
  let vr := r ∘ v
  have h1 := of_eq (weakeningReificationInputs_rename w z a A v r) (lift h)
  have hw1 := Derives.conjL h1
  have hI1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w A I r) (lift hI)
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w z J r) (lift hJ)
  have hId1 := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hId)
  have hR1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hR)
  have hT := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hR1
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 (r w) (r I) (r J) (r A) (r z) (r N) hw1 hI1 hJ1 hT
  have hIdentity := IndexFormulaRenameInduction.forward hZ1 (r w) (r I) (r J) (r U) (r V)
    (r A) (r z) (r A) (r z) (r N) (r N) hw1 hId1 hSelf
  have hd := weakening_reification_diagram hZ1 (r w) (r z) (r a) (r A) (r I) (r J) (r U) (r V)
    vr h1 hI1 hJ1 hId1
  have eqCode := ForcingFormulaInduction.cancel hZ1 (r w) (reifyFour (r z) (r z) (r A) (r A))
    (reifyFour (r a) (r A) (r z) (r z)) (reifyFour (vr 2) (vr 5) (r U) (vr 5))
    (reifyFour (vr 3) (vr 6) (r V) (vr 7)) (r n) (r child) (r N) (r N) (x 0) hw1 hd
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hW)) hR1 hIdentity hX
  have hSub := SyntaxMixedFormulaJudgmentSubst.subst_q _ _ _ _ _ _ _ _ _ _ (eq_symm eqCode) hX
  refine of_eq (shiftedReification_rename w z a A n N r).symm ?_
  let vals : Fin 3 → Fin l := Fin.cases (vr 0) (SyntaxAtomSyntax.two (vr 5) (vr 7))
  apply HornBinderRules.intro_many 3 _ vals
  have slotMap : assign 3 vals ∘ slot 3 = vals := funext (assign_slot 3 vals)
  exact of_eq (by simp only [shiftedReificationData_rename, assign_old, slotMap])
    (show Derives Δ (shiftedReificationData (r w) (r z) (r a) (r A) (r n) (r N) vals) from
      .conjI (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ r) (lift hShift))
        (.conjI (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (lift hZero))
          (.conjI (of_eq (IndexTermImageCodeSyntax.converted_rename true _ _ _ _ _ _ r) (lift hDirect)) hSub)))

private def weakeningReificationSeed {m} (w z a A n child N : Fin m)
    (u v : Fin 4 → Fin m) : Formula m :=
  (WeakenFreeProgramSyntax.ready w z a A n child (u 0) (u 1) (u 2) (u 3)).conj
    ((SyntaxVariableTableSyntax.identity false w A z (v 0)).conj
      ((SyntaxVariableTableSyntax.identity true w A z (v 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings w (v 0) (v 1) z A A z (v 2) (v 3)).conj
          (substituted w (v 2) (v 3) z A A z child N))))

private theorem weakeningReificationSeed_rename {m l} (w z a A n child N : Fin m)
    (u v : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (weakeningReificationSeed w z a A n child N u v).rename r =
      weakeningReificationSeed (r w) (r z) (r a) (r A) (r n) (r child) (r N) (r ∘ u) (r ∘ v) := by
  simp only [weakeningReificationSeed, Formula.rename, WeakenFreeProgramSyntax.ready_rename,
    SyntaxVariableTableSyntax.identity_rename, SyntaxMixedImageCodeSyntax.encodings_rename,
    substituted_rename, Function.comp_apply]

private theorem reify_weak_from_seed {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N : Fin m) (u v : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h : Derives Γ (weakeningReificationSeed w z a A n child N u v)) :
    Derives Γ (shiftedReification w z a A n N) := by
  let out := shiftedReification w z a A n N
  have hShift := Derives.conjL (.conjR (.conjL h))
  have hLists := SyntaxMixedImageCodePairs.term_lists w (v 0) (v 1) z A A z (v 2) (v 3)
    (.conjL (.conjR (.conjR (.conjR h))))
  have hBound := Derives.conjL (.conjR (.conjL hLists))
  have hDirect := IndexTermImageCodeExistence.exists_code hZ true w (u 1) a A z hw
    (.conjI hBound (SyntaxFreeShiftCode.map_code w a A (u 1) hShift))
  refine eliminate_objects hZ 1 (fun r x => IndexTermImageCodeSyntax.converted true (r w) (r (u 1))
    (x 0) (r a) (r A) (r z)) hDirect out ?_
  intro l Δ r x hZ1 lift hX
  have hShift1 := of_eq (SyntaxFreeShiftSyntax.shiftCode_rename w a A (u 1) r) (lift hShift)
  refine eliminate_objects hZ1 1 (fun s g => (SyntaxMapCodeSyntax.encoded (s (r w)) (g 0) (s (r a))
    (s (r A)) (s (r (u 1)))).conj (SyntaxFreeShiftSyntax.shiftMap (s (r w)) (s (r a)) (s (r A)) (g 0)))
    hShift1 (out.rename r) ?_
  intro l1 Δ1 s g hZ2 move hGraph
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hw2 := of_eq (omega_rename w e) (carry hw)
  have hSeed := of_eq (weakeningReificationSeed_rename w z a A n child N u v e) (carry h)
  have hJ := Derives.conjL (.conjL hSeed)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine with_reification_identity hZ2 (e w) (e z) (e A) (e (u 0)) hw2 (carry (.conjL hBound)) hJ
    (out.rename e) ?_
  intro l2 Δ2 t I U V hZ3 finish hI hEnv
  let ρ := t ∘ e
  have lift2 {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e t) (finish (carry hF))
  have hSeed2 := of_eq (weakeningReificationSeed_rename w z a A n child N u v ρ) (lift2 h)
  have hReady := Derives.conjL hSeed2
  have hReify := Derives.conjR hSeed2
  have hReifyData := Derives.conjR (.conjR hReify)
  have hG1 := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (finish (.conjL hGraph))
  have hG2 := of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ t) (finish (.conjR hGraph))
  have hX2 := of_eq (IndexTermImageCodeSyntax.converted_rename true _ _ _ _ _ _ (t ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s t) (finish (move hX)))
  let oldTables : Fin 4 → Fin l2 := reifyFour (ρ (u 1)) (t (g 0)) (ρ (u 2)) (ρ (u 3))
  let newTables : Fin 4 → Fin l2 := reifyFour (ρ (v 1)) (ρ (v 2)) (ρ (v 3)) (t (s (x 0)))
  let vals : Fin 8 → Fin l2 := Fin.addCases (motive := fun _ => Fin l2) oldTables newTables
  have hInputs : Derives Δ2 (weakeningReificationInputs (ρ w) (ρ z) (ρ a) (ρ A) vals) :=
    .conjI (of_eq (omega_rename w ρ) (lift2 hw)) (.conjI (of_eq (empty_rename z ρ) (lift2 hz))
      (.conjI hG1 (.conjI hG2 (.conjI (.conjR (.conjL (.conjR (.conjR hReady))))
        (.conjI (.conjL (.conjR hReify)) (.conjI (.conjR (.conjL hReifyData)) hX2))))))
  have hw3 := Derives.conjL hInputs
  have hW := Derives.impE (.conjL (FormulaTransformRecursionCorrectness.execution_iff hZ3
    (ρ w) (ρ (u 2)) (ρ (u 3)) (ρ z) (ρ a) (ρ z) (ρ A) (ρ n) (ρ child) hw3))
    (.conjR (.conjR (.conjR hReady)))
  refine of_eq (SourceAlgebra.rename_comp out e t).symm ?_
  refine of_eq (shiftedReification_rename w z a A n N ρ).symm ?_
  exact reify_weak_from_images hZ3 (ρ w) (ρ z) (ρ a) (ρ A) (ρ n) (ρ child) (ρ N) I (ρ (u 0)) U V
    vals hInputs (.conjL (.conjR hReady))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ ρ) (lift2 (.conjL hLists))) hI
    (.conjL hReady) hEnv hW (.conjR hReifyData)

private theorem reify_weakening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child N : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hWeak : Derives Γ (WeakenFreeProgramSyntax.executed w z a A n child))
    (hReify : Derives Γ (ForcingOpenCode.reified w z A child N)) :
    Derives Γ (shiftedReification w z a A n N) := by
  let out := shiftedReification w z a A n N
  refine eliminate_objects hZ 4 (fun r u => WeakenFreeProgramSyntax.ready (r w) (r z) (r a) (r A)
    (r n) (r child) (u 0) (u 1) (u 2) (u 3)) hWeak out ?_
  intro l Δ r u hZ1 lift hReady
  have hR := of_eq (ForcingOpenCode.reified_rename w z A child N r) (lift hReify)
  refine eliminate_objects hZ1 4
    (fun s v => (SyntaxVariableTableSyntax.identity false (s (r w)) (s (r A)) (s (r z)) (v 0)).conj
      ((SyntaxVariableTableSyntax.identity true (s (r w)) (s (r A)) (s (r z)) (v 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings (s (r w)) (v 0) (v 1) (s (r z)) (s (r A)) (s (r A))
          (s (r z)) (v 2) (v 3)).conj (substituted (s (r w)) (v 2) (v 3) (s (r z)) (s (r A)) (s (r A))
            (s (r z)) (s (r child)) (s (r N))))))
    (.conjR hR) (out.rename r) ?_
  intro l1 Δ1 s v hZ2 move hData
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hReady2 := of_eq (WeakenFreeProgramSyntax.ready_rename _ _ _ _ _ _ _ _ _ _ s) (move hReady)
  have hr := reify_weak_from_seed hZ2 (e w) (e z) (e a) (e A) (e n) (e child) (e N) (s ∘ u) v
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz)) (.conjI hReady2 hData)
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (of_eq (shiftedReification_rename w z a A n N e).symm hr)

/-- Object-level reification of an actual free-scope weakening. The same
original index shift is interpreted as bound terms, with all lists and the
direct mixed substitution witnessed in the object language. -/
theorem weakening_reification_kernel_certificate {m} (w z a A n child N : Fin m) :
    let E := (omega w).conj ((empty z).conj ((WeakenFreeProgramSyntax.executed w z a A n child).conj
      (ForcingOpenCode.reified w z A child N)))
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence ((E.imp (shiftedReification w z a A n N)).close)) := by
  intro E
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  exact reify_weakening (ZFContext.add (ZFContext.source_ZF m) E) w z a A n child N
    (.conjL h) (.conjL (.conjR h)) (.conjL (.conjR (.conjR h))) (.conjR (.conjR (.conjR h)))


private theorem parent_reification_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A R S g K L V x u t o : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S z a a z x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w L V a z A z u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w K L z a A z x o)) :
    Derives Γ (.equal t o) := by
  have hx := SyntaxCodedMixedTermTyping.source_type w R S z a a z x u h0
  apply Derives.disjE (.conjR hx)
  · let B := SyntaxTermSyntax.branch true w z x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r z)).conj (SyntaxVariableSyntax.code true (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i _ lift hCode
    exact .botE (.impE (empty_at (r z) (i 0) (of_eq (empty_rename z r) (lift (add hz B)))) (.conjL hCode))
  · let B := SyntaxTermSyntax.branch false w a x
    have hb : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    refine eliminate_objects (ZFContext.add hZ B) 1
      (fun r i => (Formula.mem (i 0) (r a)).conj (SyntaxVariableSyntax.code false (r w) (i 0) (r x)))
      hb (.equal t o) ?_
    intro l Δ r i hZ1 lift hCode
    have hw1 := of_eq (omega_rename w r) (lift (add hw B))
    have hg1 := of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g r) (lift (add hg B))
    have he1 := of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S r) (lift (add he B))
    have h0' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (add h0 B))
    have h1' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (add h1 B))
    have h3' := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (add h3 B))
    have lists {r0 s0 b f c d n q : Fin l}
        (hq : Derives Δ (SyntaxCodedMixedTermSyntax.substituted (r w) r0 s0 b f c d n q)) :=
      Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
    have huField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 false
      (r w) (r R) (r S) (r z) (r a) (r a) (r z) (r x) (r u) (i 0) hw1 (lists h0') (.conjR hCode))) h0'
    have huEdge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ _ _ he1)) huField
    have hu := Derives.impE (.conjL (SyntaxVariableTableFields.identity_at hZ1 true (r w) (r a)
      (r z) (r g) (i 0) (r u) hg1 (.conjL huField))) huEdge
    have ht := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 true
      (r w) (r L) (r V) (r a) (r z) (r A) (r z) (r u) (r t) (i 0) hw1 (lists h1') hu)) h1'
    have ho := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 false
      (r w) (r K) (r L) (r z) (r a) (r A) (r z) (r x) (r o) (i 0) hw1 (lists h3') (.conjR hCode))) h3'
    exact StructuralListFieldValues.unique hZ1 (r w) (r L) (i 0) (r t) (r o) hw1
      (SyntaxVariableDecode.index_natural false (r w) (i 0) (r x) (.conjR hCode)) (.conjR ht) (.conjR ho)

private theorem parent_reification_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A R S g K L I J U V : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z)) :
    Derives Γ (ForcingTermDiagram.diagram w (reifyFour z a A A) (reifyFour a z z z)
      (reifyFour R L U K) (reifyFour S V V L)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let b := reifyFour (r z) (r a) (r A) (r A)
  let f := reifyFour (r a) (r z) (r z) (r z)
  let B := reifyFour (r R) (r L) (r U) (r K)
  let F := reifyFour (r S) (r V) (r V) (r L)
  let E := (ForcingTermDiagram.step (r w) b f B F 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step (r w) b f B F 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step (r w) b f B F 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step (r w) b f B F 3 (s 0) (s 4))))
  let Δ := Context.add E (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have carry {Q : Formula m} (hQ : Derives Γ Q) := HornBinderRules.under_body 5 hQ E
  have hZ1 := HornBinderRules.zf_body 5 hZ E
  have hw1 := of_eq (omega_rename w r) (carry hw)
  have hId := ForcingBinderFormula.identity_term_output hZ1 (r w) (r A) (r z) (r I) (r J) (r U) (r V)
    (s 2) (s 3) hw1
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (.conjL (.conjR (.conjR hE)))
  exact eq_trans (eq_symm hId) (parent_reification_term hZ1 (r w) (r z) (r a) (r A)
    (r R) (r S) (r g) (r K) (r L) (r V) (s 0) (s 1) (s 2) (s 4) hw1
    (of_eq (empty_rename z r) (carry hz))
    (of_eq (SyntaxVariableTableSyntax.identity_rename true _ _ _ _ r) (carry hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ r) (carry he))
    (.conjL hE) (.conjL (.conjR hE)) (.conjR (.conjR (.conjR hE))))

private def reifiedBoundShiftData {m} (w z a A P N : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  (SyntaxFreeShiftSyntax.shiftCode w a A (v 0)).conj
    ((SyntaxIdentityMapSyntax.identityCode w z (v 1)).conj
      (SyntaxRenameJudgmentSyntax.renamed w (v 0) (v 1) a z A z P N))

private theorem reifiedBoundShiftData_rename {m l} (w z a A P N : Fin m) (v : Fin 2 → Fin m)
    (r : Fin m → Fin l) :
    (reifiedBoundShiftData w z a A P N v).rename r =
      reifiedBoundShiftData (r w) (r z) (r a) (r A) (r P) (r N) (r ∘ v) := by
  simp only [reifiedBoundShiftData, Formula.rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    SyntaxIdentityMapSyntax.identityCode_rename, SyntaxRenameJudgmentSyntax.renamed_rename, Function.comp_apply]

private def reifiedBoundShift {m} (w z a A P N : Fin m) : Formula m :=
  existsMany 2 (reifiedBoundShiftData (old 2 w) (old 2 z) (old 2 a) (old 2 A) (old 2 P) (old 2 N) (slot 2))

private theorem reifiedBoundShift_rename {m l} (w z a A P N : Fin m) (r : Fin m → Fin l) :
    (reifiedBoundShift w z a A P N).rename r = reifiedBoundShift (r w) (r z) (r a) (r A) (r P) (r N) := by
  have h : lift 2 r ∘ slot 2 = slot 2 := funext (lift_slot 2 r)
  simp only [reifiedBoundShift, existsMany_rename, reifiedBoundShiftData_rename, lift_old, h]

private theorem parent_reified_shift_at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n P N R S g I J U V : Fin m) (v : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w z J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J U V A z A z))
    (hParent : Derives Γ (substituted w R S z a a z n P))
    (hDirect : Derives Γ (shiftedReificationData w z a A n N v)) :
    Derives Γ (reifiedBoundShift w z a A P N) := by
  let out := reifiedBoundShift w z a A P N
  have hScope := SyntaxMixedFormulaJudgment.target_type w R S z a a z n P hParent
  have hShift := Derives.conjL hDirect
  have hMaps : Derives Γ (IndexTermImageCodeSyntax.environment w (v 0) J (v 2) V a z A z) :=
    .conjI (.conjL (.conjR (.conjR hDirect))) (.conjR hEnv)
  have hCandidate := SyntaxRenameOutputInduction.actual_exists hZ w (v 0) J a z A z P hw
    (.conjI hScope (IndexTermImageEnvironment.source_codes w (v 0) J (v 2) V a z A z hMaps))
  refine eliminate_objects hZ 1 (fun r x => SyntaxRenameJudgmentSyntax.renamed (r w) (r (v 0)) (r J)
    (r a) (r z) (r A) (r z) (r P) (x 0)) hCandidate out ?_
  intro l Δ r x hZ1 lift hX
  let v1 := r ∘ v
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hI1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w A I r) (lift hI)
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w z J r) (lift hJ)
  have hEnv1 := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hEnv)
  have hMaps1 := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hMaps)
  have hMixed := IndexFormulaRenameInduction.forward hZ1 (r w) (v1 0) (r J) (v1 2) (r V)
    (r a) (r z) (r A) (r z) (r P) (x 0) hw1 hMaps1 hX
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hMixed
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 (r w) (r I) (r J) (r A) (r z) (x 0) hw1 hI1 hJ1 hType
  have hId := IndexFormulaRenameInduction.forward hZ1 (r w) (r I) (r J) (r U) (r V) (r A) (r z)
    (r A) (r z) (x 0) (x 0) hw1 hEnv1 hSelf
  have hDiagram := parent_reification_diagram hZ1 (r w) (r z) (r a) (r A)
    (r R) (r S) (r g) (v1 1) (v1 2) (r I) (r J) (r U) (r V) hw1
    (of_eq (empty_rename z r) (lift hz))
    (of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g r) (lift hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S r) (lift he)) hI1 hJ1 hEnv1
  have hD := of_eq (shiftedReificationData_rename w z a A n N v r) (lift hDirect)
  have eqCode := ForcingFormulaInduction.cancel hZ1 (r w) (reifyFour (r z) (r a) (r A) (r A))
    (reifyFour (r a) (r z) (r z) (r z)) (reifyFour (r R) (v1 2) (r U) (v1 1))
    (reifyFour (r S) (r V) (r V) (v1 2)) (r n) (r P) (x 0) (x 0) (r N) hw1 hDiagram
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hParent)) hMixed hId (.conjR (.conjR (.conjR hD)))
  have hRenamed := IndexFormulaRenameBridge.output_subst (r w) (v1 0) (r J) (r a) (r z) (r A)
    (r z) (r P) (x 0) (r N) eqCode hX
  refine of_eq (reifiedBoundShift_rename w z a A P N r).symm ?_
  let vals := SyntaxAtomSyntax.two (v1 0) (r J)
  apply HornBinderRules.intro_many 2 _ vals
  have slotMap : assign 2 vals ∘ slot 2 = vals := funext (assign_slot 2 vals)
  exact of_eq (by simp only [reifiedBoundShiftData_rename, assign_old, slotMap])
    (show Derives Δ (reifiedBoundShiftData (r w) (r z) (r a) (r A) (r P) (r N) vals) from
      .conjI (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename w a A (v 0) r) (lift hShift))
        (.conjI hJ1 hRenamed))


private theorem parent_reified_shift_with_identities {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n P N R S g : Fin m) (v : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity true w a z g))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encoded w g a a z S))
    (hParent : Derives Γ (substituted w R S z a a z n P))
    (hDirect : Derives Γ (shiftedReificationData w z a A n N v)) :
    Derives Γ (reifiedBoundShift w z a A P N) := by
  let out := reifiedBoundShift w z a A P N
  have hScope := Derives.conjL (.conjR (.conjL (.conjR hDirect)))
  refine eliminate_objects hZ 1 (fun r j => SyntaxIdentityMapSyntax.identityCode (r w) (r z) (j 0))
    (SyntaxIdentityCode.exists_code hZ w z hw (.conjR hScope)) out ?_
  intro l Δ r j hZ1 lift hJ
  have hw1 := of_eq (omega_rename w r) (lift hw)
  refine with_reification_identity hZ1 (r w) (r z) (r A) (j 0) hw1 (lift (.conjL hScope)) hJ (out.rename r) ?_
  intro l1 Δ1 s I U V hZ2 move hI hEnv
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine of_eq (reifiedBoundShift_rename w z a A P N e).symm ?_
  exact parent_reified_shift_at_tables hZ2 (e w) (e z) (e a) (e A) (e n) (e P) (e N) (e R) (e S)
    (e g) I (s (j 0)) U V (e ∘ v)
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz))
    (of_eq (SyntaxVariableTableSyntax.identity_rename true w a z g e) (carry hg))
    (of_eq (SyntaxMixedImageCodeSyntax.encoded_rename w g a a z S e) (carry he))
    hI (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hJ)) hEnv
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hParent))
    (of_eq (shiftedReificationData_rename w z a A n N v e) (carry hDirect))

private theorem reification_commutes_with_weakening {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a A n child P N : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hWeak : Derives Γ (WeakenFreeProgramSyntax.executed w z a A n child))
    (hParent : Derives Γ (ForcingOpenCode.reified w z a n P))
    (hChild : Derives Γ (ForcingOpenCode.reified w z A child N)) :
    Derives Γ (reifiedBoundShift w z a A P N) := by
  let out := reifiedBoundShift w z a A P N
  have hShift := reify_weakening hZ w z a A n child N hw hz hWeak hChild
  refine eliminate_objects hZ 3 (fun r v => shiftedReificationData (r w) (r z) (r a) (r A)
    (r n) (r N) v) hShift out ?_
  intro l Δ r v hZ1 lift hD
  have hR := of_eq (ForcingOpenCode.reified_rename w z a n P r) (lift hParent)
  refine eliminate_objects hZ1 4
    (fun s u => (SyntaxVariableTableSyntax.identity false (s (r w)) (s (r a)) (s (r z)) (u 0)).conj
      ((SyntaxVariableTableSyntax.identity true (s (r w)) (s (r a)) (s (r z)) (u 1)).conj
        ((SyntaxMixedImageCodeSyntax.encodings (s (r w)) (u 0) (u 1) (s (r z)) (s (r a)) (s (r a))
          (s (r z)) (u 2) (u 3)).conj (substituted (s (r w)) (u 2) (u 3) (s (r z)) (s (r a))
            (s (r a)) (s (r z)) (s (r n)) (s (r P))))))
    (.conjR hR) (out.rename r) ?_
  intro l1 Δ1 s u hZ2 move hData
  let e := s ∘ r
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))
  have hTail := Derives.conjR (.conjR hData)
  have hResult := parent_reified_shift_with_identities hZ2 (e w) (e z) (e a) (e A) (e n) (e P) (e N)
    (u 2) (u 3) (u 1) (s ∘ v)
    (of_eq (omega_rename w e) (carry hw)) (of_eq (empty_rename z e) (carry hz))
    (.conjL (.conjR hData)) (.conjR (.conjL hTail)) (.conjR hTail)
    (of_eq (shiftedReificationData_rename _ _ _ _ _ _ v s) (move hD))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (of_eq (reifiedBoundShift_rename w z a A P N e).symm hResult)

/-- The actual reification of the weakened source is the result of applying
the original shift to the bound variables of the actual parent reification.
Both complete index codes and the original rename judgment are object witnesses. -/
theorem weakening_reification_commutes_kernel_certificate {m} (w z a A n child P N : Fin m) :
    let E := (omega w).conj ((empty z).conj ((WeakenFreeProgramSyntax.executed w z a A n child).conj
      ((ForcingOpenCode.reified w z a n P).conj (ForcingOpenCode.reified w z A child N))))
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence ((E.imp (reifiedBoundShift w z a A P N)).close)) := by
  intro E
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  have h : Derives (Context.add E (Source.SetLanguage.ZF.at m)) E := .hyp (Or.inl rfl)
  have hRun := Derives.conjR (.conjR h)
  have hCodes := Derives.conjR hRun
  exact reification_commutes_with_weakening (ZFContext.add (ZFContext.source_ZF m) E) w z a A n child P N
    (.conjL h) (.conjL (.conjR h)) (.conjL hRun) (.conjL hCodes) (.conjR hCodes)


private structure ShiftedNameQuery (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  A : Fin m
  f : Fin m
  b : Fin m
  head : Fin m
  names : Fin m
  extended : Fin m
  parameters : Fin m
  shift : Fin m
  identity : Fin m

private def ShiftedNameQuery.map {m l} (p : ShiftedNameQuery m) (r : Fin m → Fin l) : ShiftedNameQuery l :=
  ⟨r p.w,r p.z,r p.a,r p.A,r p.f,r p.b,r p.head,r p.names,r p.extended,r p.parameters,r p.shift,r p.identity⟩

private def ShiftedNameQuery.namesInput {m} (p : ShiftedNameQuery m) : Formula m :=
  (omega p.w).conj ((Formula.mem p.head p.w).conj
    (StructuralListSyntax.consCode p.w p.head p.names p.extended))

private theorem ShiftedNameQuery.namesInput_rename {m l} (p : ShiftedNameQuery m) (r : Fin m → Fin l) :
    p.namesInput.rename r = (p.map r).namesInput := by
  simp only [ShiftedNameQuery.namesInput, ShiftedNameQuery.map, Formula.rename, omega_rename,
    StructuralListSyntax.consCode_rename]

private def ShiftedNameQuery.maps {m} (p : ShiftedNameQuery m) (v : Fin 4 → Fin m) : Formula m :=
  (SyntaxMapCodeSyntax.encoded p.w (v 0) p.a p.A p.shift).conj
    ((SyntaxFreeShiftSyntax.shiftMap p.w p.a p.A (v 0)).conj
      ((SyntaxMapCodeSyntax.encoded p.w (v 1) p.f p.f p.identity).conj
        ((SyntaxIdentityMapSyntax.identityMap p.w p.f (v 1)).conj
          (IndexTermImageCodeSyntax.environment p.w p.shift p.identity (v 2) (v 3) p.a p.f p.A p.f))))

private theorem ShiftedNameQuery.maps_rename {m l} (p : ShiftedNameQuery m) (v : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (p.maps v).rename r = (p.map r).maps (r ∘ v) := by
  simp only [ShiftedNameQuery.maps, ShiftedNameQuery.map, Formula.rename, SyntaxMapCodeSyntax.encoded_rename,
    SyntaxFreeShiftSyntax.shiftMap_rename, SyntaxIdentityMapSyntax.identityMap_rename,
    IndexTermImageCodeSyntax.environment_rename, Function.comp_apply]

private def ShiftedNameQuery.boundScopes {m} (p : ShiftedNameQuery m) : Fin 4 → Fin m :=
  reifyFour p.a p.A p.z p.z

private def ShiftedNameQuery.freeScopes {m} (p : ShiftedNameQuery m) : Fin 4 → Fin m :=
  reifyFour p.f p.f p.b p.b

private def ShiftedNameQuery.boundLists {m} (p : ShiftedNameQuery m) (U E : Fin m) : Fin 4 → Fin m :=
  reifyFour U p.extended E p.names

private def ShiftedNameQuery.freeLists {m} (p : ShiftedNameQuery m) (V F : Fin m) : Fin 4 → Fin m :=
  reifyFour V p.parameters F p.parameters

private theorem shifted_name_term_at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (bound : Bool) (p : ShiftedNameQuery m) (U V x u t o i j : Fin m)
    (hw : Derives Γ (omega p.w))
    (hx : Derives Γ (SyntaxVariableSyntax.code bound p.w i x))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w U V p.a p.f p.A p.f x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.extended p.parameters p.A p.f p.z p.b u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.names p.parameters p.a p.f p.z p.b x o))
    (image : Derives Γ ((Formula.mem i (SyntaxTermSyntax.limit bound p.a p.f)).conj
      (StructuralListFieldSyntax.field p.w (SyntaxIndexMapSyntax.selectMap bound U V) i u)) →
      Derives Γ (SyntaxVariableSyntax.code bound p.w j u))
    (field : Derives Γ (StructuralListFieldSyntax.field p.w
      (SyntaxIndexMapSyntax.selectMap bound p.extended p.parameters) j t) →
      Derives Γ (StructuralListFieldSyntax.field p.w (SyntaxIndexMapSyntax.selectMap bound p.names p.parameters) i t)) :
    Derives Γ (.equal t o) := by
  have lists {R S a b c d n q : Fin m}
      (hq : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w R S a b c d n q)) :=
    Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
  have hu := image (.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound
    p.w U V p.a p.f p.A p.f x u i hw (lists h0) hx)) h0)
  have ht := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound
    p.w p.extended p.parameters p.A p.f p.z p.b u t j hw (lists h1) hu)) h1
  have ho := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound
    p.w p.names p.parameters p.a p.f p.z p.b x o i hw (lists h3) hx)) h3
  exact StructuralListFieldValues.unique hZ p.w (SyntaxIndexMapSyntax.selectMap bound p.names p.parameters)
    i t o hw (SyntaxVariableDecode.index_natural bound p.w i x hx) (field (.conjR ht)) (.conjR ho)

private theorem shifted_name_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ShiftedNameQuery m) (v : Fin 4 → Fin m) (x u t o : Fin m)
    (hn : Derives Γ p.namesInput) (hm : Derives Γ (p.maps v))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w (v 2) (v 3) p.a p.f p.A p.f x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.extended p.parameters p.A p.f p.z p.b u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.names p.parameters p.a p.f p.z p.b x o)) :
    Derives Γ (.equal t o) := by
  have solve (bound : Bool)
      (hbranch : Derives (Context.add (SyntaxTermSyntax.branch bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x) Γ)
        (SyntaxTermSyntax.branch bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x)) :
      Derives (Context.add (SyntaxTermSyntax.branch bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x) Γ)
        (.equal t o) := by
    let B := SyntaxTermSyntax.branch bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x
    refine eliminate_objects (ZFContext.add hZ B) 1 (fun r i =>
      (Formula.mem (i 0) (r (SyntaxTermSyntax.limit bound p.a p.f))).conj
        (SyntaxVariableSyntax.code bound (r p.w) (i 0) (r x))) hbranch (.equal t o) ?_
    intro l Δ r i hZ1 lift hX
    let pr := p.map r
    let vr := r ∘ v
    have carry {Q : Formula m} (hQ : Derives Γ Q) := lift (add hQ B)
    have hn1 := of_eq (p.namesInput_rename r) (carry hn)
    have hm1 := of_eq (p.maps_rename v r) (carry hm)
    have h01 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h0)
    have h11 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h1)
    have h31 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h3)
    cases bound
    · have hMaps := Derives.conjR (.conjR hm1)
      have hId := Derives.conjL (.conjR hMaps)
      have hEdge := SyntaxIdentityUnique.diagonal_edge pr.w pr.f (vr 1) (i 0) (.conjL hId)
        (.conjR hId) (.conjL hX)
      exact shifted_name_term_at_index hZ1 false pr (vr 2) (vr 3) (r x) (r u) (r t) (r o) (i 0) (i 0)
        (.conjL hn1) (.conjR hX) h01 h11 h31
        (fun h => .impE (.conjL (IndexTermImageCodeFields.at_edge hZ1 false pr.w pr.identity
          (vr 3) pr.f pr.A pr.f (vr 1) (i 0) (i 0) (r u) (.conjR (.conjR (.conjR hMaps)))
          (.conjL hMaps) hEdge)) h) id
    · have hw1 := Derives.conjL hn1
      have hi := SyntaxVariableDecode.index_natural true pr.w (i 0) (r x) (.conjR hX)
      refine InternalProofTemplates.eliminate_successor hZ1 pr.w (i 0) hw1 hi (.equal (r t) (r o)) ?_
      intro l1 Δ1 s j hZ2 move hs
      let ps := pr.map s
      let vs := s ∘ vr
      have hn2 := of_eq (pr.namesInput_rename s) (move hn1)
      have hm2 := of_eq (pr.maps_rename vr s) (move hm1)
      have h02 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (move h01)
      have h12 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (move h11)
      have h32 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (move h31)
      have hx := of_eq (SyntaxVariableSyntax.code_rename true _ _ _ s) (move (.conjR hX))
      have hGraph := SyntaxFreeShiftGraph.to_graph ps.w ps.a ps.A (vs 0) (.conjL (.conjR hm2))
      have hEdge := Derives.impE (.conjR (SyntaxFreeShiftGraph.edge_iff ps.a (vs 0) (s (i 0)) j hGraph))
        (.conjI (move (.conjL hX)) hs)
      have parentList := Derives.conjL (Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted
        ps.w ps.names ps.parameters ps.a ps.f ps.z ps.b (s (r x)) (s (r o)) h32))
      have tailNatural := Derives.conjL (.conjL (.conjR (.conjR parentList)))
      exact shifted_name_term_at_index hZ2 true ps (vs 2) (vs 3) (s (r x)) (s (r u)) (s (r t)) (s (r o))
        (s (i 0)) j (.conjL hn2) hx h02 h12 h32
        (fun h => .impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 true ps.w ps.shift
          (vs 2) ps.a ps.A ps.f (vs 0) (s (i 0)) j (s (r u))
          (.conjL (.conjR (.conjR (.conjR (.conjR hm2))))) (.conjL hm2) hEdge)) h)
        (StructuralListFieldCons.successor_forward hZ2 ps.w ps.head ps.names ps.extended (s (i 0)) j (s (r t))
          (.conjL hn2) (.conjL (.conjR hn2)) tailNatural (move hi) hs (.conjR (.conjR hn2)))
  have hx := SyntaxCodedMixedTermTyping.source_type p.w (v 2) (v 3) p.a p.f p.A p.f x u h0
  exact .disjE (.conjR hx) (solve true (.hyp (Or.inl rfl))) (solve false (.hyp (Or.inl rfl)))

private theorem shifted_name_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ShiftedNameQuery m) (v : Fin 4 → Fin m) (I J E F : Fin m)
    (hn : Derives Γ p.namesInput) (hm : Derives Γ (p.maps v))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.z I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.b J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w I J E F p.z p.b p.z p.b)) :
    Derives Γ (ForcingTermDiagram.diagram p.w p.boundScopes p.freeScopes
      (p.boundLists (v 2) E) (p.freeLists (v 3) F)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let pr := p.map r
  let R := pr.boundLists (r (v 2)) (r E)
  let S := pr.freeLists (r (v 3)) (r F)
  let B := (ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 3 (s 0) (s 4))))
  let Δ := Context.add B (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have carry {Q : Formula m} (hQ : Derives Γ Q) := HornBinderRules.under_body 5 hQ B
  have hn1 := of_eq (p.namesInput_rename r) (carry hn)
  have hm1 := of_eq (p.maps_rename v r) (carry hm)
  have hZ1 := HornBinderRules.zf_body 5 hZ B
  have hId := ForcingBinderFormula.identity_term_output hZ1 pr.w pr.z pr.b (r I) (r J) (r E) (r F)
    (s 2) (s 3) (.conjL hn1)
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (.conjL (.conjR (.conjR hB)))
  exact eq_trans (eq_symm hId) (shifted_name_term hZ1 pr (r ∘ v) (s 0) (s 1) (s 2) (s 4)
    hn1 hm1 (.conjL hB) (.conjL (.conjR hB)) (.conjR (.conjR (.conjR hB))))


private theorem with_shifted_name_maps {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ShiftedNameQuery m) (hw : Derives Γ (omega p.w))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode p.w p.a p.A p.shift))
    (hIdentity : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.identity)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v : Fin 4 → Fin l),
      ZFContext.Evidence Δ → (∀ {Q : Formula m}, Derives Γ Q → Derives Δ (Q.rename r)) →
      Derives Δ ((p.map r).maps v) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine eliminate_objects hZ 1 (fun r g =>
    (SyntaxMapCodeSyntax.encoded (r p.w) (g 0) (r p.a) (r p.A) (r p.shift)).conj
      (SyntaxFreeShiftSyntax.shiftMap (r p.w) (r p.a) (r p.A) (g 0))) hShift out ?_
  intro l Δ r g hZ1 lift hg
  have hi := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift hIdentity)
  refine eliminate_objects hZ1 1 (fun s j =>
    (SyntaxMapCodeSyntax.encoded (s (r p.w)) (j 0) (s (r p.f)) (s (r p.f)) (s (r p.identity))).conj
      (SyntaxRenameTermIdentity.diagonal (j 0))) hi (out.rename r) ?_
  intro l1 Δ1 s j hZ2 move hj
  let e := s ∘ r
  let pe := p.map e
  have carry {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ1 (Q.rename e) :=
    of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hQ))
  have hs := of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ e) (carry hShift)
  have hid := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hIdentity)
  have hEnv := IndexTermImageEnvironment.exists_environment hZ2 pe.w pe.shift pe.identity pe.a pe.f pe.A pe.f
    (of_eq (omega_rename p.w e) (carry hw)) (SyntaxFreeShiftCode.map_code _ _ _ _ hs)
    (SyntaxIdentityCode.map_code _ _ _ hid)
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  refine eliminate_objects hZ2 2 (fun t v => IndexTermImageCodeSyntax.environment (t pe.w) (t pe.shift)
    (t pe.identity) (v 0) (v 1) (t pe.a) (t pe.f) (t pe.A) (t pe.f)) hEnv (out.rename e) ?_
  intro l2 Δ2 t v hZ3 finish hE
  let ρ := t ∘ e
  let vals := reifyFour (t (s (g 0))) (t (j 0)) (v 0) (v 1)
  have lift2 {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ2 (Q.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp Q e t) (finish (carry hQ))
  have hG {Q : Formula l} (hQ : Derives Δ Q) : Derives Δ2 (Q.rename (t ∘ s)) :=
    of_eq (SourceAlgebra.rename_comp Q s t) (finish (move hQ))
  have hd := of_eq (SyntaxRenameTermIdentity.diagonal_rename _ t) (finish (.conjR hj))
  have he := of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (finish (.conjL hj))
  have hm : Derives Δ2 ((p.map ρ).maps vals) :=
    .conjI (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ (t ∘ s)) (hG (.conjL hg)))
      (.conjI (of_eq (SyntaxFreeShiftSyntax.shiftMap_rename _ _ _ _ (t ∘ s)) (hG (.conjR hg)))
        (.conjI he (.conjI (.conjI (.conjR he) hd) hE)))
  exact of_eq (SourceAlgebra.rename_comp out e t).symm (use ρ vals hZ3 lift2 hm)

private theorem shifted_name_query_at_maps {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ShiftedNameQuery m) (v : Fin 4 → Fin m) (C Child Q ChildQ : Fin m)
    (hn : Derives Γ p.namesInput) (hm : Derives Γ (p.maps v))
    (hRename : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.shift p.identity p.a p.f p.A p.f C Child))
    (hParent : Derives Γ (substituted p.w p.names p.parameters p.a p.f p.z p.b C Q))
    (hChild : Derives Γ (substituted p.w p.extended p.parameters p.A p.f p.z p.b Child ChildQ)) :
    Derives Γ (.equal Q ChildQ) := by
  let out := Formula.equal Q ChildQ
  have hw := Derives.conjL hn
  have hEnv := Derives.conjR (.conjR (.conjR (.conjR hm)))
  have hStep := IndexFormulaRenameInduction.forward hZ p.w p.shift p.identity (v 2) (v 3) p.a p.f p.A p.f C Child
    hw hEnv hRename
  have hType := SyntaxMixedFormulaJudgment.target_type p.w p.names p.parameters p.a p.f p.z p.b C Q hParent
  have hScope := Derives.conjR (FormulaCodeProperties.guards p.w Q p.z p.b hType)
  refine eliminate_objects hZ 1 (fun r j => SyntaxIdentityMapSyntax.identityCode (r p.w) (r p.b) (j 0))
    (SyntaxIdentityCode.exists_code hZ p.w p.b hw (.conjR hScope)) out ?_
  intro l Δ r j hZ1 lift hJ
  refine with_reification_identity hZ1 (r p.w) (r p.b) (r p.z) (j 0)
    (of_eq (omega_rename _ r) (lift hw)) (lift (.conjL hScope)) hJ (out.rename r) ?_
  intro l1 Δ1 s I E F hZ2 move hI hId
  let e := s ∘ r
  let pe := p.map e
  have carry {H : Formula m} (hH : Derives Γ H) : Derives Δ1 (H.rename e) :=
    of_eq (SourceAlgebra.rename_comp H r s) (move (lift hH))
  have hn1 := of_eq (p.namesInput_rename e) (carry hn)
  have hm1 := of_eq (p.maps_rename v e) (carry hm)
  have hw1 := Derives.conjL hn1
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (move hJ)
  have hChild1 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hChild)
  have hChildType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hChild1
  have hSelf := SyntaxIdentityInduction.reflexive hZ2 pe.w I (s (j 0)) pe.z pe.b (e ChildQ)
    hw1 hI hJ1 hChildType
  have hIdentity := IndexFormulaRenameInduction.forward hZ2 pe.w I (s (j 0)) E F pe.z pe.b pe.z pe.b
    (e ChildQ) (e ChildQ) hw1 hId hSelf
  have hDiagram := shifted_name_diagram hZ2 pe (e ∘ v) I (s (j 0)) E F hn1 hm1 hI hJ1 hId
  have hEq := ForcingFormulaInduction.cancel hZ2 pe.w pe.boundScopes pe.freeScopes
    (pe.boundLists (e (v 2)) E) (pe.freeLists (e (v 3)) F) (e C) (e Child) (e ChildQ) (e ChildQ) (e Q) hw1 hDiagram
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hStep)) hChild1 hIdentity
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hParent))
  exact of_eq (SourceAlgebra.rename_comp out r s).symm (eq_symm hEq)

private theorem shifted_name_query {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : ShiftedNameQuery m) (C Child Q ChildQ : Fin m)
    (hn : Derives Γ p.namesInput)
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode p.w p.a p.A p.shift))
    (hIdentity : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.identity))
    (hRename : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.shift p.identity p.a p.f p.A p.f C Child))
    (hParent : Derives Γ (substituted p.w p.names p.parameters p.a p.f p.z p.b C Q))
    (hChild : Derives Γ (substituted p.w p.extended p.parameters p.A p.f p.z p.b Child ChildQ)) :
    Derives Γ (.equal Q ChildQ) := by
  refine with_shifted_name_maps hZ p (.conjL hn) hShift hIdentity (.equal Q ChildQ) ?_
  intro l Δ r v hZ1 lift hm
  exact shifted_name_query_at_maps hZ1 (p.map r) v (r C) (r Child) (r Q) (r ChildQ)
    (of_eq (p.namesInput_rename r) (lift hn)) hm
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (lift hRename))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hParent))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hChild))

private theorem shifted_name_root {m} {Γ : Context m} (p : ShiftedNameQuery m) (G Q ChildQ : Fin m)
    (hEq : Derives Γ (.equal Q ChildQ))
    (hChild : Derives Γ (implication test p.w p.z p.b G ChildQ)) :
    Derives Γ (implication test p.w p.z p.b G Q) := by
  let B := implication test p.w.castSucc p.z.castSucc p.b.castSucc G.castSucc (Fin.last m)
  have atQuery (Y : Fin m) : B.instantiate Y = implication test p.w p.z p.b G Y := by
    simp only [B, Formula.instantiate, implication_rename, Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (atQuery Q) (.eqSubst B (eq_symm hEq) (of_eq (atQuery ChildQ).symm hChild))

/-- Evaluating an actual bound-renamed compilation on the cons-extended
name list produces exactly the same query and transfers the child's Root. -/
theorem strengthening_shifted_query_kernel_certificate {m}
    (w z a A f b head names extended parameters shift identity C Child Q ChildQ G : Fin m) :
    let p : ShiftedNameQuery m := ⟨w,z,a,A,f,b,head,names,extended,parameters,shift,identity⟩
    let E := p.namesInput.conj ((SyntaxFreeShiftSyntax.shiftCode w a A shift).conj
      ((SyntaxIdentityMapSyntax.identityCode w f identity).conj
        ((SyntaxRenameJudgmentSyntax.renamed w shift identity a f A f C Child).conj
          ((substituted w names parameters a f z b C Q).conj
            (substituted w extended parameters A f z b Child ChildQ)))))
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence ((E.imp ((Formula.equal Q ChildQ).conj
        ((implication test w z b G ChildQ).imp (implication test w z b G Q)))).close)) := by
  intro p E
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let Δ := Context.add E (Source.SetLanguage.ZF.at m)
  have h : Derives Δ E := .hyp (Or.inl rfl)
  have hM := Derives.conjR h
  have hR := Derives.conjR (.conjR hM)
  have hEq := shifted_name_query (ZFContext.add (ZFContext.source_ZF m) E) p C Child Q ChildQ
    (.conjL h) (.conjL hM) (.conjL (.conjR hM)) (.conjL hR) (.conjL (.conjR hR)) (.conjR (.conjR hR))
  exact .conjI hEq (.impI (shifted_name_root p G Q ChildQ (add hEq _) (.hyp (Or.inl rfl))))


private structure BoundTemplateMap (m : Nat) where
  w : Fin m
  size : Fin m
  a : Fin m
  A : Fin m
  f : Fin m
  J : Fin m
  I : Fin m
  r : Fin m
  s : Fin m
  R : Fin m
  S : Fin m
  Rnew : Fin m
  Snew : Fin m

private def BoundTemplateMap.map {m l} (p : BoundTemplateMap m) (r : Fin m → Fin l) : BoundTemplateMap l :=
  ⟨r p.w,r p.size,r p.a,r p.A,r p.f,r p.J,r p.I,r p.r,r p.s,r p.R,r p.S,r p.Rnew,r p.Snew⟩

private def BoundTemplateMap.input {k m} (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) : Formula m :=
  (omega p.w).conj ((SyntaxNumeralSyntax.numeral k p.size).conj
    ((SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A p.J).conj
      ((SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f p.I).conj
        ((SyntaxRenameTermIdentity.diagonal p.s).conj
          ((SyntaxForestSyntax.forest k p.w xs p.R).conj ((SyntaxForestSyntax.forest k p.w ys p.Rnew).conj
            ((ForcingAtomicCode.identityImages p.w p.a p.f p.S).conj
              (ForcingAtomicCode.identityImages p.w p.A p.f p.Snew))))))))

private theorem BoundTemplateMap.input_rename {k m l} (p : BoundTemplateMap m) (xs ys : Fin k → Fin m)
    (r : Fin m → Fin l) :
    (p.input xs ys).rename r = (p.map r).input (r ∘ xs) (r ∘ ys) := by
  simp only [BoundTemplateMap.input, BoundTemplateMap.map, Formula.rename, omega_rename,
    SyntaxNumeralSyntax.numeral_rename, SyntaxMapCodeSyntax.encoded_rename, SyntaxRenameTermIdentity.diagonal_rename,
    SyntaxForestSyntax.forest_rename, ForcingAtomicCode.identityImages_rename, Function.comp_def]

private def BoundTemplateMap.boundScopes {m} (p : BoundTemplateMap m) : Fin 4 → Fin m :=
  reifyFour p.size p.a p.A p.A

private def BoundTemplateMap.freeScopes {m} (p : BoundTemplateMap m) : Fin 4 → Fin m :=
  fun _ => p.f

private def BoundTemplateMap.boundLists {m} (p : BoundTemplateMap m) (U E : Fin m) : Fin 4 → Fin m :=
  reifyFour p.R U E p.Rnew

private def BoundTemplateMap.freeLists {m} (p : BoundTemplateMap m) (V F : Fin m) : Fin 4 → Fin m :=
  reifyFour p.S V F p.Snew

private theorem bound_template_term {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (U V x u t o : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w p.J p.I U V p.a p.f p.A p.f))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.R p.S p.size p.f p.a p.f x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w U V p.a p.f p.A p.f u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w p.Rnew p.Snew p.size p.f p.A p.f x o)) :
    Derives Γ (.equal t o) := by
  have ht := SyntaxCodedMixedTermTyping.source_type p.w p.R p.S p.size p.f p.a p.f x u h0
  apply OriginalTermScopeElimination.eliminate p.w p.size p.f x (.equal t o) ht
  intro bound
  let B := SyntaxTermSyntax.branchWitness bound p.w (SyntaxTermSyntax.limit bound p.size p.f) x
  let Δ := Context.add B (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let pr := p.map r
  let i := Fin.last m
  have hb : Derives Δ B := .hyp (Or.inl rfl)
  have hZ1 := ZFContext.under hZ B
  have carry {Q : Formula m} (hQ : Derives Γ Q) := under hQ B
  have hv := of_eq (p.input_rename xs ys r) (carry hi)
  have hw := Derives.conjL hv
  have hMaps := Derives.conjR (.conjR hv)
  have hr := Derives.conjL hMaps
  have hs := Derives.conjL (.conjR hMaps)
  have hDiag := Derives.conjL (.conjR (.conjR hMaps))
  have hLists := Derives.conjR (.conjR (.conjR hMaps))
  have hE := of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv)
  have h01 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h0)
  have h11 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h1)
  have h31 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (carry h3)
  have hCode : Derives Δ (SyntaxVariableSyntax.code bound pr.w i (r x)) := .conjR hb
  have lists {R S a b c d n q : Fin (m+1)}
      (hq : Derives Δ (SyntaxCodedMixedTermSyntax.substituted pr.w R S a b c d n q)) :=
    Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hq)
  have hOld := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 bound
    pr.w pr.R pr.S pr.size pr.f pr.a pr.f (r x) (r u) i hw (lists h01) hCode)) h01
  have hNew := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 bound
    pr.w pr.Rnew pr.Snew pr.size pr.f pr.A pr.f (r x) (r o) i hw (lists h31) hCode)) h31
  have hp := Derives.impE (.conjR (TermTransformProgramCorrectness.checked_iff hZ1 pr.w
    (r U) (r V) pr.a pr.f pr.A pr.f (r u) (r t) hw)) h11
  have hRen := Derives.impE (.conjL (IndexTermImageEnvironment.term_program_iff hZ1 pr.w pr.J pr.I
    (r U) (r V) pr.a pr.f pr.A pr.f pr.r pr.s (r u) (r t) hw hE hr hs)) hp
  cases bound
  · have hu := ForcingMemberGuard.identity_field hZ1 pr.w pr.a pr.f pr.S i (r u)
      (.conjL (.conjR (.conjR hLists))) (.conjL hOld) (.conjR hOld)
    have ho := ForcingMemberGuard.identity_field hZ1 pr.w pr.A pr.f pr.Snew i (r o)
      (.conjR (.conjR (.conjR hLists))) (.conjL hNew) (.conjR hNew)
    have hEdge := SyntaxIdentityUnique.diagonal_edge pr.w pr.f pr.s i (.conjR hs) hDiag (.conjL hOld)
    have hOther := Derives.impE (.conjR (SyntaxRenameTermKnown.known_iff hZ1 false pr.w pr.r pr.s
      pr.a pr.f pr.A pr.f (r u) (r o) i i hw (.conjI (.conjR hr) (.conjR hs)) hu ho))
      (.conjI (.conjL hOld) hEdge)
    exact SyntaxRenameTermUnique.unique hZ1 pr.w pr.r pr.s pr.a pr.f pr.A pr.f (r u) (r t) (r o)
      hw hRen hOther
  · have hBelow := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff hZ1 k pr.size i
      (.conjL (.conjR hv)))) (.conjL hOld)
    refine .impE (SyntaxPositionSyntax.below_imp k i (.equal (r t) (r o)) ?_) hBelow
    intro j
    apply Derives.impI
    let C := SyntaxNumeralSyntax.numeral j.val i
    have hc : Derives (Context.add C Δ) C := .hyp (Or.inl rfl)
    have hZ2 := ZFContext.add hZ1 C
    have hw2 := add hw C
    have hu := Derives.impE (.conjL (SyntaxForestFieldValues.field_at hZ2 k pr.w (r ∘ xs) pr.R j i (r u)
      hw2 (add (.conjL hLists) C) hc)) (add (.conjR hOld) C)
    have ho := Derives.impE (.conjL (SyntaxForestFieldValues.field_at hZ2 k pr.w (r ∘ ys) pr.Rnew j i (r o)
      hw2 (add (.conjL (.conjR hLists)) C) hc)) (add (.conjR hNew) C)
    have hArg := of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry (hArgs j))
    let M := SyntaxRenameTermSyntax.renamed pr.w.castSucc pr.r.castSucc pr.s.castSucc
      pr.a.castSucc pr.f.castSucc pr.A.castSucc pr.f.castSucc (Fin.last (m+1)) (r (ys j)).castSucc
    have atSource (n : Fin (m+1)) : M.instantiate n =
        SyntaxRenameTermSyntax.renamed pr.w pr.r pr.s pr.a pr.f pr.A pr.f n (r (ys j)) := by
      simp only [M, Formula.instantiate, SyntaxRenameTermSyntax.renamed_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    have hArg1 := of_eq (atSource (r u)) (.eqSubst M (eq_symm hu)
      (of_eq (atSource (r (xs j))).symm (add hArg C)))
    have hOther := IndexTermRenameTransport.output_subst pr.w pr.r pr.s pr.a pr.f pr.A pr.f
      (r u) (r (ys j)) (r o) (eq_symm ho) hArg1
    exact SyntaxRenameTermUnique.unique hZ2 pr.w pr.r pr.s pr.a pr.f pr.A pr.f (r u) (r t) (r o)
      hw2 (add hRen C) hOther

private theorem bound_template_diagram {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (U V I E F : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w p.J p.I U V p.a p.f p.A p.f))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I))
    (hId : Derives Γ (IndexTermImageCodeSyntax.environment p.w I p.I E F p.A p.f p.A p.f))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j))) :
    Derives Γ (ForcingTermDiagram.diagram p.w p.boundScopes p.freeScopes
      (p.boundLists U E) (p.freeLists V F)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let pr := p.map r
  let R := pr.boundLists (r U) (r E)
  let S := pr.freeLists (r V) (r F)
  let B := (ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step pr.w pr.boundScopes pr.freeScopes R S 3 (s 0) (s 4))))
  let Δ := Context.add B (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have carry {Q : Formula m} (hQ : Derives Γ Q) := HornBinderRules.under_body 5 hQ B
  have hi1 := of_eq (p.input_rename xs ys r) (carry hi)
  have hZ1 := HornBinderRules.zf_body 5 hZ B
  have hIdentity := ForcingBinderFormula.identity_term_output hZ1 pr.w pr.A pr.f (r I) pr.I (r E) (r F)
    (s 2) (s 3) (.conjL hi1)
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hId))
    (.conjL (.conjR (.conjR hB)))
  exact eq_trans (eq_symm hIdentity) (bound_template_term hZ1 pr (r ∘ xs) (r ∘ ys) (r U) (r V)
    (s 0) (s 1) (s 2) (s 4) hi1
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (fun j => of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry (hArgs j)))
    (.conjL hB) (.conjL (.conjR hB)) (.conjR (.conjR (.conjR hB))))


private theorem bound_template_compare {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (U V N Q candidate result : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w p.J p.I U V p.a p.f p.A p.f))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)))
    (hOld : Derives Γ (substituted p.w p.R p.S p.size p.f p.a p.f N Q))
    (hNew : Derives Γ (substituted p.w p.Rnew p.Snew p.size p.f p.A p.f N result))
    (hCandidate : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f Q candidate)) :
    Derives Γ (.equal candidate result) := by
  let out := Formula.equal candidate result
  have hw := Derives.conjL hi
  have hStep := IndexFormulaRenameInduction.forward hZ p.w p.J p.I U V p.a p.f p.A p.f Q candidate hw hEnv hCandidate
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hStep
  have hA := Derives.conjL (.conjR (FormulaCodeProperties.guards p.w candidate p.A p.f hType))
  refine with_reification_identity hZ p.w p.f p.A p.I hw hA hJ out ?_
  intro l Δ r I E F hZ1 lift hI hId
  let pr := p.map r
  have hi1 := of_eq (p.input_rename xs ys r) (lift hi)
  have hw1 := Derives.conjL hi1
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift hJ)
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 pr.w I pr.I pr.A pr.f (r candidate)
    hw1 hI hJ1 (of_eq (formulaCode_rename _ _ _ _ r) (lift hType))
  have hIdentity := IndexFormulaRenameInduction.forward hZ1 pr.w I pr.I E F pr.A pr.f pr.A pr.f
    (r candidate) (r candidate) hw1 hId hSelf
  have hDiagram := bound_template_diagram hZ1 pr (r ∘ xs) (r ∘ ys) (r U) (r V) I E F hi1
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (lift hEnv)) hI hJ1 hId
    (fun j => of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (lift (hArgs j)))
  exact ForcingFormulaInduction.cancel hZ1 pr.w pr.boundScopes pr.freeScopes
    (pr.boundLists (r U) E) (pr.freeLists (r V) F) (r N) (r Q) (r candidate) (r candidate) (r result) hw1 hDiagram
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hOld))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hStep)) hIdentity
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hNew))

private theorem bound_template_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : BoundTemplateMap m) (xs ys : Fin k → Fin m) (N Q result : Fin m)
    (hi : Derives Γ (p.input xs ys))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I))
    (hArgs : ∀ j, Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)))
    (hOld : Derives Γ (substituted p.w p.R p.S p.size p.f p.a p.f N Q))
    (hNew : Derives Γ (substituted p.w p.Rnew p.Snew p.size p.f p.A p.f N result)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f Q result) := by
  let out := SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f Q result
  have hw := Derives.conjL hi
  have hr := SyntaxMapCodeSyntax.intro_code p.w p.r p.a p.A p.J (.conjL (.conjR (.conjR hi)))
  have hs := SyntaxIdentityCode.map_code p.w p.f p.I hJ
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hOld
  have hCandidate := SyntaxRenameOutputInduction.actual_exists hZ p.w p.J p.I p.a p.f p.A p.f Q hw
    (.conjI hType (.conjI hr hs))
  refine eliminate_objects hZ 1 (fun r v => SyntaxRenameJudgmentSyntax.renamed (r p.w) (r p.J) (r p.I)
    (r p.a) (r p.f) (r p.A) (r p.f) (r Q) (v 0)) hCandidate out ?_
  intro l Δ r v hZ1 lift hC
  let pr := p.map r
  have he := IndexTermImageEnvironment.exists_environment hZ1 pr.w pr.J pr.I pr.a pr.f pr.A pr.f
    (of_eq (omega_rename _ r) (lift hw))
    (of_eq (SyntaxMapCodeSyntax.mapCode_rename _ _ _ _ r) (lift hr))
    (of_eq (SyntaxMapCodeSyntax.mapCode_rename _ _ _ _ r) (lift hs))
  refine eliminate_objects hZ1 2 (fun s x => IndexTermImageCodeSyntax.environment (s pr.w) (s pr.J) (s pr.I)
    (x 0) (x 1) (s pr.a) (s pr.f) (s pr.A) (s pr.f)) he (out.rename r) ?_
  intro l1 Δ1 s x hZ2 move hE
  let e := s ∘ r
  let pe := p.map e
  have carry {H : Formula m} (hH : Derives Γ H) : Derives Δ1 (H.rename e) :=
    of_eq (SourceAlgebra.rename_comp H r s) (move (lift hH))
  have hC2 := of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (move hC)
  have hEq := bound_template_compare hZ2 pe (e ∘ xs) (e ∘ ys) (x 0) (x 1)
    (e N) (e Q) (s (v 0)) (e result) (of_eq (p.input_rename xs ys e) (carry hi))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hJ)) hE
    (fun j => of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry (hArgs j)))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hOld))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hNew)) hC2
  refine of_eq (SourceAlgebra.rename_comp out r s).symm ?_
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
    (IndexFormulaRenameBridge.output_subst pe.w pe.J pe.I pe.a pe.f pe.A pe.f (e Q) (s (v 0)) (e result) hEq hC2)


private theorem atomic_parameter_scope {m} {Γ : Context m} (w a b f size R S N Q : Fin m)
    (he : Derives Γ (.equal b f))
    (hi : Derives Γ (ForcingAtomicCode.identityImages w a b S))
    (hq : Derives Γ (substituted w R S size b a b N Q)) :
    Derives Γ ((ForcingAtomicCode.identityImages w a f S).conj (substituted w R S size f a f N Q)) := by
  let E := (ForcingAtomicCode.identityImages w.castSucc a.castSucc (Fin.last m) S.castSucc).conj
    (substituted w.castSucc R.castSucc S.castSucc size.castSucc (Fin.last m) a.castSucc
      (Fin.last m) N.castSucc Q.castSucc)
  have atScope (c : Fin m) : E.instantiate c =
      (ForcingAtomicCode.identityImages w a c S).conj (substituted w R S size c a c N Q) := by
    simp only [E, Formula.instantiate, Formula.rename, ForcingAtomicCode.identityImages_rename, substituted_rename,
      Fin.lastCases_castSucc, Fin.lastCases_last, id_eq]
  exact of_eq (atScope f) (.eqSubst E he (of_eq (atScope b).symm (.conjI hi hq)))

private theorem atomic_templates_rename {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w a A f J I r s x y X Y Q T : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded w r a A J))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded w s f f I))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f I))
    (hd : Derives Γ (SyntaxRenameTermIdentity.diagonal s))
    (hx : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a f A f x X))
    (hy : Derives Γ (SyntaxRenameTermSyntax.renamed w r s a f A f y Y))
    (hOld : Derives Γ (ForcingAtomicCode.compiled equality Reln w a x y Q))
    (hNew : Derives Γ (ForcingAtomicCode.compiled equality Reln w A X Y T)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w J I a f A f Q T) := by
  let out := SyntaxRenameJudgmentSyntax.renamed w J I a f A f Q T
  refine ForcingAtomicCode.eliminate_compiled hZ equality Reln w a x y Q hOld out ?_
  intro l Δ ρ u hZ1 lift hSize hScope hQuote hForest hImages hQuery
  have hNew1 := of_eq (ForcingAtomicCode.compiled_rename equality Reln w A X Y T ρ) (lift hNew)
  refine ForcingAtomicCode.eliminate_compiled hZ1 equality Reln (ρ w) (ρ A) (ρ X) (ρ Y) (ρ T) hNew1 (out.rename ρ) ?_
  intro l1 Δ1 σ v hZ2 move hSize1 hScope1 hQuote1 hForest1 hImages1 hQuery1
  let e := σ ∘ ρ
  let u1 := σ ∘ u
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (SourceAlgebra.rename_comp F ρ σ) (move (lift hF))
  have hw1 := of_eq (omega_rename w e) (carry hw)
  have hf1 := of_eq (SyntaxNumeralSyntax.numeral_rename _ f e) (carry hf)
  have hSize0 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ σ) (move hSize)
  have hScope0 := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ σ) (move hScope)
  have hQ0 := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ σ) (move hQuery)
  have he0 := SyntaxNumerals.unique hZ2 (k+2) (u1 1) (e f) hScope0 hf1
  have he1 := SyntaxNumerals.unique hZ2 (k+2) (v 1) (e f) hScope1 hf1
  have hSameSize := SyntaxNumerals.unique hZ2 2 (v 0) (u1 0) hSize1 hSize0
  have hQuote0 := of_eq (PureQuotationSyntax.formula_rename _ _ _ σ) (move (.conjL hQuote))
  have hSameCode := PureQuotationSyntax.formula_unique hZ2 (ForcingAtomicCode.template equality Reln)
    (e w) (v 2) (u1 2) hw1 (.conjL hQuote1) hQuote0
  have hP0 := atomic_parameter_scope (e w) (e a) (u1 1) (e f) (u1 0) (u1 3) (u1 4) (u1 2) (e Q)
    he0 (of_eq (ForcingAtomicCode.identityImages_rename _ _ _ _ σ) (move hImages)) hQ0
  have hP1 := atomic_parameter_scope (e w) (e A) (v 1) (e f) (v 0) (v 3) (v 4) (v 2) (e T) he1 hImages1 hQuery1
  have hN := SyntaxMixedFormulaJudgmentSubst.subst_n _ _ _ _ _ _ _ _ _ _ hSameCode (.conjR hP1)
  have hNewQuery := SyntaxMixedFormulaJudgmentSubst.subst_a _ _ _ _ _ _ _ _ _ _ hSameSize hN
  let p : BoundTemplateMap l1 :=
    ⟨e w,u1 0,e a,e A,e f,e J,e I,e r,e s,u1 3,u1 4,v 3,v 4⟩
  let xs := SetLanguage.args2 (e y) (e x)
  let ys := SetLanguage.args2 (e Y) (e X)
  have hF0 : Derives Δ1 (SyntaxForestSyntax.forest 2 (e w) xs (u1 3)) :=
    of_eq (by simp only [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]; rfl) (move hForest)
  have hInputs : Derives Δ1 (p.input xs ys) :=
    .conjI hw1 (.conjI hSize0 (.conjI (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hr))
      (.conjI (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (carry hs))
        (.conjI (of_eq (SyntaxRenameTermIdentity.diagonal_rename _ e) (carry hd))
          (.conjI hF0 (.conjI hForest1 (.conjI (.conjL hP0) (.conjL hP1))))))))
  have hArgs (j : Fin 2) : Derives Δ1 (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f (xs j) (ys j)) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hy)
    · have he : i = 0 := by omega
      subst i
      exact of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry hx)
  refine of_eq (SourceAlgebra.rename_comp out ρ σ).symm ?_
  exact of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
    (bound_template_rename hZ2 p xs ys (u1 2) (e Q) (e T) hInputs
      (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hi)) hArgs (.conjR hP0) hNewQuery)


private structure AtomicRenameFrame (m : Nat) where
  w : Fin m
  z : Fin m
  a : Fin m
  A : Fin m
  B : Fin m
  C : Fin m
  D : Fin m
  f : Fin m
  j : Fin m
  J : Fin m
  K : Fin m
  I : Fin m
  r : Fin m
  s0 : Fin m
  s : Fin m
  n : Fin m
  N : Fin m
  Q : Fin m
  T : Fin m

private def AtomicRenameFrame.map {m l} (p : AtomicRenameFrame m) (r : Fin m → Fin l) : AtomicRenameFrame l :=
  ⟨r p.w,r p.z,r p.a,r p.A,r p.B,r p.C,r p.D,r p.f,r p.j,r p.J,r p.K,r p.I,r p.r,r p.s0,r p.s,r p.n,r p.N,r p.Q,r p.T⟩

private def AtomicRenameFrame.out {m} (p : AtomicRenameFrame m) : Formula m :=
  SyntaxRenameJudgmentSyntax.renamed p.w p.J p.I p.a p.f p.A p.f p.Q p.T

private theorem AtomicRenameFrame.out_rename {m l} (p : AtomicRenameFrame m) (r : Fin m → Fin l) :
    p.out.rename r = (p.map r).out := SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r

private structure AtomicRenameInputs {k m} (Γ : Context m) (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (p : AtomicRenameFrame m) : Prop where
  zf : ZFContext.Evidence Γ
  omega : Derives Γ (omega p.w)
  zero : Derives Γ (empty p.z)
  free : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) p.f)
  first : Derives Γ (successor p.A p.a)
  second : Derives Γ (successor p.B p.A)
  third : Derives Γ (successor p.C p.B)
  fourth : Derives Γ (successor p.D p.C)
  boundMap : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A p.J)
  emptyMap : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s0 p.z p.z p.K)
  freeMap : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f p.I)
  identity : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f p.I)
  diagonal : Derives Γ (SyntaxRenameTermIdentity.diagonal p.s)
  rename : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.K p.a p.z p.A p.z p.n p.N)
  parent : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a p.n p.Q)
  child : Derives Γ (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.A p.N p.T)

private theorem AtomicRenameInputs.map {k m l} {Γ : Context m} {Δ : Context l} {Reln : Formula (k+2)}
    {Dom : Formula (k+1)} {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (r : Fin m → Fin l) (hZ : ZFContext.Evidence Δ)
    (carry : ∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) :
    AtomicRenameInputs Δ Reln Dom (p.map r) :=
  ⟨hZ, of_eq (omega_rename _ r) (carry h.omega), of_eq (empty_rename _ r) (carry h.zero),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (carry h.free),
    of_eq (successor_rename _ _ r) (carry h.first), of_eq (successor_rename _ _ r) (carry h.second),
    of_eq (successor_rename _ _ r) (carry h.third), of_eq (successor_rename _ _ r) (carry h.fourth),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry h.boundMap),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry h.emptyMap),
    of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (carry h.freeMap),
    of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry h.identity),
    of_eq (SyntaxRenameTermIdentity.diagonal_rename _ r) (carry h.diagonal),
    of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (carry h.rename),
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h.parent),
    of_eq (ForcingCodeRecursion.compiled_rename Reln Dom _ _ _ _ _ _ _ r) (carry h.child)⟩

private theorem atomic_extend_term {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p) (x X : Fin m)
    (hx : Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s0 p.a p.z p.A p.z x X)) :
    Derives Γ (SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f x X) := by
  apply Derives.disjE (.conjR hx)
  · exact SyntaxRenameTermSyntax.intro_renamed true p.w p.r p.s p.a p.f p.A p.f x X
      (.conjI (add (.conjR h.boundMap) _) (add (.conjR h.freeMap) _)) (.hyp (Or.inl rfl))
  · let B := SyntaxRenameTermSyntax.branch false p.w p.s0 p.z x X
    have hf : Derives (Context.add B Γ) B := .hyp (Or.inl rfl)
    have hType := SyntaxRenameTermTyping.source_branch false p.w p.s0 p.z x X hf
    let F := SyntaxTermSyntax.branchWitness false p.w p.z x
    apply SyntaxTermSyntax.eliminate_branch false p.w p.z x _ hType
    have hF : Derives (Context.add F (Context.image Formula.raise (Context.add B Γ))) F := .hyp (Or.inl rfl)
    have hz := of_eq (empty_rename _ Fin.castSucc) (under (add h.zero B) F)
    exact .botE (.impE (empty_at p.z.castSucc (Fin.last m) hz) (.conjL hF))

private theorem atomic_compiler_cases {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (hn : Derives Γ (.mem p.n p.w)) (hN : Derives Γ (.mem p.N p.w))
    (hOld : Derives Γ (SyntaxAtomSyntax.atomic p.w p.a p.z p.n))
    (hNew : Derives Γ (SyntaxAtomSyntax.atomic p.w p.A p.z p.N)) :
    Derives Γ ((ForcingAtomCode.compiled Reln p.w p.a p.z p.n p.Q).conj
      (ForcingAtomCode.compiled Reln p.w p.A p.z p.N p.T)) :=
  .conjI (ForcingCodeUnary.atomic h.zf Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C p.n p.Q
    h.omega hn h.first h.second h.third hOld h.parent)
    (ForcingCodeUnary.atomic h.zf Reln Dom p.w p.z p.f p.j p.A p.B p.C p.D p.N p.T
      h.omega hN h.second h.third h.fourth hNew h.child)

private theorem compiler_renames_equality {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (x y X Y : Fin m) (hd : Derives Γ (SyntaxRenameAtomSyntax.equalityData
      p.w p.r p.s0 p.a p.z p.A p.z p.n p.N x y X Y)) :
    Derives Γ p.out := by
  have hOld := Derives.conjL hd
  have hNew := Derives.conjL (.conjR hd)
  have hx := Derives.conjL (.conjR (.conjR hd))
  have hy := Derives.conjR (.conjR (.conjR hd))
  have hP : Derives Γ (SyntaxAtomSyntax.equalAt p.w p.a p.z x y p.n) :=
    .conjI (.conjI (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hy)) hOld
  have hC : Derives Γ (SyntaxAtomSyntax.equalAt p.w p.A p.z X Y p.N) :=
    .conjI (.conjI (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hy)) hNew
  have ha := atomic_compiler_cases h
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hOld)
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hNew)
    (.disjR (.disjR (SyntaxAtomLogic.intro_equality _ _ _ _ _ _ hP)))
    (.disjR (.disjR (SyntaxAtomLogic.intro_equality _ _ _ _ _ _ hC)))
  exact atomic_templates_rename h.zf true Reln p.w p.a p.A p.f p.J p.I p.r p.s x y X Y p.Q p.T
    h.omega h.free h.boundMap h.freeMap h.identity h.diagonal (atomic_extend_term h x X hx) (atomic_extend_term h y Y hy)
    (ForcingAtomCode.equal_output h.zf Reln p.w p.a p.z p.n x y p.Q h.omega hP (.conjL ha))
    (ForcingAtomCode.equal_output h.zf Reln p.w p.A p.z p.N X Y p.T h.omega hC (.conjR ha))

private theorem compiler_renames_member {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (sym x y X Y : Fin m) (hd : Derives Γ (SyntaxRenameAtomSyntax.membershipData
      p.w p.r p.s0 p.a p.z p.A p.z p.n p.N sym x y X Y)) :
    Derives Γ p.out := by
  have hOld := Derives.conjL (.conjR hd)
  have hNew := Derives.conjL (.conjR (.conjR hd))
  have hx := Derives.conjL (.conjR (.conjR (.conjR hd)))
  have hy := Derives.conjR (.conjR (.conjR (.conjR hd)))
  have hP : Derives Γ (SyntaxAtomSyntax.memberAt p.w p.a p.z sym x y p.n) :=
    .conjI (.conjI (.conjL hd) (.conjI (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.source_term _ _ _ _ _ _ _ _ _ hy))) hOld
  have hC : Derives Γ (SyntaxAtomSyntax.memberAt p.w p.A p.z sym X Y p.N) :=
    .conjI (.conjI (.conjL hd) (.conjI (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hx)
      (SyntaxRenameTermTyping.target_term _ _ _ _ _ _ _ _ _ hy))) hNew
  have ha := atomic_compiler_cases h
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hOld)
    (SyntaxNodeInjective.constructor_range h.zf _ _ _ _ _ h.omega hNew)
    (.disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ hP)))
    (.disjR (.disjL (SyntaxAtomLogic.intro_member _ _ _ _ _ _ _ hC)))
  exact atomic_templates_rename h.zf false Reln p.w p.a p.A p.f p.J p.I p.r p.s x y X Y p.Q p.T
    h.omega h.free h.boundMap h.freeMap h.identity h.diagonal (atomic_extend_term h x X hx) (atomic_extend_term h y Y hy)
    (ForcingAtomCode.member_output h.zf Reln p.w p.a p.z p.n sym x y p.Q h.omega hP (.conjL ha))
    (ForcingAtomCode.member_output h.zf Reln p.w p.A p.z p.N sym X Y p.T h.omega hC (.conjR ha))


private theorem AtomicRenameInputs.add {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p) (F : Formula m) :
    AtomicRenameInputs (Context.add F Γ) Reln Dom p :=
  ⟨ZFContext.add h.zf F, SourceLogic.add h.omega F, SourceLogic.add h.zero F, SourceLogic.add h.free F, SourceLogic.add h.first F, SourceLogic.add h.second F,
    SourceLogic.add h.third F, SourceLogic.add h.fourth F, SourceLogic.add h.boundMap F, SourceLogic.add h.emptyMap F, SourceLogic.add h.freeMap F, SourceLogic.add h.identity F,
    SourceLogic.add h.diagonal F, SourceLogic.add h.rename F, SourceLogic.add h.parent F, SourceLogic.add h.child F⟩

private theorem compiler_renames_nullary {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (truth : Bool) (hc : Derives Γ (SyntaxAtomSyntax.nullary truth p.w p.a p.z p.n)) :
    Derives Γ p.out := by
  have hBoth : Derives Γ (SyntaxRenameAtomSyntax.nullary truth p.w p.a p.z p.A p.z p.n p.N) := by
    cases truth
    · exact SyntaxRenameTagCases.of_renamed h.zf 0 0 p.w p.J p.K p.r p.s0 p.a p.z p.A p.z p.n p.N
        Fin.elim0 h.omega h.boundMap h.emptyMap (.conjR hc) h.rename
    · exact SyntaxRenameTagCases.of_renamed h.zf 1 0 p.w p.J p.K p.r p.s0 p.a p.z p.A p.z p.n p.N
        Fin.elim0 h.omega h.boundMap h.emptyMap (.conjR hc) h.rename
  have hOther := Derives.conjR hBoth
  have typed (b n : Fin m) (hC : Derives Γ (SyntaxAtomSyntax.nullary truth p.w b p.z n)) :
      Derives Γ (formulaCode p.w n b p.z) :=
    .impE (.conjR (FormulaCodeKnownAtomic.nullary_iff h.zf truth p.w b p.z n h.omega (.conjR hC))) (.conjL hC)
  have hQ := ForcingCodeUnary.nullary h.zf truth Reln Dom p.w p.z p.f p.j p.a p.A p.B p.C p.n p.Q
    h.omega (typed p.a p.n hc) h.first h.second h.third (.conjR hc) h.parent
  have hT := ForcingCodeUnary.nullary h.zf truth Reln Dom p.w p.z p.f p.j p.A p.B p.C p.D p.N p.T
    h.omega (typed p.A p.N hOther) h.second h.third h.fourth (.conjR hOther) h.child
  have hEq := Derives.impE (.conjL (SyntaxRenameKnownFields.nullary_iff h.zf truth p.w p.J p.K p.r p.s0
    p.a p.z p.A p.z p.n p.N h.omega h.boundMap h.emptyMap (.conjR hc))) h.rename
  have hRen := Derives.impE (.conjR (SyntaxRenameKnownFields.nullary_iff h.zf truth p.w p.J p.I p.r p.s
    p.a p.f p.A p.f p.n p.N h.omega h.boundMap h.freeMap (.conjR hc))) hEq
  have hSrc := SyntaxRenameJudgmentSubst.subst_n p.w p.J p.I p.a p.f p.A p.f p.n p.N p.Q (eq_symm hQ) hRen
  exact IndexFormulaRenameBridge.output_subst p.w p.J p.I p.a p.f p.A p.f p.Q p.N p.T (eq_symm hT) hSrc

private theorem compiler_renames_atom {k m} {Γ : Context m} {Reln : Formula (k+2)} {Dom : Formula (k+1)}
    {p : AtomicRenameFrame m} (h : AtomicRenameInputs Γ Reln Dom p)
    (ha : Derives Γ (SyntaxAtomSyntax.atomic p.w p.a p.z p.n)) : Derives Γ p.out := by
  apply Derives.disjE ha
  · let L := (SyntaxAtomSyntax.nullary false p.w p.a p.z p.n).disj
      (SyntaxAtomSyntax.nullary true p.w p.a p.z p.n)
    have hl : Derives (Context.add L Γ) L := .hyp (Or.inl rfl)
    apply Derives.disjE hl
    · exact compiler_renames_nullary ((h.add L).add _) false (.hyp (Or.inl rfl))
    · exact compiler_renames_nullary ((h.add L).add _) true (.hyp (Or.inl rfl))
  · let R := (SyntaxAtomSyntax.membership p.w p.a p.z p.n).disj (SyntaxAtomSyntax.equality p.w p.a p.z p.n)
    have hr : Derives (Context.add R Γ) R := .hyp (Or.inl rfl)
    apply Derives.disjE hr
    · let M := SyntaxAtomSyntax.membership p.w p.a p.z p.n
      have h1 := (h.add R).add M
      have hm : Derives (Context.add M (Context.add R Γ)) M := .hyp (Or.inl rfl)
      refine eliminate_objects h1.zf 3 (fun r v => SyntaxAtomSyntax.memberAt (r p.w) (r p.a) (r p.z)
        (v 0) (v 1) (v 2) (r p.n)) (.conjR hm) p.out ?_
      intro l Δ r v hZ1 lift hc
      let pr := p.map r
      have hp := h1.map r hZ1 lift
      have hs := SyntaxRenameTagCases.of_renamed hZ1 2 3 pr.w pr.J pr.K pr.r pr.s0 pr.a pr.z pr.A pr.z
        pr.n pr.N (SyntaxAtomSyntax.three (v 0) (v 1) (v 2)) hp.omega hp.boundMap hp.emptyMap (.conjR hc) hp.rename
      refine of_eq (p.out_rename r).symm ?_
      refine eliminate_objects hZ1 5 (fun s u => SyntaxRenameAtomSyntax.membershipData (s pr.w) (s pr.r)
        (s pr.s0) (s pr.a) (s pr.z) (s pr.A) (s pr.z) (s pr.n) (s pr.N)
        (u 0) (u 1) (u 2) (u 3) (u 4)) hs pr.out ?_
      intro l1 Δ1 s u hZ2 move hd
      exact of_eq (pr.out_rename s).symm (compiler_renames_member (hp.map s hZ2 move) (u 0) (u 1) (u 2) (u 3) (u 4) hd)
    · let E := SyntaxAtomSyntax.equality p.w p.a p.z p.n
      have h1 := (h.add R).add E
      have he : Derives (Context.add E (Context.add R Γ)) E := .hyp (Or.inl rfl)
      refine eliminate_objects h1.zf 2 (fun r v => SyntaxAtomSyntax.equalAt (r p.w) (r p.a) (r p.z)
        (v 0) (v 1) (r p.n)) (.conjR he) p.out ?_
      intro l Δ r v hZ1 lift hc
      let pr := p.map r
      have hp := h1.map r hZ1 lift
      have hs := SyntaxRenameTagCases.of_renamed hZ1 3 2 pr.w pr.J pr.K pr.r pr.s0 pr.a pr.z pr.A pr.z
        pr.n pr.N (SyntaxAtomSyntax.two (v 0) (v 1)) hp.omega hp.boundMap hp.emptyMap (.conjR hc) hp.rename
      refine of_eq (p.out_rename r).symm ?_
      refine eliminate_objects hZ1 4 (fun s u => SyntaxRenameAtomSyntax.equalityData (s pr.w) (s pr.r)
        (s pr.s0) (s pr.a) (s pr.z) (s pr.A) (s pr.z) (s pr.n) (s pr.N) (u 0) (u 1) (u 2) (u 3))
        hs pr.out ?_
      intro l1 Δ1 s u hZ2 move hd
      exact of_eq (pr.out_rename s).symm (compiler_renames_equality (hp.map s hZ2 move) (u 0) (u 1) (u 2) (u 3) hd)

private def atomicCompilerRenameInput {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1)) (p : AtomicRenameFrame m) :
    Formula m :=
  let scopes := (omega p.w).conj ((empty p.z).conj ((SyntaxNumeralSyntax.numeral (k+2) p.f).conj
    ((successor p.A p.a).conj ((successor p.B p.A).conj ((successor p.C p.B).conj (successor p.D p.C))))))
  let maps := (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A p.J).conj
    ((SyntaxMapCodeSyntax.encoded p.w p.s0 p.z p.z p.K).conj ((SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f p.I).conj
      ((SyntaxIdentityMapSyntax.identityCode p.w p.f p.I).conj (SyntaxRenameTermIdentity.diagonal p.s))))
  let runs := (SyntaxRenameJudgmentSyntax.renamed p.w p.J p.K p.a p.z p.A p.z p.n p.N).conj
    ((ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.a p.n p.Q).conj
      (ForcingCodeRecursion.compiled Reln Dom p.w p.z p.f p.j p.A p.N p.T))
  scopes.conj (maps.conj (runs.conj (SyntaxAtomSyntax.atomic p.w p.a p.z p.n)))

/-- All four actual atomic cases of the forcing compiler preserve the given
bound index map, with the identity on the compiler's free-parameter scope. -/
theorem atomic_compiler_rename_kernel_certificate {k m} (Reln : Formula (k+2)) (Dom : Formula (k+1))
    (w z a A B C D f j J K I r s0 s n N Q T : Fin m) :
    let p : AtomicRenameFrame m := ⟨w,z,a,A,B,C,D,f,j,J,K,I,r,s0,s,n,N,Q,T⟩
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((atomicCompilerRenameInput Reln Dom p).imp p.out).close)) := by
  intro p
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  let E := atomicCompilerRenameInput Reln Dom p
  let Δ := Context.add E (Source.SetLanguage.ZF.at m)
  have h : Derives Δ E := .hyp (Or.inl rfl)
  have scope := Derives.conjL h
  have steps := Derives.conjR (.conjR (.conjR scope))
  have maps := Derives.conjL (.conjR h)
  have identity := Derives.conjR (.conjR (.conjR maps))
  have runs := Derives.conjL (.conjR (.conjR h))
  have hp : AtomicRenameInputs Δ Reln Dom p :=
    ⟨ZFContext.add (ZFContext.source_ZF m) E, .conjL scope, .conjL (.conjR scope), .conjL (.conjR (.conjR scope)),
      .conjL steps, .conjL (.conjR steps), .conjL (.conjR (.conjR steps)), .conjR (.conjR (.conjR steps)),
      .conjL maps, .conjL (.conjR maps), .conjL (.conjR (.conjR maps)), .conjL identity, .conjR identity,
      .conjL runs, .conjL (.conjR runs), .conjR (.conjR runs)⟩
  exact compiler_renames_atom hp (.conjR (.conjR (.conjR h)))


private structure RebindRename (m : Nat) where
  w : Fin m
  a : Fin m
  A : Fin m
  B : Fin m
  f : Fin m
  j : Fin m
  r : Fin m
  s : Fin m
  g : Fin m
  n : Fin m
  q : Fin m
  N : Fin m
  Q : Fin m

private def RebindRename.map {m l} (p : RebindRename m) (r : Fin m → Fin l) : RebindRename l :=
  ⟨r p.w, r p.a, r p.A, r p.B, r p.f, r p.j, r p.r, r p.s, r p.g, r p.n, r p.q, r p.N, r p.Q⟩

private def RebindRename.maps {m} (p : RebindRename m) : Formula m :=
  (omega p.w).conj ((SyntaxIndexLiftSyntax.lifted p.w p.r p.a p.A p.A p.B p.g).conj
    ((SyntaxIndexMapSyntax.indexMap p.w p.s p.f p.f).conj (SyntaxRenameTermIdentity.diagonal p.s)))

private theorem RebindRename.maps_rename {m l} (p : RebindRename m) (r : Fin m → Fin l) :
    p.maps.rename r = (p.map r).maps := by
  simp only [RebindRename.maps, RebindRename.map, Formula.rename, omega_rename,
    SyntaxIndexLiftSyntax.lifted_rename, SyntaxIndexMapSyntax.indexMap_rename, SyntaxRenameTermIdentity.diagonal_rename]

private def RebindRename.termRuns {m} (p : RebindRename m) (D E : Fin 6 → Fin m)
    (x u v t o : Fin m) : Formula m :=
  (ForcingConditionRebind.data p.w p.a p.f p.A p.j p.n p.q D).conj
    ((ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E).conj
      ((SyntaxRenameTermSyntax.renamed p.w p.r p.s p.a p.f p.A p.f x u).conj
        ((SyntaxCodedMixedTermSyntax.substituted p.w (D 3) (D 5) p.a p.f p.A p.f x v).conj
          ((SyntaxCodedMixedTermSyntax.substituted p.w (E 3) (E 5) p.A p.f p.B p.f u t).conj
            (SyntaxRenameTermSyntax.renamed p.w p.g p.s p.A p.f p.B p.f v o)))))

private theorem RebindRename.termRuns_rename {m l} (p : RebindRename m) (D E : Fin 6 → Fin m)
    (x u v t o : Fin m) (r : Fin m → Fin l) :
    (p.termRuns D E x u v t o).rename r = (p.map r).termRuns (r ∘ D) (r ∘ E) (r x) (r u) (r v) (r t) (r o) := by
  simp only [RebindRename.termRuns, RebindRename.map, Formula.rename, ForcingConditionRebind.data_rename,
    SyntaxCodedMixedTermSyntax.substituted_rename, SyntaxRenameTermSyntax.renamed_rename, Function.comp_def]

-- Successor edges of the actual lifted graph align the two bound outputs.
private theorem rebind_rename_bound_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o i k I K : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o))
    (hi : Derives Γ (.mem i p.a)) (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x))
    (he : Derives Γ (GraphSyntax.edge p.r i k)) (hI : Derives Γ (successor I i))
    (hK : Derives Γ (successor K k)) : Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have hLift := Derives.conjL (.conjR hm)
  have hr := Derives.conjL hLift
  have hs := Derives.conjL (.conjR (.conjR hm))
  have hg := SyntaxIndexLift.target_map p.w p.r p.a p.A p.A p.B p.g hLift
  have hk := SyntaxIndexMapSyntax.edge_target _ _ _ _ _ _ hr he
  have hEdge := Derives.impE (.conjR (SyntaxIndexLiftEdges.successor_iff hZ p.w p.r p.a p.A p.A p.B p.g
    I K i k hw hLift hi hI hK)) he
  have hMem := SyntaxIndexMapSyntax.edge_source hZ _ _ _ _ _ _ hg hEdge
  have hRun := Derives.conjR (.conjR h)
  have hu := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ true p.w p.r p.s p.a p.f p.A p.f
    x u i k hw (.conjI hr hs) hi he hx)) (.conjL hRun)
  have hv := Derives.impE (.conjL (ForcingRebindTerms.from_data hZ true p.w p.a p.f p.A p.j p.n p.q
    x v i I D hw (.conjL h) hx hi hI)) (.conjL (.conjR hRun))
  have ht := Derives.impE (.conjL (ForcingRebindTerms.from_data hZ true p.w p.A p.f p.B p.j p.N p.Q
    u t k K E hw (.conjL (.conjR h)) hu hk hK)) (.conjL (.conjR (.conjR hRun)))
  have ho := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ true p.w p.g p.s p.A p.f p.B p.f
    v o I K hw (.conjI hg hs) hMem hEdge hv)) (.conjR (.conjR (.conjR hRun)))
  exact SyntaxVariables.unique hZ true p.w K t o hw ht ho

private theorem rebind_rename_free_point {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o i : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o))
    (hi : Derives Γ (.mem i p.f)) (hx : Derives Γ (SyntaxVariableSyntax.code false p.w i x)) :
    Derives Γ (.equal t o) := by
  have hw := Derives.conjL hm
  have hLift := Derives.conjL (.conjR hm)
  have hr := Derives.conjL hLift
  have hs := Derives.conjL (.conjR (.conjR hm))
  have hg := SyntaxIndexLift.target_map p.w p.r p.a p.A p.A p.B p.g hLift
  have he := SyntaxIdentityUnique.diagonal_edge p.w p.f p.s i hs (.conjR (.conjR (.conjR hm))) hi
  have hRun := Derives.conjR (.conjR h)
  have hLeft := Derives.conjL h
  have hRight := Derives.conjL (.conjR h)
  have hLast := Derives.conjR (.conjR (.conjR hRun))
  have hu := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ false p.w p.r p.s p.a p.f p.A p.f
    x u i i hw (.conjI hr hs) hi he hx)) (.conjL hRun)
  have hStep : Derives Γ (ForcingOpenLift.step false i i) := .impI (.hyp (Or.inl rfl))
  have hv : Derives Γ (ForcingConditionRebind.value p.w p.j (D 1) i v) :=
    Derives.impE (.conjL (ForcingRebindTerms.from_data hZ false p.w p.a p.f p.A p.j p.n p.q
    x v i i D hw hLeft hx hi hStep)) (.conjL (.conjR hRun))
  have ht : Derives Γ (ForcingConditionRebind.value p.w p.j (E 1) i t) :=
    Derives.impE (.conjL (ForcingRebindTerms.from_data hZ false p.w p.A p.f p.B p.j p.N p.Q
    u t i i E hw hRight hu hi hStep)) (.conjL (.conjR (.conjR hRun)))
  let C := Formula.equal i p.j
  have hCases : Derives Γ (C.disj C.neg) := by
    apply Derives.classical
    let H := (C.disj C.neg).neg
    have hH : Derives (Context.add H Γ) H := .hyp (Or.inl rfl)
    exact .impE hH (.disjR (.impI (.impE (add hH C) (.disjL (.hyp (Or.inl rfl))))))
  apply Derives.disjE hCases
  · have hC : Derives (Context.add C Γ) C := .hyp (Or.inl rfl)
    have selected {head output : Fin m}
        (hv : Derives Γ (ForcingConditionRebind.value p.w p.j head i output)) :
        Derives (Context.add C Γ) (.equal output head) := by
      apply Derives.disjE (add hv C)
      · exact .conjR (.hyp (Or.inl rfl))
      · exact .botE (.impE (.conjL (.hyp (Or.inl rfl))) (add hC _))
    have hZ1 := ZFContext.add hZ C
    have hw1 := add hw C
    have hD := add (Derives.conjL hLeft) C
    have hE := add (Derives.conjL hRight) C
    have hZero := OmegaUniversal.empty_unique (E 0) (D 0) (ZFContext.arithmetic hZ1).base.extensionality
      (.conjL hE) (.conjL hD)
    have hLeftCode := Derives.conjL (.conjR hD)
    have hRightCode := AbstractVariableIndex.code_index_subst true p.w (E 0) (D 0) (E 1)
      hZero (.conjL (.conjR hE))
    have hvCode := Derives.impE (.conjR (AbstractBinderRename.code_iff_equal hZ1 true p.w (D 0) (D 1) v
      hw1 hLeftCode)) (selected hv)
    have htCode := Derives.impE (.conjR (AbstractBinderRename.code_iff_equal hZ1 true p.w (D 0) (E 1) t
      hw1 hRightCode)) (selected ht)
    have hzEdge := Derives.impE (.conjR (SyntaxIndexLiftEdges.zero_iff hZ1 p.w p.r p.a p.A p.A p.B p.g
      (D 0) (D 0) hw1 (add hLift C) (.conjL hD))) (.conjL hD)
    have hzMem := SyntaxIndexMapSyntax.edge_source hZ1 _ _ _ _ _ _ (add hg C) hzEdge
    have ho := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ1 true p.w p.g p.s p.A p.f p.B p.f
      v o (D 0) (D 0) hw1 (.conjI (add hg C) (add hs C)) hzMem hzEdge hvCode)) (add hLast C)
    exact SyntaxVariables.unique hZ1 true p.w (D 0) t o hw1 htCode ho
  · have hC : Derives (Context.add C.neg Γ) C.neg := .hyp (Or.inl rfl)
    have unchanged {head output : Fin m}
        (hv : Derives Γ (ForcingConditionRebind.value p.w p.j head i output)) :
        Derives (Context.add C.neg Γ) (SyntaxVariableSyntax.code false p.w i output) := by
      apply Derives.disjE (add hv C.neg)
      · exact .botE (.impE (add hC _) (.conjL (.hyp (Or.inl rfl))))
      · exact .conjR (.hyp (Or.inl rfl))
    have hZ1 := ZFContext.add hZ C.neg
    have hw1 := add hw C.neg
    have ho := Derives.impE (.conjL (SyntaxRenameTermAtIndex.renamed_at hZ1 false p.w p.g p.s p.A p.f p.B p.f
      v o i i hw1 (.conjI (add hg C.neg) (add hs C.neg)) (add hi C.neg) (add he C.neg) (unchanged hv))) (add hLast C.neg)
    exact SyntaxVariables.unique hZ1 false p.w i t o hw1 (unchanged ht) ho

private theorem rebind_rename_bound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o i : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o))
    (hi : Derives Γ (.mem i p.a)) (hx : Derives Γ (SyntaxVariableSyntax.code true p.w i x)) :
    Derives Γ (.equal t o) := by
  have hr := Derives.conjL (Derives.conjL (.conjR hm))
  have hValue := SyntaxIndexMapSyntax.value_exists p.w p.r p.a p.A i hr hi
  let out := Formula.equal t o
  refine eliminate_objects hZ 1 (fun r v => (Formula.mem (v 0) (r p.A)).conj (GraphSyntax.valueAt (r p.r) (r i) (v 0)))
    hValue out ?_
  intro l Δ r k hZ1 lift hEdge
  let pr := p.map r
  have hm1 := of_eq (p.maps_rename r) (lift hm)
  have hw1 := Derives.conjL hm1
  have hiNat := SyntaxVariableDecode.index_natural true pr.w (r i) (r x)
    (of_eq (SyntaxVariableSyntax.code_rename true _ _ _ r) (lift hx))
  refine InternalProofTemplates.eliminate_successor hZ1 pr.w (r i) hw1 hiNat (out.rename r) ?_
  intro l1 Δ1 s I hZ2 move hI
  let e := s ∘ r
  let pe := p.map e
  have hm2 := of_eq (pr.maps_rename s) (move hm1)
  have hA := Derives.conjR (.conjL (Derives.conjL (.conjL (.conjR hm2))))
  have hkNat := StructuralListTraceOrder.member_member hZ2 pe.w (s (k 0)) pe.A
    (.conjL hm2) hA (move (.conjL hEdge))
  refine InternalProofTemplates.eliminate_successor hZ2 pe.w (s (k 0)) (.conjL hm2) hkNat ((out.rename r).rename s) ?_
  intro l2 Δ2 z K hZ3 next hK
  let ρ := z ∘ e
  have carry {F : Formula m} (hF : Derives Γ F) : Derives Δ2 (F.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp F e z) (next (of_eq (SourceAlgebra.rename_comp F r s) (move (lift hF))))
  exact rebind_rename_bound_point hZ3 (p.map ρ) (ρ ∘ D) (ρ ∘ E)
    (ρ x) (ρ u) (ρ v) (ρ t) (ρ o) (ρ i) (z (s (k 0))) (z I) K
    (of_eq (p.maps_rename ρ) (carry hm)) (of_eq (p.termRuns_rename D E x u v t o ρ) (carry h))
    (carry hi) (of_eq (SyntaxVariableSyntax.code_rename true _ _ _ ρ) (carry hx))
    (of_eq (by simp only [GraphSyntax.edge_rename, RebindRename.map, ρ, e, Function.comp_apply]) (next (move (.conjL (.conjR hEdge)))))
    (of_eq (successor_rename _ _ z) (next hI)) hK

private theorem rebind_rename_terms {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (x u v t o : Fin m)
    (hm : Derives Γ p.maps) (h : Derives Γ (p.termRuns D E x u v t o)) : Derives Γ (.equal t o) := by
  have hx := SyntaxRenameTermTyping.source_term p.w p.r p.s p.a p.f p.A p.f x u (.conjL (.conjR (.conjR h)))
  apply OriginalTermScopeElimination.eliminate p.w p.a p.f x (.equal t o) hx
  intro bound
  let F := SyntaxTermSyntax.branchWitness bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x
  let Δ := Context.add F (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  have hF : Derives Δ F := .hyp (Or.inl rfl)
  have hm1 := of_eq (p.maps_rename r) (under hm F)
  have h1 := of_eq (p.termRuns_rename D E x u v t o r) (under h F)
  cases bound
  · exact rebind_rename_free_point (ZFContext.under hZ F) (p.map r) (r ∘ D) (r ∘ E)
      (r x) (r u) (r v) (r t) (r o) (Fin.last m) hm1 h1 (.conjL hF) (.conjR hF)
  · exact rebind_rename_bound (ZFContext.under hZ F) (p.map r) (r ∘ D) (r ∘ E)
      (r x) (r u) (r v) (r t) (r o) (Fin.last m) hm1 h1 (.conjL hF) (.conjR hF)


private def RebindRename.pushed {m} (p : RebindRename m) (D P : Fin 6 → Fin m) : Formula m :=
  ForcingReindexedImages.data p.w p.a p.f p.A p.f p.B p.f (D 3) (D 5) p.g p.s P

private theorem RebindRename.pushed_rename {m l} (p : RebindRename m) (D P : Fin 6 → Fin m)
    (r : Fin m → Fin l) : (p.pushed D P).rename r = (p.map r).pushed (r ∘ D) (r ∘ P) :=
  ForcingReindexedImages.data_rename _ _ _ _ _ _ _ _ _ _ _ P r

-- Compare the right path to the same pushed table used by the left path.
private theorem rebind_rename_pushed_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E P : Fin 6 → Fin m) (F G U V x u t o : Fin m)
    (hm : Derives Γ p.maps) (hd : Derives Γ (ForcingConditionRebind.data p.w p.a p.f p.A p.j p.n p.q D))
    (he : Derives Γ (ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E))
    (hp : Derives Γ (p.pushed D P))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.A p.f U V))
    (h0 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w U V p.a p.f p.A p.f x u))
    (h1 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w (E 3) (E 5) p.A p.f p.B p.f u t))
    (h3 : Derives Γ (SyntaxCodedMixedTermSyntax.substituted p.w (P 4) (P 5) p.a p.f p.B p.f x o)) :
    Derives Γ (.equal t o) := by
  have hx := SyntaxCodedMixedTermTyping.source_type _ _ _ _ _ _ _ _ _ h0
  apply OriginalTermScopeElimination.eliminate p.w p.a p.f x (.equal t o) hx
  intro bound
  let B := SyntaxTermSyntax.branchWitness bound p.w (SyntaxTermSyntax.limit bound p.a p.f) x
  let Δ := Context.add B (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let pr := p.map r
  let i := Fin.last m
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hZ1 := ZFContext.under hZ B
  have hm1 := of_eq (p.maps_rename r) (under hm B)
  have hw := Derives.conjL hm1
  have hp1 := of_eq (p.pushed_rename D P r) (under hp B)
  have hr1 := of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ r) (under hr B)
  have h01 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (under h0 B)
  have h11 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (under h1 B)
  have h31 := of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ r) (under h3 B)
  have hd1 := of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ D r) (under hd B)
  have he1 := of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ E r) (under he B)
  have hCode : Derives Δ (SyntaxVariableSyntax.code bound pr.w i (r x)) := .conjR hB
  have hRen := IndexTermRenameTransport.term_reverse hZ1 pr.w pr.r pr.s (r F) (r G) pr.a pr.f pr.A pr.f
    (r U) (r V) (r x) (r u) hw hr1 h01
  have hOld := SyntaxMixedImageCodePairs.term_lists pr.w _ _ pr.a pr.f pr.A pr.f (r (D 3)) (r (D 5))
    (.conjL hp1)
  have hNew := SyntaxMixedImageCodePairs.term_lists pr.w _ _ pr.a pr.f pr.B pr.f (r (P 4)) (r (P 5))
    (.conjR (.conjR hp1))
  have hV := SyntaxCodedMixedTermExistence.exists_output hZ1 pr.w (r (D 3)) (r (D 5))
    pr.a pr.f pr.A pr.f (r x) hw (.conjI hOld (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (under hx B)))
  refine eliminate_objects hZ1 1 (fun s v => SyntaxCodedMixedTermSyntax.substituted
    (s pr.w) (s (r (D 3))) (s (r (D 5))) (s pr.a) (s pr.f) (s pr.A) (s pr.f) (s (r x)) (v 0))
    hV (.equal (r t) (r o)) ?_
  intro l Δ1 s v hZ2 lift hv
  let e := s ∘ r
  let pe := p.map e
  have hw1 := of_eq (omega_rename _ s) (lift hw)
  have hp2 := of_eq ((p.map r).pushed_rename (r ∘ D) (r ∘ P) s) (lift hp1)
  have hCode1 := of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (lift hCode)
  have hOld1 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ s) (lift hOld)
  have hNew1 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ s) (lift hNew)
  have hVField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 bound pe.w
    (e (D 3)) (e (D 5)) pe.a pe.f pe.A pe.f (e x) (v 0) (s i) hw1 hOld1 hCode1)) hv
  have hOField := Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 bound pe.w
    (e (P 4)) (e (P 5)) pe.a pe.f pe.B pe.f (e x) (e o) (s i) hw1 hNew1 hCode1))
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (lift h31))
  have hEnd := Derives.impE (.conjL (ForcingReindexedImages.field_iff hZ2 bound pe.w pe.a pe.f pe.A pe.f
    pe.B pe.f (e (D 3)) (e (D 5)) pe.g pe.s (s i) (v 0) (e o) (e ∘ P) hp2 hVField)) hOField
  exact rebind_rename_terms hZ2 pe (e ∘ D) (e ∘ E) (e x) (e u) (v 0) (e t) (e o)
    (of_eq (pr.maps_rename s) (lift hm1)) (.conjI
      (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ _ s) (lift hd1)) (.conjI
      (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ _ s) (lift he1)) (.conjI
      (of_eq (SyntaxRenameTermSyntax.renamed_rename _ _ _ _ _ _ _ _ _ s) (lift hRen)) (.conjI hv (.conjI
      (of_eq (SyntaxCodedMixedTermSyntax.substituted_rename _ _ _ _ _ _ _ _ _ s) (lift h11)) hEnd)))))

private theorem rebind_rename_term_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E P : Fin 6 → Fin m) (F G U V I J X Y : Fin m)
    (hm : Derives Γ p.maps) (hd : Derives Γ (ForcingConditionRebind.data p.w p.a p.f p.A p.j p.n p.q D))
    (he : Derives Γ (ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E))
    (hp : Derives Γ (p.pushed D P))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.A p.f U V))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.B I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment p.w I J X Y p.B p.f p.B p.f)) :
    Derives Γ (ForcingTermDiagram.diagram p.w (reifyFour p.a p.A p.B p.B) (fun _ => p.f)
      (reifyFour U (E 3) X (P 4)) (reifyFour V (E 5) Y (P 5))) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r := old (m := m) 5
  let s := slot (m := m) 5
  let pr := p.map r
  let a := reifyFour pr.a pr.A pr.B pr.B
  let b : Fin 4 → Fin (m+5) := fun _ => pr.f
  let R := reifyFour (r U) (r (E 3)) (r X) (r (P 4))
  let S := reifyFour (r V) (r (E 5)) (r Y) (r (P 5))
  let B := (ForcingTermDiagram.step pr.w a b R S 0 (s 0) (s 1)).conj
    ((ForcingTermDiagram.step pr.w a b R S 1 (s 1) (s 2)).conj
      ((ForcingTermDiagram.step pr.w a b R S 2 (s 2) (s 3)).conj
        (ForcingTermDiagram.step pr.w a b R S 3 (s 0) (s 4))))
  let Δ := Context.add B (raisedContext 5 Γ)
  change Derives Δ (.equal (s 3) (s 4))
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have carry {Q : Formula m} (hQ : Derives Γ Q) := HornBinderRules.under_body 5 hQ B
  have hm1 := of_eq (p.maps_rename r) (carry hm)
  have hZ1 := HornBinderRules.zf_body 5 hZ B
  have hIdentity := ForcingBinderFormula.identity_term_output hZ1 pr.w pr.B pr.f (r I) (r J) (r X) (r Y)
    (s 2) (s 3) (.conjL hm1)
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hI))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (carry hJ))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (.conjL (.conjR (.conjR hB)))
  exact eq_trans (eq_symm hIdentity) (rebind_rename_pushed_term hZ1 pr (r ∘ D) (r ∘ E) (r ∘ P)
    (r F) (r G) (r U) (r V) (s 0) (s 1) (s 2) (s 4) hm1
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ D r) (carry hd))
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ E r) (carry he))
    (of_eq (p.pushed_rename D P r) (carry hp))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ r) (carry hr))
    (.conjL hB) (.conjL (.conjR hB)) (.conjR (.conjR (.conjR hB))))


-- The existing all-code cancellation handles the formula and its binders.
private theorem rebind_rename_at_pushed_output {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E P : Fin 6 → Fin m) (F G H K U V R S J T o : Fin m)
    (hm : Derives Γ p.maps)
    (hd : Derives Γ (ForcingConditionRebind.data p.w p.a p.f p.A p.j p.n p.q D))
    (he : Derives Γ (ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E))
    (hp : Derives Γ (p.pushed D P))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.A p.f U V))
    (hl : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.g p.s H K p.A p.f p.B p.f R S))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hSource : Derives Γ (substituted p.w U V p.a p.f p.A p.f p.n p.N))
    (hLifted : Derives Γ (substituted p.w R S p.A p.f p.B p.f p.q T))
    (hPushed : Derives Γ (substituted p.w (P 4) (P 5) p.a p.f p.B p.f p.n o)) :
    Derives Γ (.equal T p.Q) := by
  have hw := Derives.conjL hm
  have hOld := Derives.conjR (.conjR (.conjR hd))
  have hNew := Derives.conjR (.conjR (.conjR he))
  have hLeft := ForcingReindexedImages.compare hZ p.w p.a p.f p.A p.f p.B p.f
    (D 3) (D 5) p.g p.s H K R S p.n p.q T o P
    (.conjI hw (.conjI hp (.conjI hl (.conjI hOld (.conjI hLifted hPushed)))))
  have hType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hNew
  have hB := Derives.conjL (.conjR (FormulaCodeProperties.guards p.w p.Q p.B p.f hType))
  refine eq_trans hLeft (eq_symm (with_reification_identity hZ p.w p.f p.B J hw hB hJ (.equal p.Q o) ?_))
  intro l Δ r I X Y hZ1 lift hI hEnv
  let pr := p.map r
  have hm1 := of_eq (p.maps_rename r) (lift hm)
  have hw1 := Derives.conjL hm1
  have hJ1 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (lift hJ)
  have hType1 := of_eq (formulaCode_rename _ _ _ _ r) (lift hType)
  have hSelf := SyntaxIdentityInduction.reflexive hZ1 pr.w I (r J) pr.B pr.f pr.Q hw1 hI hJ1 hType1
  have hIdentity := IndexFormulaRenameInduction.forward hZ1 pr.w I (r J) X Y pr.B pr.f pr.B pr.f pr.Q pr.Q
    hw1 hEnv hSelf
  have hDiagram := rebind_rename_term_diagram hZ1 pr (r ∘ D) (r ∘ E) (r ∘ P)
    (r F) (r G) (r U) (r V) I (r J) X Y hm1
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ D r) (lift hd))
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ E r) (lift he))
    (of_eq (p.pushed_rename D P r) (lift hp))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ r) (lift hr))
    hI hJ1 hEnv
  exact ForcingFormulaInduction.cancel hZ1 pr.w (reifyFour pr.a pr.A pr.B pr.B) (fun _ => pr.f)
    (reifyFour (r U) (r (E 3)) X (r (P 4))) (reifyFour (r V) (r (E 5)) Y (r (P 5)))
    pr.n pr.N pr.Q pr.Q (r o) hw1 hDiagram
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hSource))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hNew)) hIdentity
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift hPushed))

private theorem rebind_rename_compare {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (F G H K U V R S J T : Fin m)
    (hm : Derives Γ p.maps)
    (hd : Derives Γ (ForcingConditionRebind.data p.w p.a p.f p.A p.j p.n p.q D))
    (he : Derives Γ (ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E))
    (hr : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.r p.s F G p.a p.f p.A p.f U V))
    (hl : Derives Γ (IndexTermRenameTransportSyntax.realization p.w p.g p.s H K p.A p.f p.B p.f R S))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hn : Derives Γ (formulaCode p.w p.n p.a p.f))
    (hSource : Derives Γ (substituted p.w U V p.a p.f p.A p.f p.n p.N))
    (hLifted : Derives Γ (substituted p.w R S p.A p.f p.B p.f p.q T)) :
    Derives Γ (.equal T p.Q) := by
  let out := Formula.equal T p.Q
  have hw := Derives.conjL hm
  have hMaps := IndexTermRenameTransportSyntax.index_maps _ _ _ _ _ _ _ _ _ _ _ hl
  have hOld := Derives.conjR (.conjR (.conjR hd))
  have hLists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ hOld)
  have hPush := ForcingReindexedImages.produce hZ p.w p.a p.f p.A p.f p.B p.f (D 3) (D 5) p.g p.s hw hMaps hLists
  refine eliminate_objects hZ 6 (fun r P => (p.map r).pushed (r ∘ D) P) hPush out ?_
  intro l Δ r P hZ1 lift hp
  let pr := p.map r
  have hm1 := of_eq (p.maps_rename r) (lift hm)
  have hNewLists := SyntaxMixedImageCodePairs.term_lists pr.w (P 2) (P 3) pr.a pr.f pr.B pr.f (P 4) (P 5)
    (.conjR (.conjR hp))
  have hOut := SyntaxMixedFormulaOutputInduction.actual_exists hZ1 pr.w (P 4) (P 5) pr.a pr.f pr.B pr.f pr.n
    (.conjL hm1) (.conjI (of_eq (formulaCode_rename _ _ _ _ r) (lift hn)) hNewLists)
  refine eliminate_objects hZ1 1 (fun s o => substituted (s pr.w) (s (P 4)) (s (P 5))
    (s pr.a) (s pr.f) (s pr.B) (s pr.f) (s pr.n) (o 0)) hOut (out.rename r) ?_
  intro l1 Δ1 s o hZ2 move hO
  let e := s ∘ r
  let pe := p.map e
  have carry {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ1 (Q.rename e) :=
    of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hQ))
  exact rebind_rename_at_pushed_output hZ2 pe (e ∘ D) (e ∘ E) (s ∘ P)
    (e F) (e G) (e H) (e K) (e U) (e V) (e R) (e S) (e J) (e T) (o 0)
    (of_eq (p.maps_rename e) (carry hm))
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ D e) (carry hd))
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ E e) (carry he))
    (of_eq (pr.pushed_rename (r ∘ D) P s) (move hp))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ e) (carry hr))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ e) (carry hl))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hJ))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hSource))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (carry hLifted)) hO


private theorem with_rebind_rename_realization {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w r s a c f I J : Fin m) (hw : Derives Γ (omega w))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded w r a c I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded w s f f J)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l) (U V F G : Fin l), ZFContext.Evidence Δ →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename ρ)) →
      Derives Δ (IndexTermImageCodeSyntax.environment (ρ w) (ρ I) (ρ J) U V (ρ a) (ρ f) (ρ c) (ρ f)) →
      Derives Δ (IndexTermRenameTransportSyntax.realization (ρ w) (ρ r) (ρ s) F G (ρ a) (ρ f) (ρ c) (ρ f) U V) →
      Derives Δ (out.rename ρ)) : Derives Γ out := by
  have hEnv := IndexTermImageEnvironment.exists_environment hZ w I J a f c f hw
    (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hr) (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hs)
  refine eliminate_objects hZ 2 (fun ρ v => IndexTermImageCodeSyntax.environment
    (ρ w) (ρ I) (ρ J) (v 0) (v 1) (ρ a) (ρ f) (ρ c) (ρ f)) hEnv out ?_
  intro l Δ ρ v hZ1 lift hE
  have hReal := IndexTermImageEnvironment.realization_exists hZ1 (ρ w) (ρ I) (ρ J) (v 0) (v 1)
    (ρ a) (ρ f) (ρ c) (ρ f) (ρ r) (ρ s) hE
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (lift hr))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (lift hs))
  refine eliminate_objects hZ1 2 (fun τ g => IndexTermRenameTransportSyntax.realization
    (τ (ρ w)) (τ (ρ r)) (τ (ρ s)) (g 0) (g 1) (τ (ρ a)) (τ (ρ f)) (τ (ρ c)) (τ (ρ f))
      (τ (v 0)) (τ (v 1))) hReal (out.rename ρ) ?_
  intro l1 Δ1 τ g hZ2 move hR
  exact of_eq (SourceAlgebra.rename_comp out ρ τ).symm
    (use (τ ∘ ρ) (τ (v 0)) (τ (v 1)) (g 0) (g 1) hZ2
      (fun h => of_eq (SourceAlgebra.rename_comp _ ρ τ) (move (lift h)))
      (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ τ) (move hE)) hR)

private theorem rebind_rename_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (D E : Fin 6 → Fin m) (I J L T : Fin m)
    (hm : Derives Γ p.maps)
    (hd : Derives Γ (ForcingConditionRebind.data p.w p.a p.f p.A p.j p.n p.q D))
    (he : Derives Γ (ForcingConditionRebind.data p.w p.A p.f p.B p.j p.N p.Q E))
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f J))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g p.A p.B L))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w I J p.a p.f p.A p.f p.n p.N))
    (ht : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.A p.f p.B p.f p.q T)) :
    Derives Γ (.equal T p.Q) := by
  let out := Formula.equal T p.Q
  refine with_rebind_rename_realization hZ p.w p.r p.s p.a p.A p.f I J (.conjL hm) hr hs out ?_
  intro l Δ r U V F G hZ1 lift hEnv hReal
  let pr := p.map r
  have hw := of_eq (omega_rename _ r) (lift (.conjL hm))
  have hSource := IndexFormulaRenameInduction.forward hZ1 pr.w (r I) (r J) U V pr.a pr.f pr.A pr.f pr.n pr.N
    hw hEnv (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ r) (lift hn))
  refine with_rebind_rename_realization hZ1 pr.w pr.g pr.s pr.A pr.B pr.f (r L) (r J) hw
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift hg))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ r) (lift hs)) (out.rename r) ?_
  intro l1 Δ1 s R S H K hZ2 move hEnv2 hReal2
  let e := s ∘ r
  let pe := p.map e
  have carry {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ1 (Q.rename e) :=
    of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hQ))
  have hm2 := of_eq (p.maps_rename e) (carry hm)
  have ht2 := of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry ht)
  have hType := SyntaxMixedFormulaJudgmentTyping.source_type hZ1 _ _ _ _ _ _ _ _ _ hw hSource
  have hLift := IndexFormulaRenameInduction.forward hZ2 pe.w (e L) (e J) R S pe.A pe.f pe.B pe.f pe.q (e T)
    (.conjL hm2) hEnv2 ht2
  exact rebind_rename_compare hZ2 pe (e ∘ D) (e ∘ E) (s F) (s G) H K (s U) (s V) R S (e J) (e T) hm2
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ D e) (carry hd))
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ E e) (carry he))
    (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ s) (move hReal)) hReal2
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hi))
    (of_eq (formulaCode_rename _ _ _ _ s) (move hType))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (move hSource)) hLift

private theorem rebind_rename_compiled_at_maps {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (p : RebindRename m) (I J L : Fin m)
    (hm : Derives Γ p.maps)
    (hr : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.r p.a p.A I))
    (hs : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.s p.f p.f J))
    (hg : Derives Γ (SyntaxMapCodeSyntax.encoded p.w p.g p.A p.B L))
    (hi : Derives Γ (SyntaxIdentityMapSyntax.identityCode p.w p.f J))
    (hn : Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w I J p.a p.f p.A p.f p.n p.N))
    (hd : Derives Γ (ForcingConditionRebind.compiled p.w p.a p.f p.A p.j p.n p.q))
    (he : Derives Γ (ForcingConditionRebind.compiled p.w p.A p.f p.B p.j p.N p.Q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed p.w L J p.A p.f p.B p.f p.q p.Q) := by
  let out := SyntaxRenameJudgmentSyntax.renamed p.w L J p.A p.f p.B p.f p.q p.Q
  have ht := SyntaxRenameOutputInduction.actual_exists hZ p.w L J p.A p.f p.B p.f p.q (.conjL hm)
    (.conjI (ForcingConditionRebind.compiled_type _ _ _ _ _ _ _ hd) (.conjI
      (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hg) (SyntaxMapCodeSyntax.intro_code _ _ _ _ _ hs)))
  refine eliminate_objects hZ 1 (fun r v => SyntaxRenameJudgmentSyntax.renamed (r p.w) (r L) (r J)
    (r p.A) (r p.f) (r p.B) (r p.f) (r p.q) (v 0)) ht out ?_
  intro l Δ r v hZ1 lift hT
  let pr := p.map r
  refine eliminate_objects hZ1 6 (fun s D => ForcingConditionRebind.data
    (s pr.w) (s pr.a) (s pr.f) (s pr.A) (s pr.j) (s pr.n) (s pr.q) D)
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ r) (lift hd)) (out.rename r) ?_
  intro l1 Δ1 s D hZ2 move hD
  let e := s ∘ r
  let pe := p.map e
  have he1 := of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ e)
    (of_eq (SourceAlgebra.rename_comp _ r s) (move (lift he)))
  refine eliminate_objects hZ2 6 (fun z E => ForcingConditionRebind.data
    (z pe.w) (z pe.A) (z pe.f) (z pe.B) (z pe.j) (z pe.N) (z pe.Q) E)
    he1 ((out.rename r).rename s) ?_
  intro l2 Δ2 z E hZ3 next hE
  let ρ := z ∘ e
  let pρ := p.map ρ
  have carry {Q : Formula m} (hQ : Derives Γ Q) : Derives Δ2 (Q.rename ρ) :=
    of_eq (SourceAlgebra.rename_comp Q e z) (next (of_eq (SourceAlgebra.rename_comp Q r s) (move (lift hQ))))
  have hTρ := of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ (z ∘ s))
    (of_eq (SourceAlgebra.rename_comp _ s z) (next (move hT)))
  have hEq := rebind_rename_data hZ3 pρ (z ∘ D) E (ρ I) (ρ J) (ρ L) (z (s (v 0)))
    (of_eq (p.maps_rename ρ) (carry hm))
    (of_eq (ForcingConditionRebind.data_rename _ _ _ _ _ _ _ _ z) (next hD)) hE
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (carry hr))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (carry hs))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ ρ) (carry hg))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (carry hi))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ ρ) (carry hn)) hTρ
  exact of_eq (by simp only [out, SyntaxRenameJudgmentSyntax.renamed_rename, pρ, RebindRename.map, ρ, e,
    Function.comp_apply]) (IndexFormulaRenameBridge.output_subst pρ.w (ρ L) (ρ J) pρ.A pρ.f pρ.B pρ.f
      pρ.q (z (s (v 0))) pρ.Q hEq hTρ)


private def rebindRenameInput {m} (w a A B f j I J L n N q Q : Fin m) : Formula m :=
  (omega w).conj ((SyntaxMapLiftSyntax.codedLift w a A I A B L).conj
    ((SyntaxIdentityMapSyntax.identityCode w f J).conj
      ((SyntaxRenameJudgmentSyntax.renamed w I J a f A f n N).conj
        ((ForcingConditionRebind.compiled w a f A j n q).conj
          (ForcingConditionRebind.compiled w A f B j N Q)))))

private theorem rebind_preserves_rename {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A B f j I J L n N q Q : Fin m)
    (h : Derives Γ (rebindRenameInput w a A B f j I J L n N q Q)) :
    Derives Γ (SyntaxRenameJudgmentSyntax.renamed w L J A f B f q Q) := by
  let out := SyntaxRenameJudgmentSyntax.renamed w L J A f B f q Q
  have hw := Derives.conjL h
  have hL := Derives.conjL (.conjR h)
  have hId := Derives.conjL (.conjR (.conjR h))
  have hRuns := Derives.conjR (.conjR (.conjR h))
  refine eliminate_objects hZ 2 (fun ρ v => (SyntaxMapCodeSyntax.encoded (ρ w) (v 0) (ρ a) (ρ A) (ρ I)).conj
    ((SyntaxIndexLiftSyntax.lifted (ρ w) (v 0) (ρ a) (ρ A) (ρ A) (ρ B) (v 1)).conj
      (SyntaxMapCodeSyntax.encoded (ρ w) (v 1) (ρ A) (ρ B) (ρ L)))) hL out ?_
  intro l Δ ρ v hZ1 lift hLift
  refine eliminate_objects hZ1 1 (fun τ s =>
    (SyntaxMapCodeSyntax.encoded (τ (ρ w)) (s 0) (τ (ρ f)) (τ (ρ f)) (τ (ρ J))).conj
      (SyntaxRenameTermIdentity.diagonal (s 0)))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ ρ) (lift hId)) (out.rename ρ) ?_
  intro l1 Δ1 τ s hZ2 move hFree
  let e := τ ∘ ρ
  let p : RebindRename l1 :=
    ⟨e w, e a, e A, e B, e f, e j, τ (v 0), s 0, τ (v 1), e n, e q, e N, e Q⟩
  have carry {P : Formula m} (hP : Derives Γ P) : Derives Δ1 (P.rename e) :=
    of_eq (SourceAlgebra.rename_comp P ρ τ) (move (lift hP))
  have hm : Derives Δ1 p.maps := .conjI (of_eq (omega_rename w e) (carry hw)) (.conjI
    (of_eq (SyntaxIndexLiftSyntax.lifted_rename _ _ _ _ _ _ _ τ) (move (.conjL (.conjR hLift)))) (.conjI
      (.conjR (.conjL hFree)) (.conjR hFree)))
  apply of_eq (SourceAlgebra.rename_comp out ρ τ).symm
  apply of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e).symm
  exact rebind_rename_compiled_at_maps hZ2 p (e I) (e J) (e L) hm
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ τ) (move (.conjL hLift))) (.conjL hFree)
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ τ) (move (.conjR (.conjR hLift))))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ e) (carry hId))
    (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (carry (.conjL hRuns)))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ e) (carry (.conjL (.conjR hRuns))))
    (of_eq (ForcingConditionRebind.compiled_rename _ _ _ _ _ _ _ e) (carry (.conjR (.conjR hRuns))))

/-- The original condition rebind commutes with a coded bound map and its
actual binder lift, holding free parameters fixed in both complete runs. -/
theorem rebind_rename_kernel_certificate {m} (w a A B f j I J L n N q Q : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (Translation.sentence (((rebindRenameInput w a A B f j I J L n N q Q).imp
        (SyntaxRenameJudgmentSyntax.renamed w L J A f B f q Q)).close)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  apply Derives.impI
  exact rebind_preserves_rename (ZFContext.add (ZFContext.source_ZF m) _) w a A B f j I J L n N q Q
    (.hyp (Or.inl rfl))

end PPAC.Migration.ForcingSourceDensity
