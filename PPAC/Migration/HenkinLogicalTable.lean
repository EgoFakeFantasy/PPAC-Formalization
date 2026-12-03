import PPAC.Migration.HenkinExistentialTruth

namespace PPAC.Migration.HenkinLogicalTable
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ObjectTreeTemplate (Template)
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons
abbrev arr {n} := @Template.binary n 7

def Value {n} (t : Template n) (w : (V).Domain) (xs : Fin n → (V).Domain) (q : (V).Domain) :=
  Source.Formula.Realize (V).mem (w ::: q ::: xs) (HornExprSyntax.graph t.expr 0 (fun i => i.succ.succ) 1)

theorem value_at {n m} (v : Fin m → (V).Domain) (t : Template n) (w : Fin m) (xs : Fin n → Fin m) (q : Fin m) :
    Source.Formula.Realize (V).mem v (HornExprSyntax.graph t.expr w xs q) ↔ Value (M := M) t (v w) (v ∘ xs) (v q) := by
  let r : Fin (n+2) → Fin m := w ::: q ::: xs
  have e := HornExprSyntax.graph_rename t.expr 0 1 (fun i : Fin n => i.succ.succ) r
  change _ = HornExprSyntax.graph t.expr w xs q at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Value,map_cons,Function.comp_def]

theorem hole {n} {xs : Fin n → (V).Domain} {w} (i : Fin n) (hw : (V).mem (xs i) w) :
    Value (M := M) (.hole i) w xs (xs i) := ⟨hw,rfl⟩

theorem imp {n} {t u : Template n} {w xs p q f} (hp : Value (M := M) t w xs p) (hq : Value (M := M) u w xs q)
    (head : HenkinBinary.Head (M := M) 2 w p q f) : Value (M := M) (arr t u) w xs f := by
  let v : Fin (n+4) → (V).Domain := w ::: p ::: q ::: f ::: xs
  let slots := fun i : Fin n => i.succ.succ.succ.succ
  let Γ := SourceInterpretation.valuation (V).mem v
  have g₁ : Source.Derives Γ (HornExprSyntax.graph t.expr 0 slots 1) := .hyp ((value_at v t 0 slots 1).mpr hp)
  have g₂ : Source.Derives Γ (HornExprSyntax.graph u.expr 0 slots 2) := .hyp ((value_at v u 0 slots 2).mpr hq)
  exact (value_at v (arr t u) 0 slots 3).mp (SourceInterpretation.read v
    (InternalProofImplication.imp_graph t u 0 1 2 3 slots g₁ g₂ (.hyp ((HenkinBinary.head_at v 2 0 1 2 3).mpr head))))

include hM
theorem falsum {n} {w F} (xs : Fin n → (V).Domain) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) : Value (M := M) (.leaf 0) w xs F := by
  let v : Fin (n+2) → (V).Domain := w ::: F ::: xs
  let slots := fun i : Fin n => i.succ.succ
  have zf := SourceInterpretation.zf hM v
  have head := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] 0 1 Fin.elim0
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.eqRefl _) (.hyp ((HenkinTrajectory.quote_at v 0 1).mpr qf))
  exact (value_at v (.leaf 0) 0 slots 1).mp (SourceInterpretation.read v
    (HornExprForest.constructor_graph 0 0 Fin.elim0 0 1 slots Fin.elim0 (fun i => Fin.elim0 i) head))

/-- A row of the original logical table applies with arbitrary internal
formula codes in its holes, at the very scope of the limit theory. -/
theorem original {n} {w z b q} (tag : Nat) (t : Template (n+1)) (ok : InternalProofTemplates.admissible t)
    (actual : ObjectLogicalAxiom.prop tag n t.expr ∈ ObjectLogicalAxiom.shapes) (unused : 0 ∉ t.expr.variables)
    (xs : Fin n → (V).Domain) (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ y, ¬ (V).mem y z)
    (zw : (V).mem z w) (bw : (V).mem b w) (types : ∀ i, HenkinRebase.Typed (M := M) w z b (xs i))
    (g : Value (M := M) t w (b ::: xs) q) : Proven (M := M) w z b q := by
  let v : Fin (n+4) → (V).Domain := w ::: z ::: b ::: q ::: xs
  let slots : Fin (n+1) → Fin (n+4) := 2 ::: fun i => i.succ.succ.succ.succ
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have typed (i : Fin n) : Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 (slots i.succ) 1 (slots 0)) :=
    .hyp ((HenkinRebase.typed_at v 0 1 (slots 0) (slots i.succ)).mpr (types i))
  have hn := InternalProofTemplates.environment_intro (n+1) 0 slots (Fin.cases (Source.Derives.hyp bw)
    (fun i => .conjL (FormulaCodeProperties.guards _ _ _ _ (typed i))))
  have ht : Source.Derives Γ (LogicalStaticQueries.types n false 0 1 slots) :=
    InternalProofTemplates.conjoin_intro n _ typed
  have holes (i : Fin (n+1)) : i ∈ t.expr.variables → Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 (slots i) 1 (slots 0)) :=
    Fin.cases (fun h => False.elim (unused h)) (fun j _ => typed j) i
  have env : v ∘ slots = b ::: xs := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have graph := (value_at v t 0 slots 3).mpr (env.symm ▸ g)
  exact (proven_at v 0 1 (slots 0) 3).mp (SourceInterpretation.read v (InternalProofTemplates.template_axiom zf
    (OriginalAxiomCodeTest.test false) tag t ok actual 0 1 3 slots (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    (.hyp (by
      change Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1)
      simp only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_last,Fin.lastCases_castSucc]
      exact ez)) (.hyp ⟨zw,bw⟩) hn ht holes (.hyp graph)))

end PPAC.Migration.HenkinLogicalTable
