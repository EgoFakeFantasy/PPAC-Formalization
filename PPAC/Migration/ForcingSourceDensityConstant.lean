import PPAC.Migration.ForcingAtomicMono
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.InternalProofImplication
import PPAC.Migration.InternalProofBackground

/-! The source nullary cases use the actual forcing compilation and its
mixed output. The OpenAI falsum density branch needs the exact same falsum
in the density witness; the native truth constant uses original axiom 7. -/
namespace PPAC.Migration.ForcingSourceDensityConstant
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open SyntaxNodeSyntax (constructor constructor_rename)
open YesMetaZFC.Automation

set_option maxRecDepth 16384

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

private abbrev constant {m} (truth : Bool) (w N : Fin m) : Formula m :=
  constructor 0 (SyntaxAtomSyntax.nullaryTag truth) w Fin.elim0 N

private theorem constant_rename {m l} (truth : Bool) (w N : Fin m) (ρ : Fin m → Fin l) :
    (constant truth w N).rename ρ = constant truth (ρ w) (ρ N) := by
  rw [constructor_rename]
  rfl

private theorem constant_subst {m} {Γ : Context m} (truth : Bool) (w N M : Fin m)
    (he : Derives Γ (.equal N M)) (hc : Derives Γ (constant truth w N)) :
    Derives Γ (constant truth w M) := by
  let P := constant truth w.castSucc (Fin.last m)
  exact of_eq (by simp only [P, Formula.instantiate, constant_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq])
    (.eqSubst P he (of_eq (by simp only [P, Formula.instantiate, constant_rename, Fin.lastCases_last,
      Fin.lastCases_castSucc, id_eq]) hc))

/-- The source compiler's exact constant code survives the actual mixed query. -/
theorem output_code {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (truth : Bool)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z a A B C f j n N b d L S Q : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (formulaCode w n a z))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hc : Derives Γ (constant truth w n))
    (hN : Derives Γ (ForcingCodeRecursion.compiled R H w z f j a n N))
    (hQ : Derives Γ (substituted w L S a f b d N Q)) : Derives Γ ((Formula.equal N n).conj (.equal Q n)) := by
  have hEq := ForcingCodeUnary.nullary hZ truth R H w z f j a A B C n N hw hn hA hB hC hc hN
  have hConst := constant_subst truth w n N (eq_symm hEq) hc
  have hq := SyntaxMixedFormulaNullary.unique hZ truth w L S a f b d N Q hw hConst hQ
  exact .conjI hEq (eq_trans hq hEq)

theorem truth_proof {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b F : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hF : Derives Γ (formulaCode w F z b)) (hc : Derives Γ (constant true w F)) :
    Derives Γ (InternalProofConjunction.proved test w z b F) := by
  let t : ObjectTreeTemplate.Template 1 := .leaf 1
  let env : Fin 1 → Fin m := fun _ => b
  have ht := FormulaCodeProperties.guards w F z b hF
  have hg : Derives Γ (graph t.expr w env F) :=
    HornExprForest.constructor_graph 0 1 Fin.elim0 w F env Fin.elim0 (fun i => Fin.elim0 i) hc
  have ha : ObjectLogicalAxiom.prop 7 0 t.expr ∈ ObjectLogicalAxiom.shapes := by
    change ObjectLogicalAxiom.rule7 ∈ ObjectLogicalAxiom.shapes
    simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]
  exact InternalProofTemplates.template_axiom hZ test 7 t (Or.inr rfl) ha w z F env
    hw hz (.conjR ht) (.conjI (.conjR (.conjR ht)) HornRuleSyntax.truth_proved)
    HornRuleSyntax.truth_proved (fun i hi => by
      simp [t, ObjectTreeTemplate.Template.expr, ObjectHorn.Expr.node, ObjectHorn.Expr.list,
        ObjectHorn.Expr.variables] at hi) hg

end PPAC.Migration.ForcingSourceDensityConstant
