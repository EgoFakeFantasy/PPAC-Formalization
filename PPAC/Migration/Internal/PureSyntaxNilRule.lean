import PPAC.Migration.Internal.PureSyntaxTermMatrix
import PPAC.Migration.Internal.TypedArgumentListCases

/-! 原nil规则的真实四字段矩阵与纯空参数列；所有元数据为内部候选。 -/
namespace PPAC.Migration.Internal.PureSyntaxNilRule
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation.ObjectHorn (Expr)
open YesMetaZFC.Automation

def fields : Fin 4 → Expr 2 := PureSyntaxTrace.four (.var 0) (.var 1) (.literal 0) (Expr.list [])

theorem actual_head : ObjectTermSyntax.nilRule.head = Expr.node (.literal 1) (List.ofFn fields) := rfl

theorem rule_mem : ObjectTermSyntax.nilRule ∈ PureSyntaxRules.rules :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem nil_iff {m a} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w y : Fin m) (env : Fin a → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat a w env)) :
    Derives Γ ((graph (Expr.list []) w env y).iff (StructuralListSyntax.nilCode w y)) :=
  OriginalArgumentsNilValue.nil_iff hZ w y env hw hn

theorem matrix_sound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f k n r R : Fin m)
    (env : Fin 2 → Fin m) (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 2 w env))
    (hr : Derives Γ (PureSyntaxTrace.argumentRow w b f k n r))
    (hm : Derives Γ (HornRuleSyntax.matrix ObjectTermSyntax.nilRule w r R env)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.termList w k b f n) := by
  have hg := Derives.conjL hm
  rw [actual_head] at hg
  have h0 := HornNodeFields.field_4 hZ 1 fields w r env (PureSyntaxTrace.four b f k n) 0 hw hn hg hr
  have h1 := HornNodeFields.field_4 hZ 1 fields w r env (PureSyntaxTrace.four b f k n) 1 hw hn hg hr
  have h2 := HornNodeFields.field_4 hZ 1 fields w r env (PureSyntaxTrace.four b f k n) 2 hw hn hg hr
  have h3 := HornNodeFields.field_4 hZ 1 fields w r env (PureSyntaxTrace.four b f k n) 3 hw hn hg hr
  have hc : Derives Γ (SyntaxTermSyntax.contexts w b f) := .conjI
    (mem_subst (eq_symm (.conjR h0)) (environmentNat_at w env hn 0))
    (mem_subst (eq_symm (.conjR h1)) (environmentNat_at w env hn 1))
  have hnil := Derives.impE (.conjL (nil_iff hZ w n env hw hn)) h3
  exact TypedArgumentListConstruction.nil_list hZ w k b f n hw h2 hc hnil

theorem matrix_complete {m} {Γ : Context m} (w k n r R : Fin m) (env : Fin 2 → Fin m)
    (hn : Derives Γ (environmentNat 2 w env)) (hk : Derives Γ (empty k))
    (hnil : Derives Γ (StructuralListSyntax.nilCode w n))
    (hr : Derives Γ (PureSyntaxTrace.argumentRow w (env 0) (env 1) k n r)) :
    Derives Γ (HornRuleSyntax.matrix ObjectTermSyntax.nilRule w r R env) := by
  have hs : ∀ j : Fin 4, Derives Γ (graph (fields j) w env (PureSyntaxTrace.four (env 0) (env 1) k n j)) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact .conjI (environmentNat_at w env hn 0) (.eqRefl _)
    · refine Fin.cases ?_ (fun l => ?_) i
      · exact .conjI (environmentNat_at w env hn 1) (.eqRefl _)
      · refine Fin.cases ?_ (fun z => ?_) l
        · exact hk
        · refine Fin.cases ?_ (fun z => Fin.elim0 z) z
          exact HornExprStructural.nil_graph w n env hnil
  have hg := HornExprForest.constructor_graph 4 1 fields w r env (PureSyntaxTrace.four (env 0) (env 1) k n) hs hr
  exact .conjI (of_eq (congrArg (fun e => graph e w env r) actual_head.symm) hg)
    (.conjI HornRuleSyntax.truth_proved HornRuleSyntax.truth_proved)

theorem application_complete {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w k n r R : Fin m)
    (env : Fin 2 → Fin m) (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 2 w env))
    (hk : Derives Γ (empty k)) (hnil : Derives Γ (StructuralListSyntax.nilCode w n))
    (hr : Derives Γ (PureSyntaxTrace.argumentRow w (env 0) (env 1) k n r)) :
    Derives Γ (HornApplicationSyntax.application ObjectTermSyntax.nilRule w r R) := by
  have hm := matrix_complete w k n r R env hn hk hnil hr
  have hb := HornExprBounds.intro_environmentBound r env (fun i =>
    HornExprBounds.variable_bound hZ ObjectTermSyntax.nilRule.head i (PureSyntaxRules.head_variables _ rule_mem i) w r env hw hn (.conjL hm))
  exact HornApplicationRules.intro_application _ w r R env hn hb hm

theorem application_sound {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f k n r R : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (PureSyntaxTrace.argumentRow w b f k n r))
    (ha : Derives Γ (HornApplicationSyntax.application ObjectTermSyntax.nilRule w r R)) :
    Derives Γ (SyntaxMixedImageCodeSyntax.termList w k b f n) := by
  let B := HornApplicationSyntax.body ObjectTermSyntax.nilRule w r R
  let Δ := Context.add B (raisedContext 2 Γ)
  apply HornApplicationRules.eliminate_application ObjectTermSyntax.nilRule w r R _ ha
  move_facts (HornBinderRules.under_body 2 · B) with [hw => hw1, hr => hr1 : PureSyntaxTrace.argumentRow_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have ht := matrix_sound (HornBinderRules.zf_body 2 hZ B) _ _ _ _ _ _ _ (slot 2) hw1 (.conjL hB) hr1 (.conjR (.conjR hB))
  exact of_eq (SyntaxMixedImageCodeSyntax.termList_rename w k b f n (old 2)).symm ht

end PPAC.Migration.Internal.PureSyntaxNilRule
