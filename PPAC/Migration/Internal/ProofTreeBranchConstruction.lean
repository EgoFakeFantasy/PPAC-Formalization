import PPAC.Migration.Internal.ProofTreeTraceEquation

/-! 原六形状、node/root共12分支的对象正向组合；保留实际局部检查与真实递归前提。 -/
namespace PPAC.Migration.Internal.ProofTreeBranchConstruction
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation

def shape (kind : Fin 6) : ObjectProofTree.Shape :=
  match kind.val with
  | 0 => ObjectProofTree.logicalShape
  | 1 => ObjectProofTree.theoryShape
  | 2 => ObjectProofTree.mpShape
  | 3 => ObjectProofTree.forallShape
  | 4 => ObjectProofTree.strengtheningShape
  | _ => ObjectProofTree.substitutionShape

theorem indexed_shapes : List.ofFn shape = ObjectProofTree.shapes := rfl

theorem shape_mem (kind : Fin 6) : shape kind ∈ ObjectProofTree.shapes := by
  rw [← indexed_shapes]
  exact List.mem_ofFn.mpr ⟨kind, rfl⟩

private theorem variable_of_field {n tag} {xs : List (ObjectHorn.Expr n)} {e : ObjectHorn.Expr n} {i : Fin n}
    (hx : e ∈ xs) (hi : i ∈ e.variables) : i ∈ (ObjectHorn.Expr.node (.literal tag) xs).variables := by
  change i ∈ (ObjectHorn.Expr.list xs).variables
  induction xs with
  | nil => cases hx
  | cons x xs ih =>
    change i ∈ x.variables ++ (ObjectHorn.Expr.list xs).variables
    rcases List.mem_cons.mp hx with rfl | ht
    · exact List.mem_append.mpr (Or.inl hi)
    · exact List.mem_append.mpr (Or.inr (ih ht))

/-- Every coordinate occurs in the payload. Both kinds of branch include that payload in the head. -/
private theorem branch_variables (s : ObjectProofTree.Shape) (root : Bool) (i : Fin (s.extra+2)) :
    i ∈ (ObjectProofTree.branch s root).head.variables := by
  have hp : i ∈ (ObjectProofTree.payload s).variables :=
    variable_of_field (e := .var i) (List.mem_ofFn.mpr ⟨i, rfl⟩) List.mem_cons_self
  cases root
  · exact variable_of_field (e := ObjectProofTree.payload s) List.mem_cons_self hp
  · exact variable_of_field (e := ObjectProofTree.payload s) List.mem_cons_self hp

theorem head_variables (kind : Fin 6) (root : Bool) :
    ∀ i, i ∈ (ObjectProofTree.branch (shape kind) root).head.variables :=
  branch_variables (shape kind) root

theorem all_bounds {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 6) (root : Bool)
    (w r : Fin m) (env : Fin ((shape kind).extra+2) → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat ((shape kind).extra+2) w env))
    (hh : Derives Γ (graph (ObjectProofTree.branch (shape kind) root).head w env r)) :
    Derives Γ (HornExprBounds.environmentBound ((shape kind).extra+2) r env) :=
  HornExprBounds.intro_environmentBound r env (fun i => HornExprBounds.variable_bound hZ _ i (head_variables kind root i) w r env hw hn hh)

theorem rule_intro {m} {Γ : Context m} (test : Formula 1) (rules : List ObjectHorn.Rule) (rule : ObjectHorn.Rule)
    (hr : rule ∈ rules) (w r : Fin m) (he : Derives Γ (ProofTreeTracedStep.application test rule w r)) :
    Derives Γ (ProofTreeTracedStep.step test rules w r) := by
  induction rules with
  | nil => simp only [List.not_mem_nil] at hr
  | cons a rules ih =>
    rcases List.mem_cons.mp hr with h | h
    · subst rule
      exact .disjL he
    · exact .disjR (ih h)

theorem intro_branch {m} {Γ : Context m} (test : Formula 1) (hZ : ZFContext.Evidence Γ) (kind : Fin 6) (root : Bool)
    (w r : Fin m) (env : Fin ((shape kind).extra+2) → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat ((shape kind).extra+2) w env))
    (hm : Derives Γ (ProofTreeTracedStep.matrix test (ObjectProofTree.branch (shape kind) root) w r env))
    (hl : Derives Γ (ProofTreeRowLocalSyntax.localCondition test w r)) :
    Derives Γ (ProofTreeTraceSyntax.condition test w r) := by
  let rule := ObjectProofTree.branch (shape kind) root
  have hb := all_bounds hZ kind root w r env hw hn (.conjL hm)
  have hM : Derives Γ (ProofTreeTracedStep.boundedMatrix test rule w r env) := .conjI hn (.conjI hb hm)
  have ha : Derives Γ (ProofTreeTracedStep.application test rule w r) := by
    apply HornBinderRules.intro_many rule.arity (ProofTreeTracedStep.body test rule w r) env
    exact of_eq (by simp only [ProofTreeTracedStep.body, ProofTreeTracedStep.boundedMatrix_rename, assign_old, assign_slot]) hM
  have hs := rule_intro test ObjectProofTree.rules rule (ObjectProofTree.branch_mem (shape kind) (shape_mem kind) root) w r ha
  have hr := HornExprRange.range hZ rule.head w r env hw hn (.conjL hm)
  exact .impE (.conjR (ProofTreeTraceEquation.recursive_iff test hZ w r)) (.conjI hr (.conjI hs hl))

end PPAC.Migration.Internal.ProofTreeBranchConstruction
