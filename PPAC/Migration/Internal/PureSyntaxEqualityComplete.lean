import PPAC.Migration.Internal.PureSyntaxEqualityRule

/-! 原等式完整查询的实际闭轨迹构造；子项／父行编码及公共轨迹见证在对象EX内消去。 -/
namespace PPAC.Migration.Internal.PureSyntaxEqualityComplete
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation

theorem condition_from_rows {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n r p q : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (he : Derives Γ (SyntaxAtomSyntax.equalCode w (env 2) (env 3) n))
    (hr : Derives Γ (PureSyntaxTrace.formulaRow w (env 0) (env 1) n r))
    (hp : Derives Γ (PureSyntaxTrace.termRow w (env 0) (env 1) (env 2) p))
    (hq : Derives Γ (PureSyntaxTrace.termRow w (env 0) (env 1) (env 3) q))
    (hcp : Derives Γ (PureSyntaxTrace.condition w p)) (hcq : Derives Γ (PureSyntaxTrace.condition w q)) :
    Derives Γ (PureSyntaxTrace.condition w r) := by
  obtain_object B := PureSyntaxTraceMerge.pairWitness w.castSucc p.castSucc q.castSucc (Fin.last m)
    from (PureSyntaxTraceMerge.two_conditions hZ w p q hcp hcq) in Δ : Γ
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hn => hn1 : environmentNat_rename,
    he => he1 : SyntaxAtomSyntax.equalCode_rename, hr => hr1 : PureSyntaxTrace.formulaRow_rename,
    hp => hp1 : PureSyntaxTrace.termRow_rename, hq => hq1 : PureSyntaxTrace.termRow_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hm := PureSyntaxEqualityRule.matrix_complete hZ1 _ _ _ _ _ _ _ hw1 hn1 he1 hr1 hp1 hq1 (.conjL (.conjR (.conjR hB))) (.conjR (.conjR (.conjR hB)))
  have ha := PureSyntaxEqualityRule.application_complete hZ1 _ _ _ _ _ _ _ hw1 hn1 he1 hr1 hp1 hq1 (.conjL (.conjR (.conjR hB))) (.conjR (.conjR (.conjR hB)))
  have hnat := HornExprRange.range hZ1 ObjectFormulaSyntax.equalityRule.head w.castSucc r.castSucc (fun i => (env i).castSucc) hw1 hn1 (.conjL hm)
  have hout := PureSyntaxTraceExtension.condition hZ1 w.castSucc (Fin.last m) r.castSucc (.conjL hB) hnat (.conjL (.conjR hB))
    (HornStepSyntax.rule_intro PureSyntaxRules.rules ObjectFormulaSyntax.equalityRule PureSyntaxEqualityRule.rule_mem _ _ _ ha)
  exact of_eq (PureSyntaxTrace.condition_rename w r Fin.castSucc).symm hout

theorem from_rows {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w n p q : Fin m) (env : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 4 w env))
    (he : Derives Γ (SyntaxAtomSyntax.equalCode w (env 2) (env 3) n))
    (hp : Derives Γ (PureSyntaxTrace.termRow w (env 0) (env 1) (env 2) p))
    (hq : Derives Γ (PureSyntaxTrace.termRow w (env 0) (env 1) (env 3) q))
    (hcp : Derives Γ (PureSyntaxTrace.condition w p)) (hcq : Derives Γ (PureSyntaxTrace.condition w q)) :
    Derives Γ (PureSyntaxTrace.formula w (env 0) (env 1) n) := by
  have hnn := SyntaxNodeInjective.constructor_range hZ 2 3 w (SyntaxAtomSyntax.two (env 2) (env 3)) n hw he
  have hi := SyntaxForestSyntax.intro_inputs 3 w (SyntaxAtomSyntax.three (env 0) (env 1) n)
    (fun i => Fin.cases (environmentNat_at w env hn 0) (fun j => Fin.cases (environmentNat_at w env hn 1) (fun k => Fin.cases hnn (fun z => Fin.elim0 z) k) j) i)
  obtain_object B := (Formula.mem (Fin.last m) w.castSucc).conj (PureSyntaxTrace.formulaRow w.castSucc (env 0).castSucc (env 1).castSucc n.castSucc (Fin.last m))
    from (SyntaxConstructors.exists_constructor hZ 3 4 w (SyntaxAtomSyntax.three (env 0) (env 1) n) hw hi) in Δ : Γ
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hn => hn1 : environmentNat_rename,
    he => he1 : SyntaxAtomSyntax.equalCode_rename, hp => hp1 : PureSyntaxTrace.termRow_rename,
    hq => hq1 : PureSyntaxTrace.termRow_rename, hcp => hcp1 : PureSyntaxTrace.condition_rename,
    hcq => hcq1 : PureSyntaxTrace.condition_rename]
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hcond := condition_from_rows hZ1 _ _ _ _ _ _ hw1 hn1 he1 (.conjR hB) hp1 hq1 hcp1 hcq1
  exact of_eq (PureSyntaxTrace.formula_rename w (env 0) (env 1) n Fin.castSucc).symm
    (PureSyntaxFormulaGraph.intro_formula _ _ _ _ _ (.conjR hB) hcond)

theorem checked_equality {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b f h t n : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (SyntaxTermSyntax.term w b f h))
    (ht : Derives Γ (SyntaxTermSyntax.term w b f t))
    (hc : Derives Γ (SyntaxAtomSyntax.equalCode w h t n)) :
    Derives Γ (PureSyntaxTrace.formula w b f n) := by
  let env : Fin 4 → Fin m := Fin.cases b (Fin.cases f (Fin.cases h (Fin.cases t Fin.elim0)))
  have hhn := SyntaxTerms.range hZ w b f h hw hh
  have htn := SyntaxTerms.range hZ w b f t hw ht
  have hen : Derives Γ (environmentNat 4 w env) := HornApplicationRules.intro_nat w env
    (fun i => Fin.cases (.conjL (.conjL hh)) (fun j => Fin.cases (.conjR (.conjL hh)) (fun l => Fin.cases hhn (fun v => Fin.cases htn (fun z => Fin.elim0 z) v) l) j) i)
  have hq := PureSyntaxTermCorrectness.checked_complete hZ w b f t hw ht
  have hhead := PureSyntaxTermCorrectness.checked_complete hZ w b f h hw hh
  obtain_object hP : P := (PureSyntaxTrace.termRow w.castSucc b.castSucc f.castSucc h.castSucc (Fin.last m)).conj (PureSyntaxTrace.condition w.castSucc (Fin.last m))
    from hhead in Δ : Γ
  have hq1 : Derives Δ (PureSyntaxTrace.term w.castSucc b.castSucc f.castSucc t.castSucc) := of_eq (PureSyntaxTrace.term_rename _ _ _ _ Fin.castSucc) (under hq P)
  let Q := (PureSyntaxTrace.termRow w.castSucc.castSucc b.castSucc.castSucc f.castSucc.castSucc t.castSucc.castSucc (Fin.last (m+1))).conj
    (PureSyntaxTrace.condition w.castSucc.castSucc (Fin.last (m+1)))
  let Ξ := Context.add Q (Context.image Formula.raise Δ)
  apply Derives.exE (p := Q) hq1
  have hZ2 := ZFContext.under (ZFContext.under hZ P) Q
  have lift {A : Formula m} (ha : Derives Γ A) : Derives Ξ A.raise.raise := under (under ha P) Q
  move_facts lift with [hw => hw2, hen => hn2 : environmentNat_rename, hc => hc2 : SyntaxAtomSyntax.equalCode_rename]
  have hP1 : Derives Ξ ((PureSyntaxTrace.termRow w.castSucc.castSucc b.castSucc.castSucc f.castSucc.castSucc h.castSucc.castSucc (Fin.last m).castSucc).conj (PureSyntaxTrace.condition w.castSucc.castSucc (Fin.last m).castSucc)) := of_eq
    (by simp only [P, Formula.raise, Formula.rename, PureSyntaxTrace.termRow_rename, PureSyntaxTrace.condition_rename]) (under hP Q)
  have hQ : Derives Ξ Q := .hyp (Or.inl rfl)
  have hout := from_rows hZ2 w.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    (fun i => (env i).castSucc.castSucc) hw2 hn2 hc2 (.conjL hP1) (.conjL hQ) (.conjR hP1) (.conjR hQ)
  exact of_eq (by simp only [Formula.raise, PureSyntaxTrace.formula_rename]; rfl) hout

end PPAC.Migration.Internal.PureSyntaxEqualityComplete
