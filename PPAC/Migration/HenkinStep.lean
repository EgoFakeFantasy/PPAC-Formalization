import PPAC.Migration.HenkinWitness

namespace PPAC.Migration.HenkinStep
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open HornBinderSyntax (old slot existsMany)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxLogicalSyntax (singleCode singleCode_rename)
open HenkinConditions (consistent consistent_rename positiveAt pos_move)
set_option maxRecDepth 16384
private abbrev test := OriginalAxiomCodeTest.test false

def hasBody {m} (w A : Fin m) := Formula.ex (singleCode 10 w.castSucc (Fin.last m) A.castSucc)

private theorem head_move {m l} (w A : Fin m) (r : Fin m → Fin l) :
    (hasBody w A).rename r = hasBody (r w) (r A) := by
  simp only [hasBody,Formula.rename,singleCode_rename,Formula.liftRen,Fin.lastCases_last,Fin.lastCases_castSucc]

/-- Slots carry the existential matrix, the intermediate diagram D ∧ A,
and all seven fields of the verified fresh witness extension. -/
def freshAt {m} (w z b D A F B G : Fin m) (v : Fin 9 → Fin m) :=
  (singleCode 10 w (v 0) A).conj ((positiveAt w z b D A F (v 1)).conj
    ((HenkinWitness.overAt w z b (v 1) (v 0) F (fun i : Fin 7 => v i.succ.succ)).conj
      ((Formula.equal B (v 3)).conj (.equal G (v 8)))))

theorem fresh_move {m l} (w z b D A F B G : Fin m) (v : Fin 9 → Fin m) (r : Fin m → Fin l) :
    (freshAt w z b D A F B G v).rename r = freshAt (r w) (r z) (r b) (r D) (r A) (r F) (r B) (r G) (r ∘ v) := by
  simp only [freshAt,Formula.rename,singleCode_rename,pos_move,HenkinWitness.over_move,Function.comp_def]

/-- Actual new scope and diagram are outputs, so this graph can be iterated. -/
def action {m} (w z b D A F B G : Fin m) := ((Formula.equal B b).conj
  ((Formula.equal G D).conj (InternalProofCurry.result test w z b D A F))).disj
  (((Formula.equal B b).conj ((hasBody w A).neg.conj (positiveAt w z b D A F G))).disj
    (existsMany 9 (freshAt (old 9 w) (old 9 z) (old 9 b) (old 9 D) (old 9 A) (old 9 F)
      (old 9 B) (old 9 G) (slot 9))))

private theorem action_move {m l} (w z b D A F B G : Fin m) (r : Fin m → Fin l) :
    (action w z b D A F B G).rename r = action (r w) (r z) (r b) (r D) (r A) (r F) (r B) (r G) := by
  simp only [action,Formula.neg,Formula.rename,InternalProofCurry.result_rename,head_move,pos_move,
    HornBinderSyntax.existsMany_rename,fresh_move,HornBinderSyntax.lift_old,Function.comp_def,HornBinderSyntax.lift_slot]

def record {m} (w z b D A F B G : Fin m) := (formulaCode w G z B).conj
  ((consistent w z B G F).conj (((Formula.equal b B).disj (successor B b)).conj (action w z b D A F B G)))

theorem record_move {m l} (w z b D A F B G : Fin m) (r : Fin m → Fin l) :
    (record w z b D A F B G).rename r = record (r w) (r z) (r b) (r D) (r A) (r F) (r B) (r G) := by
  simp only [record,Formula.rename,formulaCode_rename,consistent_rename,successor_rename,action_move]

def outputs {m} (w z b D A F : Fin m) := existsMany 2
  (record (old 2 w) (old 2 z) (old 2 b) (old 2 D) (old 2 A) (old 2 F) (slot 2 0) (slot 2 1))

private theorem outputs_move {m l} (w z b D A F : Fin m) (r : Fin m → Fin l) :
    (outputs w z b D A F).rename r = outputs (r w) (r z) (r b) (r D) (r A) (r F) := by
  simp only [outputs,HornBinderSyntax.existsMany_rename,record_move,HornBinderSyntax.lift_old,HornBinderSyntax.lift_slot]

private theorem pack {m} {Γ : Context m} (w z b D A F B G : Fin m)
    (ty : Derives Γ (formulaCode w G z B)) (ok : Derives Γ (consistent w z B G F))
    (scope : Derives Γ ((Formula.equal b B).disj (successor B b)))
    (act : Derives Γ (action w z b D A F B G)) : Derives Γ (outputs w z b D A F) := by
  let v : Fin 2 → Fin m := Fin.cases B (fun _ => G)
  apply HornBinderRules.intro_many 2 _ v
  simp only [record_move,HornBinderSyntax.assign_old,HornBinderSyntax.assign_slot]
  exact .conjI ty (.conjI ok (.conjI scope act))

private theorem no {m} {Γ : Context m} (w z b D A F : Fin m) (ty : Derives Γ (formulaCode w D z b))
    (ok : Derives Γ (consistent w z b D F)) (neg : Derives Γ (InternalProofCurry.result test w z b D A F)) :
    Derives Γ (outputs w z b D A F) :=
  pack w z b D A F b D ty ok (.disjL (.eqRefl _)) (.disjL (.conjI (.eqRefl _) (.conjI (.eqRefl _) neg)))

private theorem fresh {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F body C : Fin m) (v : Fin 7 → Fin m)
    (ow : Derives Γ (omega w))
    (head : Derives Γ (singleCode 10 w body A)) (pos : Derives Γ (positiveAt w z b D A F C))
    (row : Derives Γ (HenkinWitness.overAt w z b C body F v)) : Derives Γ (outputs w z b D A F) := by
  let fields : Fin 9 → Fin m := Fin.cases body (Fin.cases C v)
  have newPos := Derives.conjR (.conjR row)
  have succ := Derives.conjR (SyntaxWeakenFreeOutput.input_of_weakened zf w z b (v 1) C (v 5) ow (.conjL (.conjR row)))
  apply pack w z b D A F (v 1) (v 6) (.conjL (.conjR newPos)) (.conjL (.conjR (.conjR newPos))) (.disjR succ)
  apply Derives.disjR
  apply Derives.disjR
  apply HornBinderRules.intro_many 9 _ fields
  simp only [fresh_move,HornBinderSyntax.assign_old,Function.comp_def,HornBinderSyntax.assign_slot]
  exact .conjI head (.conjI pos (.conjI row (.conjI (.eqRefl _) (.eqRefl _))))

private theorem existential {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F body : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (ok : Derives Γ (consistent w z b D F)) (atp : Derives Γ (formulaCode w A z b))
    (head : Derives Γ (singleCode 10 w body A))
    (qf : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F)) :
    Derives Γ (outputs w z b D A F) := by
  apply Derives.disjE (HenkinWitness.decide_exists zf w z b D body A F ow ez dt atp head qf)
  · exact no w z b D A F (add dt _) (add ok _) (.hyp (Or.inl rfl))
  · let H := Formula.ex ((positiveAt w.castSucc z.castSucc b.castSucc D.castSucc A.castSucc F.castSucc (Fin.last m)).conj
      (HenkinWitness.extension w.castSucc z.castSucc b.castSucc (Fin.last m) body.castSucc F.castSucc))
    refine NativeProofQuotation.eliminate_objects (ZFContext.add zf H) 1 (fun r v =>
      (positiveAt (r w) (r z) (r b) (r D) (r A) (r F) (v 0)).conj
        (HenkinWitness.extension (r w) (r z) (r b) (v 0) (r body) (r F))) (.hyp (Or.inl rfl)) _ ?_
    intro l Δ r c zf₁ lift branch
    have pos := Derives.conjL branch
    have hd := of_eq (singleCode_rename _ _ _ _ r) (lift (add head H))
    have ow₁ := of_eq (omega_rename _ r) (lift (add ow H))
    rw [outputs_move]
    refine NativeProofQuotation.eliminate_objects zf₁ 7 (fun s v =>
      HenkinWitness.overAt (s (r w)) (s (r z)) (s (r b)) (s (c 0)) (s (r body)) (s (r F)) v)
      (.conjR branch) _ ?_
    intro n Θ s v zf₂ move row
    rw [outputs_move]
    exact fresh zf₂ _ _ _ _ _ _ _ _ v (of_eq (omega_rename _ s) (move ow₁)) (of_eq (singleCode_rename _ _ _ _ s) (move hd))
      (of_eq (pos_move _ _ _ _ _ _ _ s) (move pos)) row

theorem total {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (ok : Derives Γ (consistent w z b D F)) (atp : Derives Γ (formulaCode w A z b))
    (qf : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F)) :
    Derives Γ (outputs w z b D A F) := by
  let H := hasBody w A
  apply SourcePropositional.by_cases H
  · refine NativeProofQuotation.eliminate_objects (ZFContext.add zf H) 1 (fun r v =>
      singleCode 10 (r w) (v 0) (r A)) (.hyp (Or.inl rfl)) _ ?_
    intro l Δ r v zf₁ move hd
    rw [outputs_move]
    exact existential zf₁ _ _ _ _ _ _ (v 0) (of_eq (omega_rename _ r) (move (add ow H)))
      (of_eq (empty_rename _ r) (move (add ez H))) (of_eq (formulaCode_rename _ _ _ _ r) (move (add dt H)))
      (of_eq (consistent_rename _ _ _ _ _ r) (move (add ok H))) (of_eq (formulaCode_rename _ _ _ _ r) (move (add atp H)))
      hd (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move (add qf H)))
  · have fHead := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] w F Fin.elim0 ow (.eqRefl _) qf
    have ft := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff zf false w z b F ow fHead))
      (.conjR (FormulaCodeProperties.guards _ _ _ _ dt))
    apply Derives.disjE (add (HenkinConditions.decide_formula zf w z b D A F ow ez dt atp ft) H.neg)
    · let J := Formula.ex (positiveAt w.castSucc z.castSucc b.castSucc D.castSucc A.castSucc F.castSucc (Fin.last m))
      refine NativeProofQuotation.eliminate_objects (ZFContext.add (ZFContext.add zf H.neg) J) 1
        (fun r v => positiveAt (r w) (r z) (r b) (r D) (r A) (r F) (v 0)) (.hyp (Or.inl rfl)) _ ?_
      intro l Δ r v _ move pos
      have neg := move (Source.Derives.hyp (Or.inr (Or.inl rfl)) :
        Derives (Context.add J (Context.add H.neg Γ)) H.neg)
      rw [outputs_move]
      apply pack _ _ _ _ _ _ (r b) (v 0) (.conjL (.conjR pos)) (.conjL (.conjR (.conjR pos))) (.disjL (.eqRefl _))
      exact .disjR (.disjL (.conjI (.eqRefl _) (.conjI (of_eq (by simp only [H,Formula.neg,Formula.rename,head_move]) neg) pos)))
    · exact no _ _ _ _ _ _ (add (add dt H.neg) _) (add (add ok H.neg) _) (.hyp (Or.inl rfl))

def sentence : Sentence := ((omega (0 : Fin 6)).imp ((empty 1).imp ((formulaCode 0 3 1 2).imp
  ((consistent 0 1 2 3 5).imp ((formulaCode 0 4 1 2).imp
    ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 5).imp (outputs 0 1 2 3 4 5))))))).close

theorem kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence sentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  apply total (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5
  all_goals apply Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

end PPAC.Migration.HenkinStep
