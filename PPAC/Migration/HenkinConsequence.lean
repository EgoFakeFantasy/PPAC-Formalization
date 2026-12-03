import PPAC.Migration.HenkinStep
import PPAC.Migration.ForcingOldParentInstance
import PPAC.Migration.Internal.SyntaxWeakenFreeAtoms

namespace PPAC.Migration.HenkinConsequence
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxWeakenFreeSyntax (weakened weakened_rename)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open HenkinConditions (positiveAt pos_move)
private abbrev test := OriginalAxiomCodeTest.test false
set_option maxRecDepth 16384

/-- Reuse the native rule-5 substitution on the very maps contained in
the old diagram's weakening. No extra map or proof tree is a premise. -/
theorem raise_arrow {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b B C X W Y : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z))
    (wc : Derives Γ (weakened w z b B C W)) (wx : Derives Γ (weakened w z b B X Y))
    (cx : Derives Γ (implication test w z b C X)) : Derives Γ (implication test w z B W Y) := by
  have hb := Derives.conjR (SyntaxWeakenFreeOutput.input_of_weakened zf _ _ _ _ _ _ ow wc)
  refine NativeProofQuotation.eliminate_objects zf 2 (fun r v =>
    (SyntaxIdentityMapSyntax.identityCode (r w) (r z) (v 0)).conj
      ((SyntaxFreeShiftSyntax.shiftCode (r w) (r b) (r B) (v 1)).conj
        (SyntaxRenameJudgmentSyntax.renamed (r w) (v 0) (v 1) (r z) (r b) (r z) (r B) (r C) (r W))))
    wc _ ?_
  intro n Δ r v zf₁ move row
  rw [implication_rename]
  exact ForcingOldParentInstance.raise_implication zf₁ test _ _ _ _ _ _ _ _ _ _
    (of_eq (omega_rename _ r) (move ow)) (of_eq (empty_rename _ r) (move ez)) (of_eq (successor_rename _ _ r) (move hb))
    (.conjL row) (.conjL (.conjR row)) (of_eq (weakened_rename _ _ _ _ _ _ r) (move wc))
    (of_eq (weakened_rename _ _ _ _ _ _ r) (move wx)) (of_eq (implication_rename test _ _ _ _ _ r) (move cx))

theorem plain {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F C X : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (xt : Derives Γ (formulaCode w X z b)) (pos : Derives Γ (positiveAt w z b D A F C))
    (dx : Derives Γ (implication test w z b D X)) : Derives Γ (implication test w z b C X) :=
  ForcingRelationGuardProof.chain zf test w z b C D X ow ez (.conjL (.conjR pos)) dt xt
    (.conjL (.conjR (.conjR (.conjR pos)))) dx

theorem project_fresh {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b F C body X Y : Fin m) (v : Fin 7 → Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (new : Derives Γ (HenkinWitness.overAt w z b C body F v))
    (xy : Derives Γ (weakened w z b (v 1) X Y)) (cx : Derives Γ (implication test w z b C X)) :
    Derives Γ (implication test w z (v 1) (v 6) Y) := by
  have yt := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ xy
  have cw := Derives.conjL (.conjR new)
  have wt := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ cw
  have newPos := Derives.conjR (.conjR new)
  have wy := raise_arrow zf w z b (v 1) C X (v 5) Y ow ez cw xy cx
  exact ForcingRelationGuardProof.chain zf test w z (v 1) (v 6) (v 5) Y ow ez (.conjL (.conjR newPos)) wt yt
    (.conjL (.conjR (.conjR (.conjR newPos)))) wy

/-- Every consequence of the old consistent diagram is proved by the new
diagram on the actual raised code Y, even when X is nonstandard. -/
theorem witnessed {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F C body X Y : Fin m) (v : Fin 7 → Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (pos : Derives Γ (positiveAt w z b D A F C)) (new : Derives Γ (HenkinWitness.overAt w z b C body F v))
    (xy : Derives Γ (weakened w z b (v 1) X Y)) (dx : Derives Γ (implication test w z b D X)) :
    Derives Γ (implication test w z (v 1) (v 6) Y) :=
  project_fresh zf w z b F C body X Y v ow ez new xy (plain zf w z b D A F C X ow ez dt
    (SyntaxWeakenFreeOutput.source_type zf _ _ _ _ _ _ ow xy) pos dx)

def lifted {m} (w z b X B Y : Fin m) :=
  ((Formula.equal b B).conj (.equal X Y)).disj (weakened w z b B X Y)

private theorem lifted_move {m l} (w z b X B Y : Fin m) (r : Fin m → Fin l) :
    (lifted w z b X B Y).rename r = lifted (r w) (r z) (r b) (r X) (r B) (r Y) := by
  simp only [lifted,Formula.rename,weakened_rename]

def carry {m} (w z b X B G : Fin m) := Formula.ex
  ((lifted w.castSucc z.castSucc b.castSucc X.castSucc B.castSucc (Fin.last m)).conj
    (implication test w.castSucc z.castSucc B.castSucc G.castSucc (Fin.last m)))

theorem carry_move {m l} (w z b X B G : Fin m) (r : Fin m → Fin l) :
    (carry w z b X B G).rename r = carry (r w) (r z) (r b) (r X) (r B) (r G) := by
  simp only [carry,Formula.rename,lifted_move,implication_rename,Formula.liftRen,Fin.lastCases_last,Fin.lastCases_castSucc]

private theorem keep {m} {Γ : Context m} (w z b X B G Y : Fin m) (l : Derives Γ (lifted w z b X B Y))
    (p : Derives Γ (implication test w z B G Y)) : Derives Γ (carry w z b X B G) := by
  apply Derives.exI Y
  exact of_eq (by simp only [Formula.instantiate,Formula.rename,lifted_move,implication_rename,
    Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]) (.conjI l p)

private theorem align {m} {Γ : Context m} (w z b X B G C T : Fin m) (scope : Derives Γ (.equal B C))
    (diagram : Derives Γ (.equal G T)) (p : Derives Γ (carry w z b X C T)) : Derives Γ (carry w z b X B G) := by
  let Q := carry w.castSucc z.castSucc b.castSucc X.castSucc (Fin.last m) T.castSucc
  have atC (u : Fin m) : Q.instantiate u = carry w z b X u T := by
    simp only [Q,Formula.instantiate,carry_move,Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]
  have h := of_eq (atC B) (.eqSubst Q (eq_symm scope) (of_eq (atC C).symm p))
  let R := carry w.castSucc z.castSucc b.castSucc X.castSucc B.castSucc (Fin.last m)
  have atT (u : Fin m) : R.instantiate u = carry w z b X B u := by
    simp only [R,Formula.instantiate,carry_move,Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]
  exact of_eq (atT G) (.eqSubst R (eq_symm diagram) (of_eq (atT T).symm h))

private theorem keep_fresh {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b F C body X : Fin m) (v : Fin 7 → Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z))
    (xt : Derives Γ (formulaCode w X z b))
    (new : Derives Γ (HenkinWitness.overAt w z b C body F v))
    (cx : Derives Γ (implication test w z b C X)) : Derives Γ (carry w z b X (v 1) (v 6)) := by
  have succ := Derives.conjR (SyntaxWeakenFreeOutput.input_of_weakened zf w z b (v 1) C (v 5) ow (.conjL (.conjR new)))
  have ex := SyntaxWeakenFreeOutput.exists_output zf w z b (v 1) X ow (.conjI xt succ)
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r u => weakened (r w) (r z) (r b) (r (v 1)) (r X) (u 0)) ex _ ?_
  intro l Δ r u zf₁ move weak
  rw [carry_move]
  exact keep _ _ _ _ _ _ (u 0) (.disjR weak) (project_fresh zf₁ _ _ _ _ _ _ _ (u 0) (r ∘ v)
    (of_eq (omega_rename _ r) (move ow)) (of_eq (empty_rename _ r) (move ez))
    (of_eq (HenkinWitness.over_move _ _ _ _ _ _ v r) (move new)) weak
    (of_eq (implication_rename test _ _ _ _ _ r) (move cx)))

theorem propagate {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F B G X : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (xt : Derives Γ (formulaCode w X z b)) (step : Derives Γ (HenkinStep.record w z b D A F B G))
    (dx : Derives Γ (implication test w z b D X)) : Derives Γ (carry w z b X B G) := by
  have act := Derives.conjR (.conjR (.conjR step))
  apply Derives.disjE act
  · apply align w z b X B G b D (.conjL (.hyp (Or.inl rfl))) (.conjL (.conjR (.hyp (Or.inl rfl))))
    exact keep w z b X b D X (.disjL (.conjI (.eqRefl _) (.eqRefl _))) (add dx _)
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · apply align w z b X B G b G (.conjL (.hyp (Or.inl rfl))) (.eqRefl _)
      apply keep w z b X b G X (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
      exact plain (ZFContext.add (ZFContext.add zf _) _) w z b D A F G X (add (add ow _) _) (add (add ez _) _)
        (add (add dt _) _) (add (add xt _) _) (.conjR (.conjR (.hyp (Or.inl rfl)))) (add (add dx _) _)
    · refine NativeProofQuotation.eliminate_objects (ZFContext.add (ZFContext.add zf _) _) 9 (fun r v =>
        (SyntaxLogicalSyntax.singleCode 10 (r w) (v 0) (r A)).conj ((positiveAt (r w) (r z) (r b) (r D) (r A) (r F) (v 1)).conj
          ((HenkinWitness.overAt (r w) (r z) (r b) (v 1) (v 0) (r F) (fun i : Fin 7 => v i.succ.succ)).conj
            ((Formula.equal (r B) (v 3)).conj (.equal (r G) (v 8)))))) (.hyp (Or.inl rfl)) _ ?_
      intro l Δ r v zf₁ move row
      rw [carry_move]
      have eqs := Derives.conjR (.conjR (.conjR row))
      apply align _ _ _ _ _ _ (v 3) (v 8) (.conjL eqs) (.conjR eqs)
      have ow' := of_eq (omega_rename _ r) (move (add (add ow _) _))
      have ez' := of_eq (empty_rename _ r) (move (add (add ez _) _))
      have dt' := of_eq (formulaCode_rename _ _ _ _ r) (move (add (add dt _) _))
      have xt' := of_eq (formulaCode_rename _ _ _ _ r) (move (add (add xt _) _))
      exact keep_fresh zf₁ _ _ _ _ (v 1) (v 0) _ (fun i : Fin 7 => v i.succ.succ)
        ow' ez' xt' (.conjL (.conjR (.conjR row))) (plain zf₁ _ _ _ _ _ _ _ _ ow' ez' dt' xt' (.conjL (.conjR row))
          (of_eq (implication_rename test _ _ _ _ _ r) (move (add (add dx _) _))))

/-- At the scheduled tick the original checker proves either the
refutation in the old diagram or the transported request in the new one. -/
theorem signed {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F B G : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (atp : Derives Γ (formulaCode w A z b))
    (step : Derives Γ (HenkinStep.record w z b D A F B G)) :
    Derives Γ ((InternalProofCurry.result test w z b D A F).disj (carry w z b A B G)) := by
  apply Derives.disjE (.conjR (.conjR (.conjR step)))
  · exact .disjL (.conjR (.conjR (.hyp (Or.inl rfl))))
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · apply Derives.disjR
      apply align w z b A B G b G (.conjL (.hyp (Or.inl rfl))) (.eqRefl _)
      exact keep _ _ _ _ _ _ A (.disjL (.conjI (.eqRefl _) (.eqRefl _)))
        (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.hyp (Or.inl rfl))))))))
    · apply Derives.disjR
      refine NativeProofQuotation.eliminate_objects (ZFContext.add (ZFContext.add zf _) _) 9 (fun r v =>
        (SyntaxLogicalSyntax.singleCode 10 (r w) (v 0) (r A)).conj ((positiveAt (r w) (r z) (r b) (r D) (r A) (r F) (v 1)).conj
          ((HenkinWitness.overAt (r w) (r z) (r b) (v 1) (v 0) (r F) (fun i : Fin 7 => v i.succ.succ)).conj
            ((Formula.equal (r B) (v 3)).conj (.equal (r G) (v 8)))))) (.hyp (Or.inl rfl)) _ ?_
      intro l Δ r v zf₁ move row
      rw [carry_move]
      have eqs := Derives.conjR (.conjR (.conjR row))
      apply align _ _ _ _ _ _ (v 3) (v 8) (.conjL eqs) (.conjR eqs)
      exact keep_fresh zf₁ _ _ _ _ (v 1) (v 0) _ (fun i : Fin 7 => v i.succ.succ)
        (of_eq (omega_rename _ r) (move (add (add ow _) _))) (of_eq (empty_rename _ r) (move (add (add ez _) _)))
        (of_eq (formulaCode_rename _ _ _ _ r) (move (add (add atp _) _))) (.conjL (.conjR (.conjR row)))
        (.conjR (.conjR (.conjR (.conjR (.conjL (.conjR row))))))

def sentence : Sentence := ((omega (0 : Fin 9)).imp ((empty 1).imp ((formulaCode 0 3 1 2).imp ((formulaCode 0 8 1 2).imp
  ((HenkinStep.record 0 1 2 3 4 5 6 7).imp ((implication test 0 1 2 3 8).imp (carry 0 1 2 8 6 7))))))).close

theorem kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence sentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  apply propagate (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5 6 7 8
  all_goals apply Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

theorem falsum_fixed {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w a b B F Y : Fin m)
    (ow : Derives Γ (omega w)) (quoted : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (weak : Derives Γ (weakened w a b B F Y)) : Derives Γ (.equal F Y) := by
  have head := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] w F Fin.elim0 ow (.eqRefl _) quoted
  refine NativeProofQuotation.eliminate_objects zf 2 (fun r codes =>
    (SyntaxIdentityMapSyntax.identityCode (r w) (r a) (codes 0)).conj
      ((SyntaxFreeShiftSyntax.shiftCode (r w) (r b) (r B) (codes 1)).conj
        (SyntaxRenameJudgmentSyntax.renamed (r w) (codes 0) (codes 1) (r a) (r b) (r a) (r B) (r F) (r Y))))
    weak _ ?_
  intro l Δ r c zf₁ move row
  have idc := Derives.conjL row
  have sh := Derives.conjL (.conjR row)
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s g =>
    (SyntaxMapCodeSyntax.encoded (s (r w)) (g 0) (s (r a)) (s (r a)) (s (c 0))).conj
      (SyntaxRenameTermIdentity.diagonal (g 0))) idc _ ?_
  intro k Θ s f zf₂ next eg
  have sh₂ := of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ s) (next sh)
  refine NativeProofQuotation.eliminate_objects zf₂ 1 (fun t g =>
    (SyntaxMapCodeSyntax.encoded (t (s (r w))) (g 0) (t (s (r b))) (t (s (r B))) (t (s (c 1)))).conj
      (SyntaxFreeShiftSyntax.shiftMap (t (s (r w))) (t (s (r b))) (t (s (r B))) (g 0))) sh₂ _ ?_
  intro n Ξ t g zf₃ last row₂
  let u := t ∘ s ∘ r
  have lift {p : Formula m} (hp : Derives Γ p) : Derives Ξ (p.rename u) :=
    of_eq (by simp only [rename_comp]; rfl) (last (next (move hp)))
  have shape := of_eq (SyntaxNodeSyntax.constructor_rename 0 0 w Fin.elim0 F u) (lift head)
  have none : (fun i : Fin 0 => u (Fin.elim0 i)) = Fin.elim0 := funext (fun i => i.elim0)
  rw [none] at shape
  have law := SyntaxWeakenFreeAtoms.nullary_iff zf₃ false (u w) (u a) (u b) (u B) (u F) (u Y)
    (t (s (c 0))) (t (s (c 1))) (t (f 0)) (g 0) (of_eq (omega_rename _ u) (lift ow))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ t)
      (last (of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ s) (next idc))))
    (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ t) (last sh₂))
    (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ t) (last (.conjL eg))) (.conjL row₂) shape
  exact .impE (.conjL law) (of_eq (weakened_rename _ _ _ _ _ _ u) (lift weak))

end PPAC.Migration.HenkinConsequence
