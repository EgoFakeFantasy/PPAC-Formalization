import PPAC.Migration.CheckerBinary

namespace PPAC.Migration.CheckerBinder
open Internal Source SourceAlgebra SourceLogic OmegaSyntax ForcingSeparationTrace CheckerBinary
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384
set_option autoImplicit false

/-- Compare a concrete child program with readings made in its canonical bound
context. The compiler records the successor depth as an internal object. -/
private theorem read_depth {m} {Γ : Context m} (bit : Bool) (w z d D free x c t : Fin m)
    (eqn : Derives Γ (.equal d D)) (given : Derives Γ (reads bit w z d free x c t)) :
    Derives Γ (reads bit w z D free x c t) := by
  let pred := reads bit w.castSucc z.castSucc (Fin.last m) free.castSucc x.castSucc c.castSucc t.castSucc
  have atValue (v : Fin m) : pred.instantiate v = reads bit w z v free x c t := by
    simp only [pred,Formula.instantiate,reads_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
  exact of_eq (atValue D) (.eqSubst pred eqn (of_eq (atValue d).symm given))

def allAssignments {m : Nat} (w z D free x U R c : Fin m) : Formula m := .all
  ((existsEvaluationInputAt w.castSucc U.castSucc R.castSucc c.castSucc (Fin.last m)).imp
    (coherent w.castSucc z.castSucc D.castSucc free.castSucc x.castSucc c.castSucc (Fin.last m)))

private theorem allAssignments_rename {m l} (w z D free x U R c : Fin m) (s : Fin m → Fin l) :
    (allAssignments w z D free x U R c).rename s = allAssignments (s w) (s z) (s D) (s free) (s x) (s U) (s R) (s c) := by
  simp only [allAssignments,Formula.rename,existsEvaluationInputAt_rename,coherent_rename,Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last]

private theorem atAssignment {m} {Γ : Context m} (w z D free x U R c t : Fin m)
    (all : Derives Γ (allAssignments w z D free x U R c)) (valid : Derives Γ (existsEvaluationInputAt w U R c t)) :
    Derives Γ (coherent w z D free x c t) := by
  have use := Derives.allE t all
  exact .impE (of_eq (by simp only [Formula.instantiate,Formula.rename,existsEvaluationInputAt_rename,coherent_rename,
    Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]) use) valid

private theorem child_agrees {m} {Γ : Context m} {H w z d free : Fin m} (D x c t : Fin m)
    (p : HistoryProgram Γ H w z d free) (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H))
    (dx : Derives Γ (.equal d D)) (eqn : Derives Γ (.equal x p.compiled)) (coh : Derives Γ (coherent w z D free x c t)) :
    Derives Γ ((assignmentRootTruth w c (p.output 0) t).iff (reads true w z D free x c t)) := by
  have each (bit : Bool) : Derives Γ ((signed bit (assignmentRootTruth w c (p.output 0) t)).imp (reads bit w z D free x c t)) := by
    let S := signed bit (assignmentRootTruth w c (p.output 0) t)
    apply Derives.impI
    exact read_depth bit w z d D free x c t (add dx S)
      (.impE (add (value_gives_read bit x c t p checked eqn) S) (.hyp (Or.inl rfl)))
  exact agrees _ _ _ (each true) (each false) coh

private def assignedChild {m : Nat} (w z D free x c : Fin m) : Formula (m+2) :=
  reads true w.castSucc.castSucc z.castSucc.castSucc D.castSucc.castSucc free.castSucc.castSucc
    x.castSucc.castSucc c.castSucc.castSucc (Fin.last (m+1))

def existentialReading {m : Nat} (w z D free x c U t index : Fin m) : Formula m :=
  assignmentQuantified false U t index (assignedChild w z D free x c)

open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory in
theorem existential_realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (hM : FirstOrder.Theory.Models M nativeZF) (v : Fin m → M.Carrier .set)
    (w z D free x c U t index : Fin m) :
    let N := SetTheory.Definitional.Project.FirstOrderSemantics.reduct M
    Formula.Realize N.mem v (existentialReading w z D free x c U t index) ↔
      ∃ a g, N.mem a (v U) ∧ SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation hM) (v t) (v index) a g ∧
        Formula.Realize N.mem (Fin.lastCases g (Fin.lastCases a v)) (reads true w.castSucc.castSucc z.castSucc.castSucc
          D.castSucc.castSucc free.castSucc.castSucc x.castSucc.castSucc c.castSucc.castSucc (Fin.last (m+1))) :=
  assignment_exists_realizes hM v U t index (assignedChild w z D free x c)

private theorem existentialReading_rename {m l} (w z D free x c U t index : Fin m) (s : Fin m → Fin l) :
    (existentialReading w z D free x c U t index).rename s =
      existentialReading (s w) (s z) (s D) (s free) (s x) (s c) (s U) (s t) (s index) := by
  change (.ex (.ex ((Formula.mem (Fin.last m).castSucc U.castSucc.castSucc).conj
    ((assignmentUpdate.rename (existsEvalSlots t.castSucc.castSucc index.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))).conj
      (assignedChild w z D free x c)))) : Formula m).rename s = _
  simp only [Formula.rename,assignedChild,rename_comp,existsEvalSlots_comp,reads_rename,Formula.liftRen,Fin.lastCases_castSucc,Fin.lastCases_last]
  rfl

private theorem normalize_index {m} {Γ : Context m} (w child i index parent : Fin m)
    (eqn : Derives Γ (.equal i index)) (run : Derives Γ (existsEvaluation.rename (existsEvalSlots w child i parent))) :
    Derives Γ (existsEvaluation.rename (existsEvalSlots w child index parent)) := by
  let pred := existsEvaluation.rename (existsEvalSlots w.castSucc child.castSucc (Fin.last m) parent.castSucc)
  have atValue (v : Fin m) : pred.instantiate v = existsEvaluation.rename (existsEvalSlots w child v parent) := by
    simp only [pred,Formula.instantiate,rename_comp,existsEvalSlots_comp,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
  exact of_eq (atValue index) (.eqSubst pred eqn (of_eq (atValue i).symm run))

attribute [local irreducible] reads assignmentRootTruth assignmentUpdate existsEvaluationInputAt
set_option maxHeartbeats 900000 in
private theorem binder_body {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {H w z d free : Fin m}
    (D x U R c t index : Fin m) (p : HistoryProgram Γ H w z d free)
    (checked : Derives Γ (donorHistoryChecked donorCheckedEntry H)) (dx : Derives Γ (.equal d D))
    (idCode : Derives Γ (.equal x p.compiled)) (all : Derives Γ (allAssignments w z D free x U R c))
    (valid : Derives Γ (existsEvaluationInputAt w U R c t)) (hi : Derives Γ (.mem index w)) :
    Derives Γ (assignmentBinderBody w c (p.output 0) U t index (assignedChild w z D free x c)) := by
  let up : Fin m → Fin (m+2) := fun j => j.castSucc.castSucc
  let a := (Fin.last m).castSucc
  let g := Fin.last (m+1)
  let member := Formula.mem a (up U)
  let changeAt := assignmentUpdate.rename (existsEvalSlots (up t) (up index) a g)
  let Γ₂ := Context.image Formula.raise (Context.image Formula.raise Γ)
  let Δ := Context.add changeAt (Context.add member Γ₂)
  have move {P : Formula m} (hp : Derives Γ P) : Derives Δ (P.rename up) := by
    have h : Derives Γ₂ (P.raise.raise) := by
      exact Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hp)
    exact of_eq (rename_comp P Fin.castSucc Fin.castSucc) (add (add h member) changeAt)
  have raisedZF := HornBinderRules.zf_many 2 zf
  let zf' := ZFContext.add (ZFContext.add raisedZF member) changeAt
  let q := p.map up move
  have checked' := of_eq (donorHistoryChecked_rename _ _ up) (move checked)
  have valid' := of_eq (existsEvaluationInputAt_rename _ _ _ _ _ up) (move valid)
  have updated := assignment_update_keeps_input zf' (up w) (up U) (up R) (up c) (up t) g (up index) a
    valid' (move hi) (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))
  have bound := of_eq (allAssignments_rename _ _ _ _ _ _ _ _ up) (move all)
  have coh := atAssignment (up w) (up z) (up D) (up free) (up x) (up U) (up R) (up c) g bound updated
  apply Derives.allI
  apply Derives.allI
  apply Derives.impI
  apply Derives.impI
  exact child_agrees (up D) (up x) (up c) g q checked' (move dx) (move idCode) coh

/-- Both readings of an existential are compared at the same internal slot
and at all assignments obtained by updating that slot in this model. -/
theorem existential_read {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (bit : Bool)
    (w z b D free index x root U R c t : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem free w))
    (succ : Derives Γ (successor D b)) (sum : Derives Γ (NaturalAdditionSyntax.sum w free b index))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w x root))
    (valid : Derives Γ (existsEvaluationInputAt w U R c t)) (all : Derives Γ (allAssignments w z D free x U R c))
    (hit : Derives Γ (reads bit w z b free root c t)) :
    Derives Γ (signed bit (existentialReading w z D free x c U t index)) := by
  let goal := signed bit (existentialReading w z D free x c U t index)
  refine with_read zf bit w z b free root c t hit goal ?_
  intro l Δ r H zf₁ p same move checked truth
  have ow := of_eq (omega_rename w r) (move hw)
  have shape := of_eq (SyntaxLogicalSyntax.singleCode_rename _ _ _ _ r) (move head)
  refine p.with_exists zf₁ ow (move hf) checked (r root) (r x) same shape (goal.rename r) ?_
  intro k Ξ s zf₂ lift binder eqn
  let e := s ∘ r
  have transport {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (lift (move h))
  have model := of_eq (existsEvaluationInputAt_rename _ _ _ _ _ e) (transport valid)
  have known := of_eq (donorHistoryChecked_rename _ _ s) (lift checked)
  have next := of_eq (successor_rename D b e) (transport succ)
  have dx := OmegaUniversal.successor_unique (binder.fields 1) (e D) (e b)
    (ZFContext.arithmetic zf₂).base.extensionality binder.depth_step next
  have layout := of_eq (NaturalAdditionSyntax.sum_rename _ _ _ _ e) (transport sum)
  have ix := ZFArithmetic.add_unique zf₂ (e w) (e free) (e b) (binder.fields 3) (e index)
    (of_eq (omega_rename w e) (transport hw)) (transport hb) binder.layout layout
  have slotOK := mem_subst ix binder.index
  have instruction : Derives Ξ (existsEvaluation.rename
    (existsEvalSlots (e w) (binder.child.output 0) (binder.fields 3) (s (p.output 0)))) :=
    .conjR (.conjR (.conjR (.conjR binder.row)))
  have actual := normalize_index _ _ _ _ _ ix instruction
  have child := binder_body zf₂ (e D) (e x) (e U) (e R) (e c) (e t) (e index) binder.child known dx eqn
    (of_eq (allAssignments_rename _ _ _ _ _ _ _ _ e) (transport all)) model slotOK
  have eqv := binding_evaluation_at_assignment zf₂ false (e w) (e U) (e R) (e c) (e t) (e index)
    (binder.child.output 0) (s (p.output 0)) (assignedChild (e w) (e z) (e D) (e free) (e x) (e c))
    model actual child
  have parent := of_eq (by rw [signed_rename,assignmentRootTruth_rename]) (lift truth)
  have out : Derives Ξ (signed bit (existentialReading (e w) (e z) (e D) (e free) (e x) (e c) (e U) (e t) (e index))) :=
    negate_iff bit eqv parent
  exact of_eq (by simp only [goal,signed_rename,existentialReading_rename,e,Function.comp_apply]) out

theorem existential_coherent {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z b D free index x root U R c t : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem free w))
    (succ : Derives Γ (successor D b)) (sum : Derives Γ (NaturalAdditionSyntax.sum w free b index))
    (head : Derives Γ (SyntaxLogicalSyntax.singleCode 10 w x root))
    (valid : Derives Γ (existsEvaluationInputAt w U R c t)) (all : Derives Γ (allAssignments w z D free x U R c)) :
    Derives Γ (coherent w z b free root c t) := by
  apply Derives.impI
  apply Derives.impI
  let yes := reads true w z b free root c t
  let no := reads false w z b free root c t
  let keep {P : Formula m} (hp : Derives Γ P) := add (add hp yes) no
  have step (bit : Bool) := existential_read (ZFContext.add (ZFContext.add zf yes) no) bit w z b D free index x root U R c t
    (keep hw) (keep hb) (keep hf) (keep succ) (keep sum) (keep head) (keep valid) (keep all)
  exact .impE (step false (.hyp (Or.inl rfl))) (step true (.hyp (Or.inr (Or.inl rfl))))

def existentialLaw {m : Nat} (w z b D free index x root U R c t : Fin m) : Sentence :=
  ((omega w).imp ((Formula.mem b w).imp ((Formula.mem free w).imp ((successor D b).imp
    ((NaturalAdditionSyntax.sum w free b index).imp ((SyntaxLogicalSyntax.singleCode 10 w x root).imp
      ((existsEvaluationInputAt w U R c t).imp ((allAssignments w z D free x U R c).imp
        (coherent w z b free root c t))))))))).close

theorem existential_kernel {m} (w z b D free index x root U R c t : Fin m) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence (existentialLaw w z b D free index x root U R c t)) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  iterate 8 apply Derives.impI
  apply existential_coherent (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.add
    (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF m) _) _) _) _) _) _) _) _) w z b D free index x root U R c t
  · exact .hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact .hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact .hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact .hyp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact .hyp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact .hyp (Or.inr (Or.inr (Or.inl rfl)))
  · exact .hyp (Or.inr (Or.inl rfl))
  · exact .hyp (Or.inl rfl)

end PPAC.Migration.CheckerBinder
