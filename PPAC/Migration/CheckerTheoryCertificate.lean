import PPAC.Migration.CheckerTheoryModel

namespace PPAC.Migration.CheckerTheoryModel
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerProgram ForcingSeparationTrace
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- Slots 0–5 are ω, zero, carrier, membership relation, structure code and
one assignment. Slots 6–8 quantify the certificate, axiom and assignment. -/
def modelSentence : Source.Sentence := HornBinderSyntax.existsMany 6
  ((OmegaSyntax.omega 0).conj ((OmegaSyntax.empty 1).conj
    ((existsEvaluationInputAt 0 2 3 4 5).conj (.all (.all (.all
      ((OriginalAxiomCodeTest.table true 0 6 7).imp ((existsEvaluationInputAt 0 2 3 4 8).imp
        (CheckerBinary.reads true 0 1 1 1 7 4 8)))))))))

attribute [local irreducible] OriginalAxiomCodeTest.table CheckerBinary.reads existsEvaluationInputAt Accepts Read

private theorem all_three {α} {E : α → α → Prop} (base : Fin 6 → α) (p : Source.Formula 9)
    (h : ∀ e : Fin 9 → α, (∀ i : Fin 6, e i.castSucc.castSucc.castSucc = base i) → Source.Formula.Realize E e p) :
    Source.Formula.Realize E base (.all (.all (.all p))) := by
  intro x y z
  exact h _ (fun i => by simp only [Fin.lastCases_castSucc])

private theorem exists_six {α} {E : α → α → Prop} (e : Fin 6 → α) (p : Source.Formula 6)
    (h : Source.Formula.Realize E e p) : Source.Formula.Realize E Fin.elim0 (HornBinderSyntax.existsMany 6 p) := by
  refine ⟨e 0,e 1,e 2,e 3,e 4,e 5,?_⟩
  let f : Fin 6 → α := Fin.lastCases (e 5) (Fin.lastCases (e 4) (Fin.lastCases (e 3) (Fin.lastCases (e 2)
    (Fin.lastCases (e 1) (Fin.lastCases (e 0) Fin.elim0)))))
  have agree : f = e := by
    funext i
    have split : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases split with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact (show Source.Formula.Realize E f p from agree.symm ▸ h)

private theorem two_inputs {α m} {E : α → α → Prop} (v : Fin m → α) (p q r : Source.Formula m)
    (h : Source.Formula.Realize E v p → Source.Formula.Realize E v q → Source.Formula.Realize E v r) :
    Source.Formula.Realize E v (p.imp (q.imp r)) := h

private theorem rows_at (base : Fin 6 → (V).Domain)
    (valid : ∀ cert n, Accepts (M := M) (base 0) cert n → ∀ t, (V).IsSetFunctionFromTo I t (base 0) (base 2) →
      Read (M := M) true (base 0) (base 1) (base 1) (base 1) n (base 4) t) :
    Source.Formula.Realize (V).mem base (.all (.all (.all
      ((OriginalAxiomCodeTest.table true 0 6 7).imp ((existsEvaluationInputAt 0 2 3 4 8).imp
        (CheckerBinary.reads true 0 1 1 1 7 4 8)))))) := by
  apply all_three base
  intro e keep
  apply two_inputs e
  intro row input
  have w0 : e 0 = base 0 := keep 0
  have z1 : e 1 = base 1 := keep 1
  have Q2 : e 2 = base 2 := keep 2
  have c4 : e 4 = base 4 := keep 4
  have hr := (accepts_at (M := M) e 0 6 7).mp row
  have fn := ((exists_evaluation_input_at_realizes hM 0 2 3 4 8 e).mp input).2
  apply (read_at (M := M) e true 0 1 1 1 7 4 8).mpr
  simp only [w0,Q2] at hr fn
  simpa only [w0,z1,c4] using (show Read (M := M) true (base 0) (base 1) (base 1) (base 1) (e 7) (base 4) (e 8) from
    valid (e 6) (e 7) hr (e 8) fn)

theorem kernel : FirstOrder.Derives nativeZF [] (.imp (InternalConsistency.nativeCon false) (Translation.sentence modelSentence)) := by
  apply ModelTransfer.derives
  intro M hM consistent
  let ambient := Project.FirstOrderSemantics.reduct M
  obtain ⟨w,ow⟩ := ConstructibleParameters.omega_exists hM
  obtain ⟨z,_,ez⟩ := ConstructibleParameters.numeral_exists hM 0 ow
  let v : Fin 2 → ambient.Domain := Fin.cases w (fun _ => z)
  have input : Source.Formula.Realize ambient.mem v (InternalConsistency.con false) := by
    rw [← InternalConsistency.con_rename (m := 0) false (Fin.elim0 : Fin 0 → Fin 2), DefinableMinimaChoice.realize_rename]
    have hs := (Translation.realizes_sentence M _).mp consistent
    change Source.Formula.Realize ambient.mem (fun i : Fin 0 => v i.elim0) _
    rw [show (fun i : Fin 0 => v i.elim0) = Fin.elim0 from funext (fun i => i.elim0)]
    exact hs
  obtain ⟨Q,B,c,t₀,mdl,assigned,rows⟩ := from_con hM v input ow ez
  let base : Fin 6 → ambient.Domain := w ::: z ::: Q ::: B ::: c ::: t₀ ::: Fin.elim0
  have omega := (ConstructibleParameters.omega_at ambient.mem base 0).mpr ow
  have empty : Source.Formula.Realize ambient.mem base (OmegaSyntax.empty 1) :=
    (ConstructibleParameters.numeral_at ambient.mem base 0 1).mpr ez
  have assigned₀ := (exists_evaluation_input_at_realizes hM 0 2 3 4 5 base).mpr ⟨mdl,assigned⟩
  have all := rows_at hM base rows
  apply (Translation.realizes_sentence M modelSentence).mpr
  apply exists_six base
  exact ⟨omega,empty,assigned₀,all⟩

end PPAC.Migration.CheckerTheoryModel
