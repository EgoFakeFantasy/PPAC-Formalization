import PPAC.Migration.HenkinConditions

namespace PPAC.Migration.HenkinSchedule
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open HornBinderSyntax (old slot existsMany)
set_option maxRecDepth 16384

/-- Tick i decodes to (padding, (origin stage, formula)). All three
fields are internal numbers, including the lower bound on the next visit. -/
def event {m} (w bound stage q key i : Fin m) : Formula m :=
  (binaryCode 0 w stage q key).conj (binaryCode 0 w bound key i)

theorem move_event {m l} (w bound stage q key i : Fin m) (r : Fin m → Fin l) :
    (event w bound stage q key i).rename r = event (r w) (r bound) (r stage) (r q) (r key) (r i) := by
  simp only [event,Formula.rename,binaryCode_rename]

def visit {m} (w bound stage q : Fin m) := existsMany 2
  ((event (old 2 w) (old 2 bound) (old 2 stage) (old 2 q) (slot 2 0) (slot 2 1)).conj
    ((Formula.mem (slot 2 1) (old 2 w)).conj (.mem (old 2 bound) (slot 2 1))))

private theorem move_visit {m l} (w bound stage q : Fin m) (r : Fin m → Fin l) :
    (visit w bound stage q).rename r = visit (r w) (r bound) (r stage) (r q) := by
  simp only [visit,HornBinderSyntax.existsMany_rename,Formula.rename,move_event,HornBinderSyntax.lift_old,HornBinderSyntax.lift_slot]

private theorem pair {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w x y : Fin m)
    (ow : Derives Γ (omega w)) (hx : Derives Γ (.mem x w)) (hy : Derives Γ (.mem y w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (p : Fin l), ZFContext.Evidence Δ →
      (∀ {s}, Derives Γ s → Derives Δ (s.rename r)) → Derives Δ (.mem p (r w)) →
      Derives Δ (binaryCode 0 (r w) (r x) (r y) p) → Derives Δ (out.rename r)) : Derives Γ out := by
  have ex := SyntaxConstructors.exists_constructor zf 2 (SyntaxLogicalSyntax.binaryTag 0) w
    (SyntaxAtomSyntax.two x y) ow (.conjI hx (.conjI hy (.eqRefl w)))
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r a =>
    (Formula.mem (a 0) (r w)).conj (binaryCode 0 (r w) (r x) (r y) (a 0))) ex out ?_
  intro l Δ r a e lift row
  exact use r (a 0) e lift (.conjL row) (.conjR row)

theorem cofinal {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w bound stage q : Fin m)
    (ow : Derives Γ (omega w)) (hb : Derives Γ (.mem bound w)) (hs : Derives Γ (.mem stage w))
    (hq : Derives Γ (.mem q w)) : Derives Γ (visit w bound stage q) := by
  refine pair zf w stage q ow hs hq _ ?_
  intro l Δ r key zf₁ lift hk inner
  rw [move_visit]
  have ow₁ := of_eq (omega_rename _ r) (lift ow)
  refine pair zf₁ (r w) (r bound) key ow₁ (lift hb) hk _ ?_
  intro n Θ s i zf₂ move hi outer
  rw [move_visit]
  have less := Derives.conjL (SyntaxLogicalFields.binary_bounds zf₂ 0 _ _ _ _ (of_eq (omega_rename _ s) (move ow₁)) outer)
  let v : Fin 2 → Fin n := Fin.cases (s key) (fun _ => i)
  apply HornBinderRules.intro_many 2 _ v
  simp only [Formula.rename,move_event,HornBinderSyntax.assign_old,HornBinderSyntax.assign_slot]
  exact .conjI (.conjI (of_eq (binaryCode_rename _ _ _ _ _ s) (move inner)) outer) (.conjI hi less)

def sentence : Sentence := ((omega (0 : Fin 4)).imp ((Formula.mem 1 0).imp
  ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp (visit 0 1 2 3))))).close

theorem kernel_certificate : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (Translation.sentence sentence) := by
  apply ZFReplay.replay
  apply TheoryTransport.sentence
  apply close_derives
  repeat apply Derives.impI
  apply cofinal (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3
  all_goals apply Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

end PPAC.Migration.HenkinSchedule
