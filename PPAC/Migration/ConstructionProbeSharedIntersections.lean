/- Pinned ProbePresentations.Word.simulated_old_intersection.
The two uses of Conservative.comp are expanded through existing common and
intersection fields. The same original base join is used in both extensions. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeConservativeSyntax

namespace PPAC.Migration.ConstructionProbeSharedIntersections
ppac_model M in_universe u
open ConstructionProbeConservative (Conservative)
open ConstructionProbeCones (JoinProperty joinProperty joinProperty_freeClosed joinProperty_semantics)
open ConstructionBaseMonoid (Divides Joins)
set_option maxRecDepth 8192

/-- The cone-join formulation of the source HasConditionalJoins premise. -/
def ConditionalJoins (D mul : M.Carrier .set) : Prop := ∀ x y m,
  (Project.FirstOrderSemantics.reduct M).mem x D → (Project.FirstOrderSemantics.reduct M).mem y D →
  (Project.FirstOrderSemantics.reduct M).mem m D → Divides D mul x m → Divides D mul y m →
    ∃ j, (Project.FirstOrderSemantics.reduct M).mem j D ∧ JoinProperty D mul x y j

theorem conditionalJoins_of_joins {D mul : M.Carrier .set} (h : Joins D mul) : ConditionalJoins D mul :=
  fun x y _ hx hy _ _ _ => h x y hx hy

def SharedIntersections (D W WN G GN f H HN : M.Carrier .set) : Prop :=
  ∀ x y fx fy ox oy Ox Oy q,
    PureKuratowski.PairMember M x fx f → PureKuratowski.PairMember M y fy f →
    PureKuratowski.PairMember M x ox H → PureKuratowski.PairMember M y oy H →
    PureKuratowski.PairMember M fx Ox HN → PureKuratowski.PairMember M fy Oy HN →
    (Project.FirstOrderSemantics.reduct M).mem q WN → Divides WN GN Ox q → Divides WN GN Oy q →
      ∃ j fj oj Oj, (Project.FirstOrderSemantics.reduct M).mem j D ∧
        PureKuratowski.PairMember M j fj f ∧ PureKuratowski.PairMember M j oj H ∧
        PureKuratowski.PairMember M fj Oj HN ∧ JoinProperty W G ox oy oj ∧ JoinProperty WN GN Ox Oy Oj

theorem shared_intersections {D N W WN mul mulN G GN f H HN : M.Carrier .set}
    (hJ : ConditionalJoins D mul) (hf : Conservative D N mul mulN f)
    (hA : Conservative D W mul G H) (hC : Conservative N WN mulN GN HN) :
    SharedIntersections D W WN G GN f H HN := by
  intro x y fx fy ox oy Ox Oy q hfx hfy hox hoy hOx hOy hq hxq hyq
  have hx := ForcingConditionGraphs.function_input hf.1.1.1 hfx
  have hy := ForcingConditionGraphs.function_input hf.1.1.1 hfy
  obtain ⟨m,hm,hxm,hym⟩ := hf.2.2.2 x y fx fy hfx hfy
    (hC.2.2.2 fx fy Ox Oy hOx hOy ⟨q,hq,hxq,hyq⟩)
  obtain ⟨j,hj,hJoin⟩ := hJ x y m hx hy hm hxm hym
  obtain ⟨fj,hfj,_⟩ := hf.1.1.1.2 j hj
  obtain ⟨oj,hoj,_⟩ := hA.1.1.1.2 j hj
  obtain ⟨Oj,hOj,_⟩ := hC.1.1.1.2 fj (hf.1.1.2 j fj hfj)
  exact ⟨j,fj,oj,Oj,hj,hfj,hoj,hOj,hA.2.2.1 x y j ox oy oj hox hoy hoj hJoin,
    hC.2.2.1 fx fy fj Ox Oy Oj hOx hOy hOj (hf.2.2.1 x y j fx fy fj hfx hfy hfj hJoin)⟩

def conditionalJoins {m : Nat} (D mul : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.imp (.mem (.bound 2) (.bound D.succ.succ.succ)) (.imp (.mem (.bound 1)
  (.bound D.succ.succ.succ)) (.imp (.mem (.bound 0) (.bound D.succ.succ.succ)) (.imp (ProjectSyntax.encode id
  (ConstructionBaseMonoid.divides D.succ.succ.succ mul.succ.succ.succ 2 0)) (.imp (ProjectSyntax.encode id
  (ConstructionBaseMonoid.divides D.succ.succ.succ mul.succ.succ.succ 1 0)) (.existsE (.conj (.mem (.bound 0)
  (.bound D.succ.succ.succ.succ)) (joinProperty D.succ.succ.succ.succ mul.succ.succ.succ.succ 3 2 0)))))))))))

interpret_project_formula conditionalJoins {m} (D mul) ↔ ConditionalJoins
  closed_with [ProjectSyntax.freeClosed, joinProperty_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ConstructionBaseMonoid.divides_semantics (M := M), joinProperty_semantics hM]

end PPAC.Migration.ConstructionProbeSharedIntersections
