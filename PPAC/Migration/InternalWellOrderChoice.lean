/- Internal order-cover transport, reusing the completed L stage-bound route.
The existing Project.isSetCodedWellOrder quantifies over internal subsets.
Source syntax comes from the existing ProjectDecode compiler. The argument
uses no externally well-founded relation or external ordinal recursion.
The actual L stage construction is still a separate obligation. -/
import PPAC.Migration.KuratowskiZF
import YesMetaZFC.SetTheory.Ord.OrderType
import PPAC.Migration.ProjectDecode

namespace PPAC.Migration.InternalWellOrderChoice
ppac_model M in_universe u
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def graph : Source.Formula 3 := Source.SetLanguage.edge 0 1 2

theorem least_graph (hM : FirstOrder.Theory.Models M nativeZF) (r x y : M.Carrier .set) :
    Source.Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (Source.SetLanguage.args3 r x y)
      (DefinableMinimaChoice.least graph) ↔
    (Project.FirstOrderSemantics.reduct M).mem y x ∧ ∀ z,
      (Project.FirstOrderSemantics.reduct M).mem z x →
        ¬ (Project.FirstOrderSemantics.reduct M).PairMember (KuratowskiZF.interpretation hM) z y r := by
  simp only [DefinableMinimaChoice.least, Source.Formula.Realize,
    DefinableMinimaChoice.realize_rename]
  have he (z : M.Carrier .set) :
      (fun i => Fin.lastCases z (Source.SetLanguage.args3 r x y)
        (Source.SetLanguage.args3 0 3 2 i)) = Source.SetLanguage.args3 r z y := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k =>
      Fin.cases ?_ (fun l => Fin.elim0 l) k) j) i <;> rfl
  simp only [he, graph, KuratowskiZF.source_edge]
  rfl

theorem unique_minimum (hM : FirstOrder.Theory.Models M nativeZF)
    {r a x : M.Carrier .set}
    (hwo : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) r a)
    (hx : (Project.FirstOrderSemantics.reduct M).MemberSubset x a)
    (hne : ∃ y, (Project.FirstOrderSemantics.reduct M).mem y x) :
    ∃ y, Source.Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
        (Source.SetLanguage.args3 r x y) (DefinableMinimaChoice.least graph) ∧
      ∀ z, Source.Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
        (Source.SetLanguage.args3 r x z) (DefinableMinimaChoice.least graph) → z = y := by
  obtain ⟨y, hy, hleast⟩ := hwo.least x hx hne
  have hmin : ∀ z, (Project.FirstOrderSemantics.reduct M).mem z x →
      ¬ (Project.FirstOrderSemantics.reduct M).PairMember (KuratowskiZF.interpretation hM) z y r := by
    intro z hz hzy
    rcases hleast z hz with heq | hyz
    · have hEq := (ModelTransfer.extensionality hM).eq_of_same_members y z heq
      subst z
      exact hwo.linear.2.1.1 y (hx y hy) hzy
    · exact hwo.linear.2.1.1 y (hx y hy)
        (hwo.linear.2.1.2 y (hx y hy) z (hx z hz) y (hx y hy) hyz hzy)
  refine ⟨y, (least_graph hM r x y).mpr ⟨hy, hmin⟩, ?_⟩
  intro z hz
  have hzm := (least_graph hM r x z).mp hz
  rcases hleast z hzm.1 with heq | hyz
  · exact ((ModelTransfer.extensionality hM).eq_of_same_members y z heq).symm
  · exact False.elim (hzm.2 y hy hyz)

end PPAC.Migration.InternalWellOrderChoice
