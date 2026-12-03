/- Pinned ProbeMargins.Path.exists_letter_interval on the actual floor,
target, exit and cost graphs. The old source uniform-margin input is retained;
the new interval inequalities and all outside-cost bounds are constructed. -/
import PPAC.Migration.ConstructionProbeIntervals

namespace PPAC.Migration.ConstructionProbeLetterIntervals
ppac_model M in_universe u
open ConstructionProbeIntervals
open ConstructionRealCuts
open ConstructionCutAddition (SumCut)
open ConstructionBaseMonoid (Divides)
open ConstructionProbeAlphabet (InCone ExitGraph)
open ForcingDiagramOrder (Product)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
set_option maxRecDepth 8192

/-- The source uniformly missed-cost bound, in the accepted additive form. -/
def MissedBound (D mul cost x y bound : M.Carrier .set) : Prop := ∀ d cd,
  (Project.FirstOrderSemantics.reduct M).mem d D → PureKuratowski.PairMember M d cd cost →
    Divides D mul d y → ¬ Divides D mul d x → Subset cd bound

def UniformAt (hM : FirstOrder.Theory.Models M nativeZF) (w Q D mul cost x y hx hy : M.Carrier .set) : Prop :=
  ∃ c tc, Cut hM w Q c ∧ SumCut hM w Q hx c tc ∧ Strict tc hy ∧ MissedBound D mul cost x y c

def UniformMargins (hM : FirstOrder.Theory.Models M nativeZF) (w Q D mul H C : M.Carrier .set) : Prop :=
  ∀ x y hx hy, PureKuratowski.PairMember M x hx H → PureKuratowski.PairMember M y hy H →
    Divides D mul x y → ¬ Divides D mul y x → UniformAt hM w Q D mul C x y hx hy

def OutsideBound (D mul S A cost s exit bound : M.Carrier .set) : Prop := ∀ d cd,
  (Project.FirstOrderSemantics.reduct M).mem d D → PureKuratowski.PairMember M d cd cost →
    Divides D mul d exit → ¬ InCone S A d s → Subset cd bound

/-- Target is strictly below its actual exit, using the original left-cancel
and conical contracts and the same nonunit step parameter. -/
theorem target_strict_exit {D mul e d t exit : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hConical : Conical D mul e)
    (hd : (Project.FirstOrderSemantics.reduct M).mem d D) (hne : d ≠ e)
    (ht : (Project.FirstOrderSemantics.reduct M).mem t D) (hExit : Product mul t d exit) :
    Divides D mul t exit ∧ ¬ Divides D mul exit t := by
  refine ⟨⟨d,hd,hExit⟩,?_⟩
  rintro ⟨k,hk,hBack⟩
  obtain ⟨dk,hdk,hProduct⟩ := (hm.2.1 d hd).1 k hk
  have hTdk := (hm.2.2 t d k exit dk t ht hd hk hExit hProduct).mp hBack
  have hUnit := ((hm.1.2 t ht t).2).mpr rfl
  have he := (hm.2.1 t ht).2.2 dk e t hdk hm.1.1 hTdk hUnit
  exact hne (hConical d k hd hk (he ▸ hProduct)).1

end PPAC.Migration.ConstructionProbeLetterIntervals
