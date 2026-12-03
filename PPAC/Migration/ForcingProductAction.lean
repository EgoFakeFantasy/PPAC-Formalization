/- Pinned ProductForcing.permute and permuteOrderIso: simultaneous exact
transport of the Cohen and diagram coordinates. Component carriers/actions
are supplied by their already constructed internal graphs. -/
import PPAC.Migration.ForcingCohenActionLaws
import PPAC.Migration.ForcingDiagramOrder

namespace PPAC.Migration.ForcingProductAction
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingConditionGraphs
open ForcingCohenCoordinates (Cartesian cartesian cartesian_semantics)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def Tensor (a b z t : M.Carrier .set) : Prop :=
  ∃ x y u v, PureKuratowski.Code M z x y ∧ PureKuratowski.PairMember M x u a ∧
    PureKuratowski.PairMember M y v b ∧ PureKuratowski.Code M t u v

def tensor {m : Nat} (a b z t : Fin m) : Formula m :=
  let up : Fin m → Fin (m+4) := fun i => i.castSucc.castSucc.castSucc.castSucc
  let x := (Fin.last m).castSucc.castSucc.castSucc
  let y := (Fin.last (m+1)).castSucc.castSucc
  let u := (Fin.last (m+2)).castSucc
  let v := Fin.last (m+3)
  .ex (.ex (.ex (.ex ((PairSyntax.ordered (up z) x y).conj
    ((Source.SetLanguage.edge (up a) x u).conj
      ((Source.SetLanguage.edge (up b) y v).conj (PairSyntax.ordered (up t) u v)))))))

theorem tensor_semantics {m : Nat} (env : Fin m → M.Carrier .set) (a b z t : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env (tensor a b z t) ↔
      Tensor (env a) (env b) (env z) (env t) := by
  simp only [tensor, Tensor, Formula.Realize, KuratowskiZF.source_code, KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

def Graph (P a b r : M.Carrier .set) : Prop :=
  ∀ z t, PureKuratowski.PairMember M z t r ↔
    (Definitional.Project.FirstOrderSemantics.reduct M).mem z P ∧ Tensor a b z t

def graph {m : Nat} (P a b r : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge r.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    ((Formula.mem (Fin.last m).castSucc P.castSucc.castSucc).conj
      (tensor a.castSucc.castSucc b.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))))))

theorem graph_semantics {m : Nat} (env : Fin m → M.Carrier .set) (P a b r : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env (graph P a b r) ↔
      Graph (env P) (env a) (env b) (env r) := by
  simp only [graph, Graph, Source.Formula.iff, Formula.Realize, KuratowskiZF.source_edge,
    tensor_semantics (M := M), Fin.lastCases_last, Fin.lastCases_castSucc]
  exact ⟨fun h z t => ⟨(h z t).1, (h z t).2⟩, fun h z t => ⟨(h z t).mp, (h z t).mpr⟩⟩

theorem tensor_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {X Y a b z t s : M.Carrier .set} (ha : Endomap X a) (hb : Endomap Y b)
    (ht : Tensor a b z t) (hs : Tensor a b z s) : t = s := by
  obtain ⟨x, y, u, v, hz, hxu, hyv, ht⟩ := ht
  obtain ⟨x', y', u', v', hz', hxu', hyv', hs⟩ := hs
  obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective hz hz'
  have hu := function_unique ha.1 hxu hxu'
  have hv := function_unique hb.1 hyv hyv'
  exact KuratowskiZF.code_unique hM ht (hu ▸ hv ▸ hs)

theorem exists_action (hM : FirstOrder.Theory.Models M nativeZF)
    {X Y P a b : M.Carrier .set} (hP : Cartesian X Y P)
    (ha : Permutation X a) (hb : Permutation Y b) : ∃ r, Permutation P r ∧ Graph P a b r := by
  let params := Source.SetLanguage.args2 a b
  let query := tensor (0 : Fin 2).castSucc.castSucc (1 : Fin 2).castSucc.castSucc
    (Fin.last 2).castSucc (Fin.last 3)
  let env : SetTheory.Env (Definitional.Project.FirstOrderSemantics.reduct M) 2 :=
    { bound := fun j => params j.rev, free := fun _ => P }
  have hRel : ∀ z t, (ProjectSyntax.binary query).denote env z t ↔ Tensor a b z t := by
    intro z t
    rw [ForcingMapConditions.binary_semantics hM query params P z t]
    simp only [ForcingMapConditions.MapRel, query, tensor_semantics (M := M), params,
      Fin.lastCases_last, Fin.lastCases_castSucc]
    rfl
  obtain ⟨r, hr, he⟩ := SetTheory.ZF.exists_setFunctionFromTo_of_denote
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) (ProjectSyntax.binary query) env
    (source := P) (target := P)
    (fun z hz => by
      obtain ⟨x, hx, y, hy, hz⟩ := (hP z).mp hz
      obtain ⟨u, hxu, _⟩ := ha.1.1.2 x hx
      obtain ⟨v, hyv, _⟩ := hb.1.1.2 y hy
      obtain ⟨t, ht⟩ := KuratowskiZF.exists_code hM u v
      exact ⟨t, (hRel z t).mpr ⟨x, y, u, v, hz, hxu, hyv, ht⟩⟩)
    (fun z _ t s ht hs => tensor_unique hM ha.1 hb.1 ((hRel z t).mp ht) ((hRel z s).mp hs))
    (fun z t _ ht => by
      obtain ⟨x, y, u, v, _, hxu, hyv, ht⟩ := (hRel z t).mp ht
      exact (hP t).mpr ⟨u, ha.1.2 x u hxu, v, hb.1.2 y v hyv, ht⟩)
  have hg : Graph P a b r := fun z t => (he z t).trans (and_congr Iff.rfl (hRel z t))
  refine ⟨r, ⟨(native_endomap hM P r).mpr hr, ?_, ?_⟩, hg⟩
  · intro z t s hzs hts
    obtain ⟨_, x, y, u, v, hz, hxu, hyv, hs⟩ := (hg z s).mp hzs
    obtain ⟨_, x', y', u', v', ht, hxu', hyv', hs'⟩ := (hg t s).mp hts
    obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective hs hs'
    have hx := ha.2.1 x x' u hxu hxu'
    have hy := hb.2.1 y y' v hyv hyv'
    exact KuratowskiZF.code_unique hM hz (hx ▸ hy ▸ ht)
  · intro t ht
    obtain ⟨u, hu, v, hv, ht⟩ := (hP t).mp ht
    obtain ⟨x, hx, hxu⟩ := ha.2.2 u hu
    obtain ⟨y, hy, hyv⟩ := hb.2.2 v hv
    obtain ⟨z, hz⟩ := KuratowskiZF.exists_code hM x y
    have hzP := (hP z).mpr ⟨x, hx, y, hy, hz⟩
    exact ⟨z, hzP, (hg z t).mpr ⟨hzP, x, y, u, v, hz, hxu, hyv, ht⟩⟩

theorem graph_identity (hM : FirstOrder.Theory.Models M nativeZF)
    {X Y P a b r : M.Carrier .set} (hr : Endomap P r)
    (ha : IdentityGraph X a) (hb : IdentityGraph Y b) (hg : Graph P a b r) : IdentityGraph P r := by
  have hfix : ∀ z t, PureKuratowski.PairMember M z t r → z = t := by
    intro z t hzt
    obtain ⟨_, x, y, u, v, hz, hxu, hyv, ht⟩ := (hg z t).mp hzt
    have hx := ((ha x u).mp hxu).2
    have hy := ((hb y v).mp hyv).2
    exact KuratowskiZF.code_unique hM hz (hx ▸ hy ▸ ht)
  intro z t
  constructor
  · intro hzt
    exact ⟨function_input hr.1 hzt, hfix z t hzt⟩
  · rintro ⟨hz, rfl⟩
    obtain ⟨t, hzt, _⟩ := hr.1.2 z hz
    exact (hfix z t hzt).symm ▸ hzt

theorem graph_multiplication (hM : FirstOrder.Theory.Models M nativeZF)
    {X Y P a1 a2 a3 b1 b2 b3 r1 r2 r3 : M.Carrier .set}
    (ha2 : Endomap X a2) (hb2 : Endomap Y b2) (hr2 : Endomap P r2)
    (ha : CompositionGraph X a1 a2 a3) (hb : CompositionGraph Y b1 b2 b3)
    (hg1 : Graph P a1 b1 r1) (hg2 : Graph P a2 b2 r2) (hg3 : Graph P a3 b3 r3) :
    CompositionGraph P r1 r2 r3 := by
  intro z t
  constructor
  · intro hzt
    obtain ⟨hzP, x, y, u, v, hz, hxu, hyv, ht⟩ := (hg3 z t).mp hzt
    obtain ⟨_, p, hxp, hpu⟩ := (ha x u).mp hxu
    obtain ⟨_, q, hyq, hqv⟩ := (hb y v).mp hyv
    obtain ⟨w, hw⟩ := KuratowskiZF.exists_code hM p q
    have hzw := (hg2 z w).mpr ⟨hzP, x, y, p, q, hz, hxp, hyq, hw⟩
    exact ⟨hzP, w, hzw, (hg1 w t).mpr ⟨hr2.2 z w hzw, p, q, u, v, hw, hpu, hqv, ht⟩⟩
  · rintro ⟨hzP, w, hzw, hwt⟩
    obtain ⟨_, x, y, p, q, hz, hxp, hyq, hw⟩ := (hg2 z w).mp hzw
    obtain ⟨_, p', q', u, v, hw', hpu, hqv, ht⟩ := (hg1 w t).mp hwt
    have hpq := PureKuratowski.code_injective hw hw'
    exact (hg3 z t).mpr ⟨hzP, x, y, u, v, hz,
      (ha x u).mpr ⟨function_input ha2.1 hxp, p, hxp, hpq.1.symm ▸ hpu⟩,
      (hb y v).mpr ⟨function_input hb2.1 hyq, q, hyq, hpq.2.symm ▸ hqv⟩, ht⟩

/-- Literal product order: reverse inclusion on Cohen graphs and source Diagram.le. -/
def Le (D mul z t : M.Carrier .set) : Prop :=
  ∃ p r q s, PureKuratowski.Code M z p r ∧ PureKuratowski.Code M t q s ∧
    (∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x q →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem x p) ∧ ForcingDiagramOrder.Le D mul r s

def le {m : Nat} (D mul z t : Fin m) : Formula m :=
  let up : Fin m → Fin (m+4) := fun i => i.castSucc.castSucc.castSucc.castSucc
  let p := (Fin.last m).castSucc.castSucc.castSucc
  let r := (Fin.last (m+1)).castSucc.castSucc
  let q := (Fin.last (m+2)).castSucc
  let s := Fin.last (m+3)
  .ex (.ex (.ex (.ex ((PairSyntax.ordered (up z) p r).conj
    ((PairSyntax.ordered (up t) q s).conj
      ((Source.SetLanguage.subset q p).conj (ForcingDiagramOrder.le (up D) (up mul) r s)))))))

theorem le_semantics {m : Nat} (env : Fin m → M.Carrier .set) (D mul z t : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env (le D mul z t) ↔
      Le (env D) (env mul) (env z) (env t) := by
  simp only [le, Le, Formula.Realize, KuratowskiZF.source_code,
    ForcingLabelPermutations.subset_semantics (M := M), ForcingDiagramOrder.le_semantics (M := M),
    Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

theorem le_codes {D mul z t p r q s : M.Carrier .set}
    (hz : PureKuratowski.Code M z p r) (ht : PureKuratowski.Code M t q s) :
    Le D mul z t ↔ (∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x q →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem x p) ∧ ForcingDiagramOrder.Le D mul r s := by
  constructor
  · rintro ⟨p', r', q', s', hz', ht', hsub, hle⟩
    obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective hz hz'
    obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective ht ht'
    exact ⟨hsub, hle⟩
  · rintro ⟨hsub, hle⟩
    exact ⟨p, r, q, s, hz, ht, hsub, hle⟩

def OrderPreserving (D mul r : M.Carrier .set) : Prop :=
  ∀ z t Z T, PureKuratowski.PairMember M z Z r → PureKuratowski.PairMember M t T r →
    (Le D mul z t ↔ Le D mul Z T)

theorem graph_order {D mul P a b r : M.Carrier .set}
    (ha : ForcingCohenOrderAction.OrderPreserving a)
    (hb : ForcingDiagramOrder.OrderPreserving D mul b) (hg : Graph P a b r) : OrderPreserving D mul r := by
  intro z t Z T hz ht
  obtain ⟨_, p, q, p', q', hz, hpp, hqq, hZ⟩ := (hg z Z).mp hz
  obtain ⟨_, s, v, s', v', ht, hss, hvv, hT⟩ := (hg t T).mp ht
  rw [le_codes hz ht, le_codes hZ hT]
  exact and_congr (ha p s p' s' hpp hss).symm (hb q v q' v' hqq hvv)

end PPAC.Migration.ForcingProductAction
