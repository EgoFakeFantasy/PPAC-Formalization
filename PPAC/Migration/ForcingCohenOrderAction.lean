/- Pinned CohenForcing.Condition.permuteOrderIso on the entire internal
condition carrier. Its inverse is constructed from the inverse coordinate
permutation. Reverse-inclusion equivalence is inherited from exact images. -/
import PPAC.Migration.ForcingCohenConditions

namespace PPAC.Migration.ForcingCohenOrderAction
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingConditionGraphs
open ForcingStabilizerTransport (Image image)
open ForcingCohenConditions (Carrier carrier Condition)
open ForcingCohenCoordinates (Cartesian cartesian Graph graph)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

theorem image_unique (hM : FirstOrder.Theory.Models M nativeZF) {g p q r : M.Carrier .set}
    (hq : Image g p q) (hr : Image g p r) : q = r :=
  (ModelTransfer.extensionality hM).eq_of_same_members q r (fun z => (hq z).trans (hr z).symm)

theorem reverse_image {S g inv p q : M.Carrier .set} (hg : Permutation S g) (hi : InverseGraph g inv)
    (hp : ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z p →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem z S) (him : Image g p q) : Image inv q p := by
  intro z
  constructor
  · intro hz
    obtain ⟨y, hzy, _⟩ := hg.1.1.2 z (hp z hz)
    exact ⟨y, (him y).mpr ⟨z, hz, hzy⟩, (hi z y).mp hzy⟩
  · rintro ⟨y, hy, hyz⟩
    obtain ⟨x, hx, hxy⟩ := (him y).mp hy
    exact hg.2.1 x z y hxy ((hi z y).mpr hyz) ▸ hx

def ActionGraph (X g a : M.Carrier .set) : Prop :=
  ∀ p q, PureKuratowski.PairMember M p q a ↔
    (Definitional.Project.FirstOrderSemantics.reduct M).mem p X ∧
    (Definitional.Project.FirstOrderSemantics.reduct M).mem q X ∧ Image g p q

def actionGraph {m : Nat} (X g a : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge a.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    ((Formula.mem (Fin.last m).castSucc X.castSucc.castSucc).conj
      ((Formula.mem (Fin.last (m+1)) X.castSucc.castSucc).conj
        (image g.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))))))

theorem actionGraph_semantics {m : Nat} (env : Fin m → M.Carrier .set) (X g a : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem env (actionGraph X g a) ↔
      ActionGraph (env X) (env g) (env a) := by
  simp only [actionGraph, ActionGraph, Source.Formula.iff, Formula.Realize, KuratowskiZF.source_edge,
    ForcingStabilizerTransport.image_semantics (M := M), Fin.lastCases_last, Fin.lastCases_castSucc]
  exact ⟨fun h p q => ⟨(h p q).1, (h p q).2⟩, fun h p q => ⟨(h p q).mp, (h p q).mpr⟩⟩

theorem exists_action (hM : FirstOrder.Theory.Models M nativeZF) {C B S w X f g : M.Carrier .set}
    (hS : Cartesian C B S) (hX : Carrier S w X) (hf : Permutation C f) (hg : Permutation S g)
    (hgraph : Graph S f g) : ∃ a, Permutation X a ∧ ActionGraph X g a := by
  let params := Source.SetLanguage.args2 X g
  let query := (Formula.mem (Fin.last 3) (0 : Fin 2).castSucc.castSucc).conj
    (image (1 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3))
  let env : SetTheory.Env (Definitional.Project.FirstOrderSemantics.reduct M) 2 :=
    { bound := fun j => params j.rev, free := fun _ => X }
  have hRel : ∀ p q, (ProjectSyntax.binary query).denote env p q ↔
      (Definitional.Project.FirstOrderSemantics.reduct M).mem q X ∧ Image g p q := by
    intro p q
    rw [ForcingMapConditions.binary_semantics hM query params X p q]
    simp only [ForcingMapConditions.MapRel, query, Formula.Realize, ForcingStabilizerTransport.image_semantics (M := M),
      params, Fin.lastCases_last, Fin.lastCases_castSucc]
    rfl
  obtain ⟨a, ha, he⟩ := SetTheory.ZF.exists_setFunctionFromTo_of_denote
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) (ProjectSyntax.binary query) env
    (source := X) (target := X)
    (fun p hp => by
      obtain ⟨q, him, hq⟩ := ForcingCohenConditions.exists_permute hM hf hg hgraph ((hX p).mp hp)
      exact ⟨q, (hRel p q).mpr ⟨(hX q).mpr hq, him⟩⟩)
    (fun p _ q r hq hr => image_unique hM ((hRel p q).mp hq).2 ((hRel p r).mp hr).2)
    (fun p q _ hq => ((hRel p q).mp hq).1)
  have hga : ActionGraph X g a := fun p q => (he p q).trans (and_congr Iff.rfl (hRel p q))
  refine ⟨a, ⟨(native_endomap hM X a).mpr ha, ?_, ?_⟩, hga⟩
  · intro p q r hpr hqr
    obtain ⟨hp, _, hpr⟩ := (hga p r).mp hpr
    obtain ⟨hq, _, hqr⟩ := (hga q r).mp hqr
    have hpq := (ForcingCohenConditions.image_subset_iff hg ((hX p).mp hp).1 hpr hqr).mp (fun _ h => h)
    have hqp := (ForcingCohenConditions.image_subset_iff hg ((hX q).mp hq).1 hqr hpr).mp (fun _ h => h)
    exact (ModelTransfer.extensionality hM).eq_of_same_members p q (fun z => ⟨hpq z, hqp z⟩)
  · intro q hq
    obtain ⟨fi, hfi, hf_inv⟩ := exists_inverse hM hf
    obtain ⟨gi, hgi, hgiGraph⟩ := ForcingCohenCoordinates.exists_lift hM hS hfi
    have hgi_inv := ForcingCohenCoordinates.inverse_graph hg.1 hgi.1 hf_inv hgraph hgiGraph
    obtain ⟨p, him, hp⟩ := ForcingCohenConditions.exists_permute hM hfi hgi hgiGraph ((hX q).mp hq)
    have hback := reverse_image hgi (fun x y => (hgi_inv y x).symm) ((hX q).mp hq).1 him
    exact ⟨p, (hX p).mpr hp, (hga p q).mpr ⟨(hX p).mpr hp, hq, hback⟩⟩

def OrderPreserving (a : M.Carrier .set) : Prop :=
  ∀ p q P Q, PureKuratowski.PairMember M p P a → PureKuratowski.PairMember M q Q a →
    ((∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z Q →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem z P) ↔
    (∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z q →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem z p))

theorem graph_order {S w X g a : M.Carrier .set} (hX : Carrier S w X) (hg : Permutation S g)
    (hga : ActionGraph X g a) : OrderPreserving a := by
  intro p q P Q hp hq
  obtain ⟨_, _, hP⟩ := (hga p P).mp hp
  obtain ⟨hq, _, hQ⟩ := (hga q Q).mp hq
  exact ForcingCohenConditions.image_subset_iff hg ((hX q).mp hq).1 hQ hP

end PPAC.Migration.ForcingCohenOrderAction
