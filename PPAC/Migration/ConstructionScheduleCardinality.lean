/- Pinned CompleteRound.cardinal_le: size of ScheduleIndex(Request x K).
Consume the SAME actual WithTop singleton carrier and canonical collapse;
the ordinal, all places, schedule values and last stage remain unchanged.
Existing native injection/product/union constructors; no new order backend. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionOrdinalScheduleSyntax
import PPAC.Migration.ConstructionRequestCardinality

namespace PPAC.Migration.ConstructionScheduleCardinality
ppac_model M in_universe u
open ForcingSupportSize (Small)
open ForcingWithTopCarrier (Empty Single)
set_option maxRecDepth 8192

def Tagged (A zero one i code : M.Carrier .set) : Prop :=
  (Empty i ∧ PureKuratowski.Code M code zero zero) ∨
  ∃ p, (Project.FirstOrderSemantics.reduct M).mem p A ∧ Single i p ∧ PureKuratowski.Code M code one p


def tagged {m : Nat} (A zero one i code : Fin m) : Project.Formula 1 m :=
  (.disj (.conj (ProjectSyntax.encode id (ForcingWithTopCarrier.empty i)) (PureKuratowskiProject.code (.bound
  code) (.bound zero) (.bound zero))) (.existsE (.conj (.mem (.bound (0 : Fin (m+1))) (.bound A.succ))
  (.conj (ProjectSyntax.encode id (ForcingWithTopCarrier.single i.succ (0 : Fin (m+1))))
  (PureKuratowskiProject.code (.bound code.succ) (.bound one.succ) (.bound (0 : Fin (m+1))))))))

interpret_project_formula tagged {m} (A zero one i code) ↔ Tagged
  closed_with [ProjectSyntax.freeClosed, PureKuratowskiProject.code]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingWithTopCarrier.empty_semantics, ForcingWithTopCarrier.single_semantics, KuratowskiZF.code_correct hM]


theorem tagged_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {A zero one i x y : M.Carrier .set}
    (hx : Tagged A zero one i x) (hy : Tagged A zero one i y) : x = y := by
  rcases hx with ⟨he,hx⟩ | ⟨p,hp,hs,hx⟩ <;> rcases hy with ⟨he',hy⟩ | ⟨q,hq,ht,hy⟩
  · exact KuratowskiZF.code_unique hM hx hy
  · exact False.elim (ForcingWithTopCarrier.single_nonempty ht he)
  · exact False.elim (ForcingWithTopCarrier.single_nonempty hs he')
  · have eqp := ForcingWithTopCarrier.single_injective hs ht
    subst q
    exact KuratowskiZF.code_unique hM hx hy

theorem tagged_injective (hM : FirstOrder.Theory.Models M nativeZF)
    {A zero one i j code : M.Carrier .set} (hne : zero ≠ one)
    (hi : Tagged A zero one i code) (hj : Tagged A zero one j code) : i = j := by
  rcases hi with ⟨he,hi⟩ | ⟨p,_,hs,hi⟩ <;> rcases hj with ⟨he',hj⟩ | ⟨q,_,ht,hj⟩
  · exact ForcingWithTopCarrier.empty_unique hM he he'
  · exact False.elim (hne (PureKuratowski.code_injective hi hj).1)
  · exact False.elim (hne (PureKuratowski.code_injective hj hi).1)
  · have eqp := (PureKuratowski.code_injective hi hj).2
    subst q
    exact ForcingWithTopCarrier.single_unique hM hs ht

theorem index_small (hM : FirstOrder.Theory.Models M nativeZF)
    {w mu A I : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hA : Small A mu) (hI : ForcingWithTopCarrier.Carrier A I) : Small I mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let P := KuratowskiZF.interpretation hM
  obtain ⟨zero,hzero,hzw⟩ := hw.1.1
  obtain ⟨one,hone,how⟩ := hw.1.2 zero hzw
  have hne : zero ≠ one := fun he => hzero zero (he.symm ▸ hone.predecessor_mem)
  obtain ⟨B,hB⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) A w
  have hBSmall := ExistingCardinalBounds.infinite_union_two_l P hZF hw hmu
    ((ForcingSupportSize.native_small hM A mu).mp hA) hmu.2 hB
  obtain ⟨Raw,hRaw⟩ := ZF.exists_cartesianProduct hZF P w B
  have hRawSmall := ExistingCardinalBounds.infinite_product_l P hZF hw hmu hmu.2 hBSmall hRaw
  let schema : Project.BinarySchema 3 := {
    body := tagged 2 3 4 1 0
    freeClosed := tagged_freeClosed _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 := {
    bound := Fin.cases A (Fin.cases zero (Fin.cases one Fin.elim0)), free := fun _ => zero }
  have he (i code) : schema.denote env i code ↔ Tagged A zero one i code :=
    tagged_semantics hM ((env.push i).push code) 2 3 4 1 0
  obtain ⟨F,hF⟩ := ZF.exists_setInjectionFromTo_of_denote hZF P schema env (source := I) (target := Raw)
    (by
      intro i hi
      rcases (hI i).mp hi with hempty | ⟨p,hp,hs⟩
      · obtain ⟨code,hcode⟩ := P.total zero zero
        exact ⟨code,(he i code).mpr (Or.inl ⟨hempty,hcode⟩)⟩
      · obtain ⟨code,hcode⟩ := P.total one p
        exact ⟨code,(he i code).mpr (Or.inr ⟨p,hp,hs,hcode⟩)⟩)
    (by intro i _ x y hx hy; exact tagged_unique hM ((he i x).mp hx) ((he i y).mp hy))
    (by
      intro i code _ hc
      rcases (he i code).mp hc with ⟨_,hcode⟩ | ⟨p,hp,_,hcode⟩
      · exact (hRaw code).mpr ⟨zero,hzw,zero,(hB zero).mpr (Or.inr hzw),hcode⟩
      · exact (hRaw code).mpr ⟨one,how,p,(hB p).mpr (Or.inl hp),hcode⟩)
    (by intro i j code _ _ hi hj; exact tagged_injective hM hne ((he i code).mp hi) ((he j code).mp hj))
  obtain ⟨bound,hBound⟩ := hRawSmall
  exact (ForcingSupportSize.native_small hM I mu).mpr (ZF.exists_compositionInjection hZF P hF hBound)

theorem bounds (hM : FirstOrder.Theory.Models M nativeZF)
    {w mu Requests K A I top base Schedule Place r R ordinal collapse inverse ordSchedule ordPlace last : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hRequests : Small Requests mu) (hK : Small K mu)
    (hd : ConstructionOrdinalSchedule.Data hM Requests K A I top base Schedule Place r R ordinal collapse inverse ordSchedule ordPlace last) :
    Small A mu ∧ Small I mu ∧ Small ordinal mu ∧ Small last mu := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let P := KuratowskiZF.interpretation hM
  rcases hd with ⟨hOrdered,_,_,hInverse,_,_,_,_,_,_,_,_,_,hLastMembers,_⟩
  have hProduct : (Project.FirstOrderSemantics.reduct M).IsCartesianProduct P A Requests K := by
    intro p
    exact (hOrdered.1.1 p).trans ⟨fun ⟨q,k,hq,hk,hcode⟩ => ⟨q,hq,k,hk,hcode⟩,
      fun ⟨q,hq,k,hk,hcode⟩ => ⟨q,k,hq,hk,hcode⟩⟩
  have hASmall := (ForcingSupportSize.native_small hM A mu).mpr
    (ExistingCardinalBounds.infinite_product_l P hZF hw hmu
      ((ForcingSupportSize.native_small hM Requests mu).mp hRequests)
      ((ForcingSupportSize.native_small hM K mu).mp hK) hProduct)
  have hISmall := index_small hM hw hmu hASmall hOrdered.1.2.1
  obtain ⟨F,hF⟩ := (ForcingSupportSize.native_small hM I mu).mp hISmall
  have hOrdinal := (ForcingSupportSize.native_small hM ordinal mu).mpr
    (ZF.exists_compositionInjection hZF P hInverse.1 hF)
  have hLast := ForcingSupportSize.small_subset hM
    (fun x hx => (hLastMembers x).mpr (Or.inl hx)) hOrdinal
  exact ⟨hASmall,hISmall,hOrdinal,hLast⟩

theorem exists_bounded_system (hM : FirstOrder.Theory.Models M nativeZF)
    (hc : ConstructionDirectedCardinality.Choice (M := M))
    {w D mul e zero one Requests K base mu : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hmu : (Project.FirstOrderSemantics.reduct M).IsInfiniteCardinal (KuratowskiZF.interpretation hM) w mu)
    (hpow : (Project.FirstOrderSemantics.reduct M).IsCardinalExponentiation (KuratowskiZF.interpretation hM) mu mu w)
    (hD : Small D mu) (hKSmall : Small K mu)
    (hz : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (ho : (Project.FirstOrderSemantics.reduct M).mem one w)
    (hne : zero ≠ one) (hR : ConstructionRequestCarrier.Carrier w D mul e zero one Requests)
    (hbase : (Project.FirstOrderSemantics.reduct M).mem base Requests)
    (hK : ∃ k, (Project.FirstOrderSemantics.reduct M).mem k K) :
    ∃ A I top Schedule Place r R ordinal collapse inverse ordSchedule ordPlace last,
      ConstructionOrdinalSchedule.Data hM Requests K A I top base Schedule Place r R ordinal collapse inverse ordSchedule ordPlace last ∧
      Small Requests mu ∧ Small A mu ∧ Small I mu ∧ Small ordinal mu ∧ Small last mu := by
  obtain ⟨A,I,top,Schedule,Place,r,R,ordinal,collapse,inverse,ordSchedule,ordPlace,last,hd⟩ :=
    ConstructionOrdinalSchedule.exists_system hM hc hbase hK
  have hRequests := ConstructionRequestCardinality.data_cardinal_le hM hw hmu hpow hD hz ho hne hR
  exact ⟨A,I,top,Schedule,Place,r,R,ordinal,collapse,inverse,ordSchedule,ordPlace,last,
    hd,hRequests,bounds hM hw hmu hRequests hKSmall hd⟩

end PPAC.Migration.ConstructionScheduleCardinality
