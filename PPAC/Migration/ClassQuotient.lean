import PPAC.Migration.ExactSeparation
import PPAC.Migration.ModelContext
import PPAC.Migration.ModelTransfer
import YesMetaZFC.SetTheory.Separation

namespace PPAC.Migration.ClassQuotient
ppac_model M in_universe u
variable {R : M.Carrier .set → M.Carrier .set → Prop}
variable {P p q c d : M.Carrier .set}

/-- The fiber of the relation at a representative, taken inside the given set. -/
def Fiber (P : M.Carrier .set) (R : M.Carrier .set → M.Carrier .set → Prop)
    (p c : M.Carrier .set) : Prop := ∀ r,
  (Project.FirstOrderSemantics.reduct M).mem r c ↔ (Project.FirstOrderSemantics.reduct M).mem r P ∧ R p r

theorem separate (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (schema : Project.UnarySchema n) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) n)
    (he : ∀ r, schema.denote env r ↔ R p r) : ∃ c, Fiber P R p c := by
  exact ExactSeparation.restrict (ModelTransfer.project_models_iff.mp hM) schema env P he

theorem equal_of_related (hM : FirstOrder.Theory.Models M nativeZF)
    (symm : ∀ {a b}, R a b → R b a) (trans : ∀ {a b z}, R a b → R b z → R a z)
    (hc : Fiber P R p c) (hd : Fiber P R q d) (hpq : R p q) : c = d := by
  apply (ModelTransfer.extensionality hM).eq_of_same_members
  intro r
  rw [hc r,hd r]
  exact and_congr_right fun _ => ⟨trans (symm hpq),trans hpq⟩

/-- Testing equality at q only requires q to belong to P and be related to itself. -/
theorem eq_iff (hM : FirstOrder.Theory.Models M nativeZF)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q P) (hself : R q q)
    (symm : ∀ {a b}, R a b → R b a) (trans : ∀ {a b z}, R a b → R b z → R a z)
    (hc : Fiber P R p c) (hd : Fiber P R q d) : c = d ↔ R p q := by
  refine ⟨?_, equal_of_related hM symm trans hc hd⟩
  rintro rfl
  exact ((hc q).mp ((hd q).mpr ⟨hq,hself⟩)).2

/-- The kernel of the projection is the prescribed relation whenever its fibers are its classes. -/
theorem projection_kernel {pr : M.Carrier .set}
    (hp : ∀ p c, PureKuratowski.PairMember M p c pr ↔
      (Project.FirstOrderSemantics.reduct M).mem p P ∧ Fiber P R p c)
    (classify : ∀ {p q c d}, (Project.FirstOrderSemantics.reduct M).mem q P →
      Fiber P R p c → Fiber P R q d → (c = d ↔ R p q)) :
    ∀ p q c d, PureKuratowski.PairMember M p c pr → PureKuratowski.PairMember M q d pr → (c = d ↔ R p q) := by
  intro p q c d hpc hqd
  obtain ⟨hq,hd⟩ := (hp q d).mp hqd
  exact classify hq ((hp p c).mp hpc).2 hd

/-- A relation on index/value pairs descends to their actual Kuratowski codes. -/
def Coded (T : M.Carrier .set → M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop)
    (p q : M.Carrier .set) : Prop := ∃ i x j y,
  PureKuratowski.Code M p i x ∧ PureKuratowski.Code M q j y ∧ T i x j y

variable {T : M.Carrier .set → M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop}

theorem read {i x j y : M.Carrier .set} (hp : PureKuratowski.Code M p i x) (hq : PureKuratowski.Code M q j y) :
    Coded T p q ↔ T i x j y := by
  refine ⟨?_,fun h => ⟨i,x,j,y,hp,hq,h⟩⟩
  rintro ⟨i',x',j',y',hp',hq',h⟩
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hp hp'
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hq hq'
  exact h

theorem coded_trans {r : M.Carrier .set}
    (trans : ∀ {i x j y k z}, T i x j y → T j y k z → T i x k z)
    (hpq : Coded T p q) (hqr : Coded T q r) : Coded T p r := by
  obtain ⟨i,x,j,y,hp,hq,hxy⟩ := hpq
  obtain ⟨j',y',k,z,hq',hr,hyz⟩ := hqr
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hq hq'
  exact ⟨i,x,k,z,hp,hr,trans hxy hyz⟩

end PPAC.Migration.ClassQuotient
