/- Ordered fraction input for the internal interpretation of source Base
height/cost. All arithmetic is the existing native arithmetic on internal
omega. Pair codes form a total preorder, not an antisymmetric order: equal
fractions may have distinct codes. No real-field completion is asserted. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionBaseWeights
import YesMetaZFC.SetTheory.Ord.NaturalPrime

namespace PPAC.Migration.ConstructionFractionOrder
ppac_model M in_universe u
set_option maxRecDepth 8192

abbrev Mul (hM : FirstOrder.Theory.Models M nativeZF) (a b p : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).IsOrdinalMultiplication (KuratowskiZF.interpretation hM) p a b

def NatLe (x y : M.Carrier .set) : Prop := x = y ∨ (Project.FirstOrderSemantics.reduct M).mem x y

theorem nat_compare (hM : FirstOrder.Theory.Models M nativeZF) {w x y : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x w) (hy : (Project.FirstOrderSemantics.reduct M).mem y w) :
    x = y ∨ (Project.FirstOrderSemantics.reduct M).mem x y ∨ (Project.FirstOrderSemantics.reduct M).mem y x := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  rcases (hw.isOrdinal hZF).wellOrder.linear.compare x hx y hy with he | hxy | hyx
  · exact Or.inl (hZF.1.eq_of_same_members x y he)
  · exact Or.inr (Or.inl hxy)
  · exact Or.inr (Or.inr hyx)

theorem nat_not_reverse (hM : FirstOrder.Theory.Models M nativeZF) {w x y : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hy : (Project.FirstOrderSemantics.reduct M).mem y w) (hle : NatLe x y)
    (hlt : (Project.FirstOrderSemantics.reduct M).mem y x) : False := by
  have ho := hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM) y hy
  have hyy : (Project.FirstOrderSemantics.reduct M).mem y y := by
    rcases hle with he | hxy
    · exact he ▸ hlt
    · exact ho.transitive x hxy y hlt
  exact KP.mem_irrefl_d (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) y hyy

theorem mul_exists (hM : FirstOrder.Theory.Models M nativeZF) {w a b : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a w) (hb : (Project.FirstOrderSemantics.reduct M).mem b w) :
    ∃ p, (Project.FirstOrderSemantics.reduct M).mem p w ∧ Mul hM a b p := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨p,hp,_⟩ := ZF.ordinalMultiplication_existsUnique hZF (KuratowskiZF.interpretation hM) a
    (hw.members_areOrdinals hZF b hb)
  exact ⟨p,ZF.ordinalMultiplication_mem_omega hZF (KuratowskiZF.interpretation hM) hw ha hb hp,hp⟩

theorem mul_range (hM : FirstOrder.Theory.Models M nativeZF) {w a b p : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a w) (hb : (Project.FirstOrderSemantics.reduct M).mem b w)
    (hp : Mul hM a b p) : (Project.FirstOrderSemantics.reduct M).mem p w :=
  ZF.ordinalMultiplication_mem_omega (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) hw ha hb hp

theorem mul_unique (hM : FirstOrder.Theory.Models M nativeZF) {w a b p q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hb : (Project.FirstOrderSemantics.reduct M).mem b w)
    (hp : Mul hM a b p) (hq : Mul hM a b q) : p = q := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨r,_,hr⟩ := ZF.ordinalMultiplication_existsUnique hZF (KuratowskiZF.interpretation hM) a
    (hw.members_areOrdinals hZF b hb)
  exact (hr p hp).trans (hr q hq).symm

/-- Direct reuse of the native internal-natural commutativity theorem. -/
theorem mul_comm (hM : FirstOrder.Theory.Models M nativeZF) {w a b p : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a w) (hb : (Project.FirstOrderSemantics.reduct M).mem b w)
    (hp : Mul hM a b p) : Mul hM b a p := by
  obtain ⟨q,_,hq⟩ := mul_exists hM hw hb ha
  have he := SetTheory.Structure.natural_mul_comm (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) hw ha hb hp hq
  exact he.symm ▸ hq

theorem mul_le_iff (hM : FirstOrder.Theory.Models M nativeZF) {w a x y ax ay : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a w)
    (han : ∃ z, (Project.FirstOrderSemantics.reduct M).mem z a)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x w) (hy : (Project.FirstOrderSemantics.reduct M).mem y w)
    (hax : Mul hM a x ax) (hay : Mul hM a y ay) : NatLe ax ay ↔ NatLe x y := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have ord := hw.members_areOrdinals hZF
  have inc := ZF.ordinalMultiplication_isIncreasingOnOrdinals hZF (KuratowskiZF.interpretation hM) (ord a ha) han
  constructor
  · intro h
    rcases nat_compare hM hw hx hy with he | hxy | hyx
    · exact Or.inl he
    · exact Or.inr hxy
    · exact (nat_not_reverse hM hw (mul_range hM hw ha hy hay) h
        (inc y x (ord y hy) (ord x hx) hyx ay ax hay hax)).elim
  · rintro (he | hxy)
    · subst y
      exact Or.inl (mul_unique hM hw hx hax hay)
    · exact Or.inr (inc x y (ord x hx) (ord y hy) hxy ax ay hax hay)

/-- a*b*c = a*c*b, retaining every internal intermediate product witness. -/
theorem mul_swap (hM : FirstOrder.Theory.Models M nativeZF) {w a b c ab ac abc acb : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a w) (hb : (Project.FirstOrderSemantics.reduct M).mem b w)
    (hc : (Project.FirstOrderSemantics.reduct M).mem c w)
    (hab : Mul hM a b ab) (hac : Mul hM a c ac) (habc : Mul hM ab c abc) (hacb : Mul hM ac b acb) : abc = acb := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  have ord := hw.members_areOrdinals hZF
  obtain ⟨bc,hbcw,hbc⟩ := mul_exists hM hw hb hc
  obtain ⟨r,_,hr⟩ := mul_exists hM hw ha hbcw
  have he1 := ZF.ordinalMultiplication_assoc hZF (KuratowskiZF.interpretation hM)
    (ord a ha) (ord b hb) (ord c hc) hab hbc hr habc
  have he2 := ZF.ordinalMultiplication_assoc hZF (KuratowskiZF.interpretation hM)
    (ord a ha) (ord c hc) (ord b hb) hac (mul_comm hM hw hb hc hbc) hr hacb
  exact he1.symm.trans he2

def Coordinates (w q a b : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem a w ∧ (Project.FirstOrderSemantics.reduct M).mem b w ∧
  (∃ z, (Project.FirstOrderSemantics.reduct M).mem z b) ∧ PureKuratowski.Code M q a b

def Fraction (w q : M.Carrier .set) : Prop := ∃ a b, Coordinates w q a b

def Cross (hM : FirstOrder.Theory.Models M nativeZF) (a b c d : M.Carrier .set) : Prop :=
  ∃ u v, Mul hM a d u ∧ Mul hM c b v ∧ NatLe u v

def Le (hM : FirstOrder.Theory.Models M nativeZF) (w q r : M.Carrier .set) : Prop :=
  ∃ a b c d, Coordinates w q a b ∧ Coordinates w r c d ∧ Cross hM a b c d

theorem le_iff_cross (hM : FirstOrder.Theory.Models M nativeZF) {w q r a b c d : M.Carrier .set}
    (hq : Coordinates w q a b) (hr : Coordinates w r c d) : Le hM w q r ↔ Cross hM a b c d := by
  constructor
  · rintro ⟨a',b',c',d',hq',hr',h⟩
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hq.2.2.2 hq'.2.2.2
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hr.2.2.2 hr'.2.2.2
    exact h
  · exact fun h => ⟨a,b,c,d,hq,hr,h⟩

theorem le_refl (hM : FirstOrder.Theory.Models M nativeZF) {w q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hq : Fraction w q) : Le hM w q q := by
  obtain ⟨a,b,hq⟩ := hq
  obtain ⟨ab,_,hab⟩ := mul_exists hM hw hq.1 hq.2.1
  exact (le_iff_cross hM hq hq).mpr ⟨ab,ab,hab,hab,Or.inl rfl⟩

theorem le_total (hM : FirstOrder.Theory.Models M nativeZF) {w q r : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hq : Fraction w q) (hr : Fraction w r) :
    Le hM w q r ∨ Le hM w r q := by
  obtain ⟨a,b,hq⟩ := hq
  obtain ⟨c,d,hr⟩ := hr
  obtain ⟨ad,hadw,had⟩ := mul_exists hM hw hq.1 hr.2.1
  obtain ⟨cb,hcbw,hcb⟩ := mul_exists hM hw hr.1 hq.2.1
  rcases nat_compare hM hw hadw hcbw with he | hlt | hgt
  · exact Or.inl ((le_iff_cross hM hq hr).mpr ⟨ad,cb,had,hcb,Or.inl he⟩)
  · exact Or.inl ((le_iff_cross hM hq hr).mpr ⟨ad,cb,had,hcb,Or.inr hlt⟩)
  · exact Or.inr ((le_iff_cross hM hr hq).mpr ⟨cb,ad,hcb,had,Or.inr hgt⟩)

theorem le_trans (hM : FirstOrder.Theory.Models M nativeZF) {w q r s : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hqr : Le hM w q r) (hrs : Le hM w r s) : Le hM w q s := by
  obtain ⟨a,b,c,d,hq,hr,ad,cb,had,hcb,h1⟩ := hqr
  obtain ⟨c',d',e,f,hr',hs,cf,ed,hcf,hed,h2⟩ := hrs
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hr.2.2.2 hr'.2.2.2
  have hAd := mul_range hM hw hq.1 hr.2.1 had
  have hCb := mul_range hM hw hr.1 hq.2.1 hcb
  have hCf := mul_range hM hw hr.1 hs.2.1 hcf
  have hEd := mul_range hM hw hs.1 hr.2.1 hed
  obtain ⟨fad,_,hfad⟩ := mul_exists hM hw hs.2.1 hAd
  obtain ⟨fcb,hFcb,hfcb⟩ := mul_exists hM hw hs.2.1 hCb
  obtain ⟨bcf,_,hbcf⟩ := mul_exists hM hw hq.2.1 hCf
  obtain ⟨bed,hBed,hbed⟩ := mul_exists hM hw hq.2.1 hEd
  have h1' := (mul_le_iff hM hw hs.2.1 hs.2.2.1 hAd hCb hfad hfcb).mpr h1
  have h2' := (mul_le_iff hM hw hq.2.1 hq.2.2.1 hCf hEd hbcf hbed).mpr h2
  have hm := mul_swap hM hw hr.1 hq.2.1 hs.2.1 hcb hcf
    (mul_comm hM hw hs.2.1 hCb hfcb) (mul_comm hM hw hq.2.1 hCf hbcf)
  have h3 : NatLe fad bed := ZF.eqOrMem_trans
    (hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM) bed hBed) h1' (hm.symm ▸ h2')
  obtain ⟨af,hAf,haf⟩ := mul_exists hM hw hq.1 hs.2.1
  obtain ⟨eb,hEb,heb⟩ := mul_exists hM hw hs.1 hq.2.1
  obtain ⟨daf,_,hdaf⟩ := mul_exists hM hw hr.2.1 hAf
  obtain ⟨deb,_,hdeb⟩ := mul_exists hM hw hr.2.1 hEb
  have hl := mul_swap hM hw hq.1 hr.2.1 hs.2.1 had haf
    (mul_comm hM hw hs.2.1 hAd hfad) (mul_comm hM hw hr.2.1 hAf hdaf)
  have hr' := mul_swap hM hw hs.1 hr.2.1 hq.2.1 hed heb
    (mul_comm hM hw hq.2.1 hEd hbed) (mul_comm hM hw hr.2.1 hEb hdeb)
  have h4 : NatLe daf deb := hl ▸ hr' ▸ h3
  exact (le_iff_cross hM hq hs).mpr ⟨af,eb,haf,heb,
    (mul_le_iff hM hw hr.2.1 hr.2.2.1 hAf hEb hdaf hdeb).mp h4⟩

def coordinates {m : Nat} (w q a b : Fin m) : Project.Formula 1 m :=
  .conj (.mem (.bound a) (.bound w)) (.conj (.mem (.bound b) (.bound w))
    (.conj (.existsE (.mem (.bound 0) (.bound b.succ)))
      (PureKuratowskiProject.code (.bound q) (.bound a) (.bound b))))

interpret_project_formula coordinates {m} (w q a b) ↔ Coordinates
  closed_with [PureKuratowskiProject.code]
  interpreted_with [KuratowskiZF.code_correct hM]

def fraction {m : Nat} (w q : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (coordinates w.succ.succ q.succ.succ 1 0))

interpret_project_formula fraction {m} (w q) ↔ Fraction
  closed_with [coordinates_freeClosed]
  interpreted_with [coordinates_semantics hM]

def cross {m : Nat} (a b c d : Fin m) : Project.Formula 1 m := .existsE (.existsE
  (.conj (Project.Formula.isOrdinalMultiplication PureKuratowskiProject.convention
    (.bound 1) (.bound a.succ.succ) (.bound d.succ.succ))
    (.conj (Project.Formula.isOrdinalMultiplication PureKuratowskiProject.convention
      (.bound 0) (.bound c.succ.succ) (.bound b.succ.succ))
      (.disj (Project.Formula.extensionalEq (.bound 1) (.bound 0)) (.mem (.bound 1) (.bound 0))))))

interpret_project_formula cross {m} (a b c d) ↔ Cross hM
  closed_with []
  interpreted_with [Mul, NatLe, Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isOrdinalMultiplication_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM)]

def le {m : Nat} (w q r : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.existsE (.existsE
    (.conj (coordinates w.succ.succ.succ.succ q.succ.succ.succ.succ 3 2)
      (.conj (coordinates w.succ.succ.succ.succ r.succ.succ.succ.succ 1 0) (cross (3 : Fin (m+4)) 2 1 0))))))

interpret_project_formula le {m} (w q r) ↔ Le hM
  closed_with [coordinates_freeClosed, cross_freeClosed]
  interpreted_with [coordinates_semantics hM, cross_semantics hM]

def Carrier (w Q : M.Carrier .set) : Prop :=
  ∀ q, (Project.FirstOrderSemantics.reduct M).mem q Q ↔ Fraction w q

def carrier {m : Nat} (w Q : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound Q.succ)) (fraction w.succ 0))

interpret_project_formula carrier {m} (w Q) ↔ Carrier
  closed_with [fraction_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, fraction_semantics hM]

theorem exists_carrier (hM : FirstOrder.Theory.Models M nativeZF) (w : M.Carrier .set) : ∃ Q, Carrier w Q := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨pairs,hpairs⟩ := ZF.exists_cartesianProduct hZF (KuratowskiZF.interpretation hM) w w
  let schema : Project.UnarySchema 1 := { body := fraction 1 0, freeClosed := fraction_freeClosed _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 1 := { bound := fun _ => w, free := fun _ => w }
  obtain ⟨Q,hQ⟩ := ZF.separation_exists_d hZF schema env pairs
  have he : ∀ q, Project.Formula.satisfies (env.push q) schema.body ↔ Fraction w q :=
    fun q => fraction_semantics hM (env.push q) 1 0
  refine ⟨Q,fun q => ?_⟩
  constructor
  · exact fun h => (he q).mp ((hQ q).mp h).2
  · intro hq
    obtain ⟨a,b,ha,hb,hbn,hc⟩ := hq
    exact (hQ q).mpr ⟨(hpairs q).mpr ⟨a,ha,b,hb,hc⟩,(he q).mpr ⟨a,b,ha,hb,hbn,hc⟩⟩

/-- The previously constructed source weight values lie in this exact carrier. -/
theorem proper_in_carrier {w Q q : M.Carrier .set} (hQ : Carrier w Q)
    (hq : ConstructionBaseWeights.ProperFraction w q) : (Project.FirstOrderSemantics.reduct M).mem q Q := by
  obtain ⟨a,b,ha,hb,hq,_,hab⟩ := hq
  exact (hQ q).mpr ⟨a,b,ha,hb,⟨a,hab⟩,hq⟩

theorem weights_in_carrier (hM : FirstOrder.Theory.Models M nativeZF) {w one two three h c Q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hd : ConstructionBaseWeights.Digits w one two three)
    (hh : ConstructionBaseWeights.Graph hM true w one two one h)
    (hc : ConstructionBaseWeights.Graph hM false w one two three c) (hQ : Carrier w Q) :
    (∀ n q, PureKuratowski.PairMember M n q h → (Project.FirstOrderSemantics.reduct M).mem q Q) ∧
    (∀ n q, PureKuratowski.PairMember M n q c → (Project.FirstOrderSemantics.reduct M).mem q Q) := by
  have hp := ConstructionBaseWeights.weights_proper hM hw hd hh hc
  exact ⟨fun n q h => proper_in_carrier hQ (hp.1 n q h),fun n q h => proper_in_carrier hQ (hp.2 n q h)⟩

/-- Native unit products identify cross comparison with the donor unit-fraction order. -/
theorem mul_one (hM : FirstOrder.Theory.Models M nativeZF) {w a one : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a w)
    (ho : (Project.FirstOrderSemantics.reduct M).mem one w)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one) : Mul hM a one a ∧ Mul hM one a a := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨p,_,hp⟩ := mul_exists hM hw ha ho
  have he := ZF.ordinalMultiplication_one_right hZF (KuratowskiZF.interpretation hM)
    (hw.members_areOrdinals hZF a ha) hone hp
  have h := he ▸ hp
  exact ⟨h,mul_comm hM hw ha ho h⟩

theorem unit_fraction_order (hM : FirstOrder.Theory.Models M nativeZF) {w one p t q r : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hone : (Project.FirstOrderSemantics.reduct M).IsOrdinalOne one)
    (hq : Coordinates w q one p) (hr : Coordinates w r one t) : Le hM w q r ↔ NatLe t p := by
  have ht := (mul_one hM hw hr.2.1 hq.1 hone).2
  have hp := (mul_one hM hw hq.2.1 hq.1 hone).2
  rw [le_iff_cross hM hq hr]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    have eu := mul_unique hM hw hr.2.1 hu ht
    have ev := mul_unique hM hw hq.2.1 hv hp
    exact eu ▸ ev ▸ h
  · exact fun h => ⟨t,p,ht,hp,h⟩

end PPAC.Migration.ConstructionFractionOrder
