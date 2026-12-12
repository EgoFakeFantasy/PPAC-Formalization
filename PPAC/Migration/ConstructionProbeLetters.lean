/- Actual internal direct-limit letters for pinned ProbeWords.Path.Letters.
Representatives are omega x D; classes use the original common-stage relation. -/
import PPAC.Migration.ClassQuotient
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeTransitions
import PPAC.Migration.ModelRelationSchema
import PPAC.Migration.DefinableOperation

namespace PPAC.Migration.ConstructionProbeLetters
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ConstructionProbeTransitions (Meets MeetsLaws meets meets_freeClosed meets_semantics)
set_option maxRecDepth 8192

def Representatives (w D C : M.Carrier .set) : Prop := ∀ p,
  (Project.FirstOrderSemantics.reduct M).mem p C ↔
    ∃ i x, (Project.FirstOrderSemantics.reduct M).mem i w ∧
      (Project.FirstOrderSemantics.reduct M).mem x D ∧ PureKuratowski.Code M p i x

theorem exists_representatives (hM : FirstOrder.Theory.Models M nativeZF) (w D : M.Carrier .set) :
    ∃ C, Representatives w D C := by
  obtain ⟨C,hC⟩ := ZF.exists_cartesianProduct (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) w D
  exact ⟨C,fun p => ⟨fun h => by obtain ⟨i,hi,x,hx,hp⟩ := (hC p).mp h; exact ⟨i,x,hi,hx,hp⟩,
    fun ⟨i,x,hi,hx,hp⟩ => (hC p).mpr ⟨i,hi,x,hx,hp⟩⟩⟩

def Related (w D mul F p q : M.Carrier .set) : Prop := ∃ i x j y,
  PureKuratowski.Code M p i x ∧ PureKuratowski.Code M q j y ∧ Meets w D mul F i x j y

theorem related_refl {w D mul F C p : M.Carrier .set} (hC : Representatives w D C)
    (hL : MeetsLaws w D mul F) (hp : (Project.FirstOrderSemantics.reduct M).mem p C) : Related w D mul F p p := by
  obtain ⟨i,x,hi,hx,hcode⟩ := (hC p).mp hp
  exact ⟨i,x,i,x,hcode,hcode,hL.1 i x hi hx⟩

theorem related_symm {w D mul F p q : M.Carrier .set} (hL : MeetsLaws w D mul F)
    (h : Related w D mul F p q) : Related w D mul F q p := by
  obtain ⟨i,x,j,y,hp,hq,h⟩ := h
  exact ⟨j,y,i,x,hq,hp,hL.2.1 i x j y h⟩

theorem related_trans {w D mul F p q r : M.Carrier .set} (hL : MeetsLaws w D mul F)
    (hpq : Related w D mul F p q) (hqr : Related w D mul F q r) : Related w D mul F p r := by
  exact ClassQuotient.coded_trans (T := Meets w D mul F) (fun {_a _b _c _d _e _f} h g => hL.2.2.1 _ _ _ _ _ _ h g) hpq hqr

infer_project_model related {m} (w D mul F p q) ↔ Related

def Class (w D mul F C p c : M.Carrier .set) : Prop := ∀ q,
  (Project.FirstOrderSemantics.reduct M).mem q c ↔
    (Project.FirstOrderSemantics.reduct M).mem q C ∧ Related w D mul F p q

def eqClass {m : Nat} (w D mul F C p c : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound c.succ))
    (.conj (.mem (.bound 0) (.bound C.succ)) (related w.succ D.succ mul.succ F.succ p.succ 0)))

infer_project_contract eqClass {m} (w D mul F C p c) ↔ Class

theorem exists_class (hM : FirstOrder.Theory.Models M nativeZF) (w D mul F C p : M.Carrier .set) :
    ∃ c, Class w D mul F C p c := by
  bind_model_schema schema env he := related [w, D, mul, F, p]
    free_at w in_model M using hM (q) => Related w D mul F p q
  exact ClassQuotient.separate hM (R := Related w D mul F) schema env he

theorem class_unique (hM : FirstOrder.Theory.Models M nativeZF) {w D mul F C p c d : M.Carrier .set}
    (hc : Class w D mul F C p c) (hd : Class w D mul F C p d) : c = d :=
  (ModelTransfer.extensionality hM).eq_of_same_members c d (fun q => (hc q).trans (hd q).symm)

theorem class_eq_iff (hM : FirstOrder.Theory.Models M nativeZF) {w D mul F C p q c d : M.Carrier .set}
    (hC : Representatives w D C) (hL : MeetsLaws w D mul F)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q C)
    (hc : Class w D mul F C p c) (hd : Class w D mul F C q d) :
    c = d ↔ Related w D mul F p q := by
  exact ClassQuotient.eq_iff hM (R := Related w D mul F) hq (related_refl hC hL hq)
    (fun {_a _b} h => related_symm hL h) (fun {_a _b _c} h g => related_trans hL h g) hc hd

def Letters (w D mul F C L : M.Carrier .set) : Prop := ∀ c,
  (Project.FirstOrderSemantics.reduct M).mem c L ↔
    ∃ p, (Project.FirstOrderSemantics.reduct M).mem p C ∧ Class w D mul F C p c

private noncomputable def classOperation (hM : FirstOrder.Theory.Models M nativeZF)
    (w D mul F C : M.Carrier .set) : DefinableOperation (M := M) C (Class w D mul F C) := by
  bind_model_schema schema env he := eqClass [w, D, mul, F, C]
    free_at w in_model M using hM (p c) => Class w D mul F C p c
  exact ⟨_,schema,env,he,fun p _ => exists_class hM w D mul F C p,fun _ _ _ _ => class_unique hM⟩

theorem exists_letters (hM : FirstOrder.Theory.Models M nativeZF) (w D mul F C : M.Carrier .set) :
    ∃ L, Letters w D mul F C L := by
  exact (classOperation hM w D mul F C).image hM

def Projection (w D mul F C projection : M.Carrier .set) : Prop := ∀ p c,
  PureKuratowski.PairMember M p c projection ↔
    (Project.FirstOrderSemantics.reduct M).mem p C ∧ Class w D mul F C p c

theorem exists_projection (hM : FirstOrder.Theory.Models M nativeZF) {w D mul F C L : M.Carrier .set}
    (hL : Letters w D mul F C L) : ∃ projection, MapsTo C L projection ∧ Projection w D mul F C projection := by
  exact (classOperation hM w D mul F C).graph hM (fun p c hp hc => (hL c).mpr ⟨p,hp,hc⟩)

def EqualityLaw (w D mul F projection : M.Carrier .set) : Prop := ∀ p q c d,
  PureKuratowski.PairMember M p c projection → PureKuratowski.PairMember M q d projection →
    (c = d ↔ Related w D mul F p q)

theorem equality_law (hM : FirstOrder.Theory.Models M nativeZF) {w D mul F C projection : M.Carrier .set}
    (hC : Representatives w D C) (hL : MeetsLaws w D mul F)
    (hp : Projection w D mul F C projection) : EqualityLaw w D mul F projection := by
  exact ClassQuotient.projection_kernel (R := Related w D mul F) hp
    (fun {_a _b _c _d} hq hc hd => class_eq_iff hM hC hL hq hc hd)

theorem related_codes_iff {w D mul F p q i x j y : M.Carrier .set}
    (hp : PureKuratowski.Code M p i x) (hq : PureKuratowski.Code M q j y) :
    Related w D mul F p q ↔ Meets w D mul F i x j y := by
  exact ClassQuotient.read (T := Meets w D mul F) hp hq

theorem letter_eq_iff {w D mul F projection i x j y c d : M.Carrier .set}
    (hE : EqualityLaw w D mul F projection)
    (hc : ForcingDiagramOrder.Product projection i x c) (hd : ForcingDiagramOrder.Product projection j y d) :
    c = d ↔ Meets w D mul F i x j y := by
  obtain ⟨p,hp,hpc⟩ := hc
  obtain ⟨q,hq,hqd⟩ := hd
  exact (hE p q c d hpc hqd).trans (related_codes_iff hp hq)

theorem letter_transition {w D mul F projection i j x y c d : M.Carrier .set}
    (hL : MeetsLaws w D mul F) (hE : EqualityLaw w D mul F projection)
    (hxy : ConstructionProbeTransitions.Transition D mul F i j x y)
    (hc : ForcingDiagramOrder.Product projection i x c) (hd : ForcingDiagramOrder.Product projection j y d) : c = d :=
  (letter_eq_iff hE hc hd).mpr (hL.2.2.2.1 i j x y hxy)

theorem projection_onto {w D mul F C L projection : M.Carrier .set}
    (hL : Letters w D mul F C L) (hp : Projection w D mul F C projection)
    {c : M.Carrier .set} (hc : (Project.FirstOrderSemantics.reduct M).mem c L) :
    ∃ p, (Project.FirstOrderSemantics.reduct M).mem p C ∧ PureKuratowski.PairMember M p c projection := by
  obtain ⟨p,hpC,hclass⟩ := (hL c).mp hc
  exact ⟨p,hpC,(hp p c).mpr ⟨hpC,hclass⟩⟩

infer_project_model representatives {m} (w D C) ↔ Representatives

def letters {m : Nat} (w D mul F C L : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound L.succ)) (.existsE (.conj (.mem (.bound 0) (.bound C.succ.succ))
    (eqClass w.succ.succ D.succ.succ mul.succ.succ F.succ.succ C.succ.succ 0 1)))))

infer_project_contract letters {m} (w D mul F C L) ↔ Letters

def projectionGraph {m : Nat} (w D mul F C projection : Fin m) : Project.Formula 1 m :=
  project_from Projection {m} (w D mul F C projection) atom_rules [Class ↦ (model_args% eqClass)]

infer_project_contract projectionGraph {m} (w D mul F C projection) ↔ Projection

def equalityLaw {m : Nat} (w D mul F projection : Fin m) : Project.Formula 1 m :=
  project_from EqualityLaw {m} (w D mul F projection) atom_rules []

certify_project_model equalityLaw {m} (w D mul F projection) ↔ EqualityLaw
  using [object_iff, extensional_eq, source_encoding, source_edge, related]

end PPAC.Migration.ConstructionProbeLetters
