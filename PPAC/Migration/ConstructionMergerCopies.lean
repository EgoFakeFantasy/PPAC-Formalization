/- Pinned MergerWords.copySetoid/Copies/copy_eq_iff/copy_injective.
Use the EXISTING ProbeLetters native Separation/functional-image/function-graph
pattern with the actual prescribed-copy relation. No equivalence closure, choice
of representatives, or external quotient model. Consumer: Copies right action. -/
import PPAC.Migration.ClassQuotient
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionMergerRelations
import PPAC.Migration.ConstructionProbeAction
import PPAC.Migration.ModelRelationSchema
import PPAC.Migration.DefinableOperation

namespace PPAC.Migration.ConstructionMergerCopies
ppac_model M in_universe u
open ConstructionMergerRelations (CopyRel Valid rel rel_freeClosed rel_semantics)
open ConstructionProbeLetters (Representatives exists_representatives)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def Related (n D mul P p q : M.Carrier .set) : Prop := ∃ i x j y,
  PureKuratowski.Code M p i x ∧ PureKuratowski.Code M q j y ∧ CopyRel n D mul P i x j y

theorem related_refl {n D mul P C p : M.Carrier .set} (hC : Representatives n D C)
    (hL : Valid n D mul P) (hp : (Project.FirstOrderSemantics.reduct M).mem p C) : Related n D mul P p p := by
  obtain ⟨i,x,hi,hx,hcode⟩ := (hC p).mp hp
  exact ⟨i,x,i,x,hcode,hcode,hL.1 i x hi hx⟩

theorem related_symm {n D mul P p q : M.Carrier .set} (hL : Valid n D mul P)
    (h : Related n D mul P p q) : Related n D mul P q p := by
  obtain ⟨i,x,j,y,hp,hq,h⟩ := h
  exact ⟨j,y,i,x,hq,hp,hL.2.1 i x j y h⟩

theorem related_trans {n D mul P p q r : M.Carrier .set} (hL : Valid n D mul P)
    (hpq : Related n D mul P p q) (hqr : Related n D mul P q r) : Related n D mul P p r := by
  exact ClassQuotient.coded_trans (T := CopyRel n D mul P) (fun {_a _b _c _d _e _f} h g => hL.2.2 _ _ _ _ _ _ h g) hpq hqr

infer_project_model related {m} (n D mul P p q) ↔ Related
  atom_rules [CopyRel ↦ (model_args% rel)]

def Class (n D mul P C p c : M.Carrier .set) : Prop := ∀ q,
  (Project.FirstOrderSemantics.reduct M).mem q c ↔
    (Project.FirstOrderSemantics.reduct M).mem q C ∧ Related n D mul P p q

def eqClass {m : Nat} (n D mul P C p c : Fin m) : Project.Formula 1 m :=
  .forallE (.iff (.mem (.bound 0) (.bound c.succ))
    (.conj (.mem (.bound 0) (.bound C.succ)) (related n.succ D.succ mul.succ P.succ p.succ 0)))

infer_project_contract eqClass {m} (n D mul P C p c) ↔ Class

theorem exists_class (hM : FirstOrder.Theory.Models M nativeZF) (n D mul P C p : M.Carrier .set) :
    ∃ c, Class n D mul P C p c := by
  bind_model_schema schema env he := related [n, D, mul, P, p]
    free_at n in_model M using hM (q) => Related n D mul P p q
  exact ClassQuotient.separate hM (R := Related n D mul P) schema env he

theorem class_unique (hM : FirstOrder.Theory.Models M nativeZF) {n D mul P C p c d : M.Carrier .set}
    (hc : Class n D mul P C p c) (hd : Class n D mul P C p d) : c = d :=
  (ModelTransfer.extensionality hM).eq_of_same_members c d (fun q => (hc q).trans (hd q).symm)

theorem class_eq_iff (hM : FirstOrder.Theory.Models M nativeZF) {n D mul P C p q c d : M.Carrier .set}
    (hC : Representatives n D C) (hL : Valid n D mul P)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q C)
    (hc : Class n D mul P C p c) (hd : Class n D mul P C q d) :
    c = d ↔ Related n D mul P p q := by
  exact ClassQuotient.eq_iff hM (R := Related n D mul P) hq (related_refl hC hL hq)
    (fun {_a _b} h => related_symm hL h) (fun {_a _b _c} h g => related_trans hL h g) hc hd

def Copies (n D mul P C L : M.Carrier .set) : Prop := ∀ c,
  (Project.FirstOrderSemantics.reduct M).mem c L ↔
    ∃ p, (Project.FirstOrderSemantics.reduct M).mem p C ∧ Class n D mul P C p c

private noncomputable def classOperation (hM : FirstOrder.Theory.Models M nativeZF)
    (n D mul P C : M.Carrier .set) : DefinableOperation (M := M) C (Class n D mul P C) := by
  bind_model_schema schema env he := eqClass [n, D, mul, P, C]
    free_at n in_model M using hM (p c) => Class n D mul P C p c
  exact ⟨_,schema,env,he,fun p _ => exists_class hM n D mul P C p,fun _ _ _ _ => class_unique hM⟩

theorem exists_copies (hM : FirstOrder.Theory.Models M nativeZF) (n D mul P C : M.Carrier .set) :
    ∃ L, Copies n D mul P C L := by
  exact (classOperation hM n D mul P C).image hM

def Projection (n D mul P C projection : M.Carrier .set) : Prop := ∀ p c,
  PureKuratowski.PairMember M p c projection ↔
    (Project.FirstOrderSemantics.reduct M).mem p C ∧ Class n D mul P C p c

theorem exists_projection (hM : FirstOrder.Theory.Models M nativeZF) {n D mul P C L : M.Carrier .set}
    (hL : Copies n D mul P C L) : ∃ projection, MapsTo C L projection ∧ Projection n D mul P C projection := by
  exact (classOperation hM n D mul P C).graph hM (fun p c hp hc => (hL c).mpr ⟨p,hp,hc⟩)

def EqualityLaw (n D mul P projection : M.Carrier .set) : Prop := ∀ p q c d,
  PureKuratowski.PairMember M p c projection → PureKuratowski.PairMember M q d projection →
    (c = d ↔ Related n D mul P p q)

theorem equality_law (hM : FirstOrder.Theory.Models M nativeZF) {n D mul P C projection : M.Carrier .set}
    (hC : Representatives n D C) (hL : Valid n D mul P)
    (hp : Projection n D mul P C projection) : EqualityLaw n D mul P projection := by
  exact ClassQuotient.projection_kernel (R := Related n D mul P) hp
    (fun {_a _b _c _d} hq hc hd => class_eq_iff hM hC hL hq hc hd)

theorem related_codes_iff {n D mul P p q i x j y : M.Carrier .set}
    (hp : PureKuratowski.Code M p i x) (hq : PureKuratowski.Code M q j y) :
    Related n D mul P p q ↔ CopyRel n D mul P i x j y := by
  exact ClassQuotient.read (T := CopyRel n D mul P) hp hq

theorem copy_eq_iff {n D mul P projection i x j y c d : M.Carrier .set}
    (hE : EqualityLaw n D mul P projection)
    (hc : ForcingDiagramOrder.Product projection i x c) (hd : ForcingDiagramOrder.Product projection j y d) :
    c = d ↔ CopyRel n D mul P i x j y := by
  obtain ⟨p,hp,hpc⟩ := hc
  obtain ⟨q,hq,hqd⟩ := hd
  exact (hE p q c d hpc hqd).trans (related_codes_iff hp hq)

theorem projection_onto {n D mul P C L projection : M.Carrier .set}
    (hL : Copies n D mul P C L) (hp : Projection n D mul P C projection)
    {c : M.Carrier .set} (hc : (Project.FirstOrderSemantics.reduct M).mem c L) :
    ∃ p, (Project.FirstOrderSemantics.reduct M).mem p C ∧ PureKuratowski.PairMember M p c projection := by
  obtain ⟨p,hpC,hclass⟩ := (hL c).mp hc
  exact ⟨p,hpC,(hp p c).mpr ⟨hpC,hclass⟩⟩

theorem representative {n D mul P C L projection c : M.Carrier .set}
    (hC : Representatives n D C) (hL : Copies n D mul P C L)
    (hp : Projection n D mul P C projection)
    (hc : (Project.FirstOrderSemantics.reduct M).mem c L) :
    ∃ i x, (Project.FirstOrderSemantics.reduct M).mem i n ∧
      (Project.FirstOrderSemantics.reduct M).mem x D ∧ ForcingDiagramOrder.Product projection i x c := by
  obtain ⟨p,hpC,hpc⟩ := projection_onto hL hp hc
  obtain ⟨i,x,hi,hx,hcode⟩ := (hC p).mp hpC
  exact ⟨i,x,hi,hx,p,hcode,hpc⟩

theorem copy_injective {n D mul P C L projection i x y c : M.Carrier .set}
    (hC : Representatives n D C) (hp : MapsTo C L projection)
    (hEq : EqualityLaw n D mul P projection)
    (hx : ForcingDiagramOrder.Product projection i x c)
    (hy : ForcingDiagramOrder.Product projection i y c) : x = y := by
  obtain ⟨hi,hxD⟩ := ConstructionProbeAction.projected_indices hC hp hx
  have hyD := (ConstructionProbeAction.projected_indices hC hp hy).2
  exact (ConstructionMergerRelations.rel_same_copy hi hxD hyD).mp ((copy_eq_iff hEq hx hy).mp rfl)

theorem exists_quotient (hM : FirstOrder.Theory.Models M nativeZF)
    (n D mul P : M.Carrier .set) (hValid : Valid n D mul P) :
    ∃ C L projection, Representatives n D C ∧ MapsTo C L projection ∧
      Copies n D mul P C L ∧ Projection n D mul P C projection ∧ EqualityLaw n D mul P projection := by
  obtain ⟨C,hC⟩ := exists_representatives hM n D
  obtain ⟨L,hL⟩ := exists_copies hM n D mul P C
  obtain ⟨projection,hp,hProjection⟩ := exists_projection hM hL
  exact ⟨C,L,projection,hC,hp,hL,hProjection,equality_law hM hC hValid hProjection⟩

def copies {m : Nat} (n D mul P C L : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound L.succ)) (.existsE (.conj (.mem (.bound 0) (.bound C.succ.succ))
    (eqClass n.succ.succ D.succ.succ mul.succ.succ P.succ.succ C.succ.succ 0 1)))))

infer_project_contract copies {m} (n D mul P C L) ↔ Copies

def projectionGraph {m : Nat} (n D mul P C projection : Fin m) : Project.Formula 1 m :=
  project_from Projection {m} (n D mul P C projection) atom_rules [Class ↦ (model_args% eqClass)]

infer_project_contract projectionGraph {m} (n D mul P C projection) ↔ Projection

def equalityLaw {m : Nat} (n D mul P projection : Fin m) : Project.Formula 1 m :=
  project_from EqualityLaw {m} (n D mul P projection) atom_rules []

certify_project_model equalityLaw {m} (n D mul P projection) ↔ EqualityLaw
  using [object_iff, extensional_eq, source_encoding, source_edge, related]

end PPAC.Migration.ConstructionMergerCopies
