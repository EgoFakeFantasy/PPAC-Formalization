/- Pinned Diagrams.OverlapPrescription.CopyRel/Valid and MergerWords.rel_mul.
The literal optional start table and pair identifications are internal graphs;
validity is required for the GIVEN relation, never its transitive closure.
Consumer: actual quotient Copies and its right free action in MergerWords. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeLetters
import PPAC.Migration.ConstructionProbeGateCap

namespace PPAC.Migration.ConstructionMergerRelations
ppac_model M in_universe u
open ForcingDiagramOrder (Product)
open ForcingDiagramPoset (LeftCancelMonoid)
set_option maxRecDepth 8192

def Start (P i j a b : M.Carrier .set) : Prop :=
  ∃ ab, PureKuratowski.Code M ab a b ∧ Product P i j ab

def Prescription (n D P : M.Carrier .set) : Prop :=
  (∀ i j a b, Start P i j a b → (Project.FirstOrderSemantics.reduct M).mem i n ∧
    (Project.FirstOrderSemantics.reduct M).mem j n ∧ (Project.FirstOrderSemantics.reduct M).mem a D ∧
    (Project.FirstOrderSemantics.reduct M).mem b D) ∧
  (∀ i j a b c d, Start P i j a b → Start P i j c d → a = c ∧ b = d)

def CopyRel (n D mul P i x j y : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem i n ∧ (Project.FirstOrderSemantics.reduct M).mem x D ∧
  (Project.FirstOrderSemantics.reduct M).mem j n ∧ (Project.FirstOrderSemantics.reduct M).mem y D ∧
  ((i = j ∧ x = y) ∨ (i ≠ j ∧ ∃ a b t, Start P i j a b ∧
    (Project.FirstOrderSemantics.reduct M).mem t D ∧ Product mul a t x ∧ Product mul b t y))

def Valid (n D mul P : M.Carrier .set) : Prop :=
  (∀ i x, (Project.FirstOrderSemantics.reduct M).mem i n → (Project.FirstOrderSemantics.reduct M).mem x D → CopyRel n D mul P i x i x) ∧
  (∀ i x j y, CopyRel n D mul P i x j y → CopyRel n D mul P j y i x) ∧
  (∀ i x j y k z, CopyRel n D mul P i x j y → CopyRel n D mul P j y k z → CopyRel n D mul P i x k z)

theorem rel_same_copy {n D mul P i x y : M.Carrier .set}
    (hi : (Project.FirstOrderSemantics.reduct M).mem i n) (hx : (Project.FirstOrderSemantics.reduct M).mem x D)
    (hy : (Project.FirstOrderSemantics.reduct M).mem y D) : CopyRel n D mul P i x i y ↔ x = y := by
  constructor
  · rintro ⟨_,_,_,_,h⟩
    rcases h with ⟨_,h⟩ | ⟨hne,_⟩
    · exact h
    · exact (hne rfl).elim
  · exact fun h => ⟨hi,hx,hi,hy,Or.inl ⟨rfl,h⟩⟩

theorem product_range {D mul e x y z : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hx : (Project.FirstOrderSemantics.reduct M).mem x D)
    (hy : (Project.FirstOrderSemantics.reduct M).mem y D) (hp : Product mul x y z) :
    (Project.FirstOrderSemantics.reduct M).mem z D := by
  obtain ⟨z',hz',hp'⟩ := (hm.2.1 x hx).1 y hy
  exact ((hm.2.1 x hx).2.1 y z' z hy hp' hp) ▸ hz'

theorem rel_mul {n D mul P e i x j y m xm ym : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hP : Prescription n D P)
    (hmD : (Project.FirstOrderSemantics.reduct M).mem m D)
    (h : CopyRel n D mul P i x j y) (hxm : Product mul x m xm) (hym : Product mul y m ym) :
    CopyRel n D mul P i xm j ym := by
  obtain ⟨hi,hx,hj,hy,h⟩ := h
  refine ⟨hi,product_range hm hx hmD hxm,hj,product_range hm hy hmD hym,?_⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,a,b,t,hStart,ht,hat,hbt⟩
  · exact Or.inl ⟨rfl,(hm.2.1 x hx).2.1 m xm ym hmD hxm hym⟩
  · obtain ⟨tm,htmD,htm⟩ := (hm.2.1 t ht).1 m hmD
    have hAB := hP.1 i j a b hStart
    exact Or.inr ⟨hne,a,b,tm,hStart,htmD,
      (hm.2.2 a t m x tm xm hAB.2.2.1 ht hmD hat htm).mp hxm,
      (hm.2.2 b t m y tm ym hAB.2.2.2 ht hmD hbt htm).mp hym⟩

def start {m : Nat} (P i j a b : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (PureKuratowskiProject.code (.bound 0) (.bound a.succ) (.bound b.succ))
  (ProjectSyntax.encode id (ForcingDiagramOrder.product P.succ i.succ j.succ 0))))

certify_project_model start {m} (P i j a b) ↔ Start
  using [interpretation_rule (KuratowskiZF.code_correct hM), source_encoding,
    closure_rule (PureKuratowskiProject.code), project_source_rule ForcingDiagramOrder.product]

def prescription {m : Nat} (n D P : Fin m) : Project.Formula 1 m :=
  project_from Prescription {m} (n D P) atom_rules []

certify_project_model prescription {m} (n D P) ↔ Prescription
  using [extensional_eq, start]

def rel {m : Nat} (n D mul P i x j y : Fin m) : Project.Formula 1 m :=
  project_from CopyRel {m} (n D mul P i x j y) atom_rules [
    Ne ↦ (.neg (Project.Formula.extensionalEq (.bound coord[1]) (.bound coord[0])))]

certify_project_model rel {m} (n D mul P i x j y) ↔ CopyRel
  using [closure_rule (ProjectSyntax.freeClosed), extensional_eq, start,
    interpretation_rule (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)),
    project_source_rule ForcingDiagramOrder.product]

def valid {m : Nat} (n D mul P : Fin m) : Project.Formula 1 m :=
  project_from Valid {m} (n D mul P) atom_rules [CopyRel ↦ (model_args% rel)]

certify_project_model valid {m} (n D mul P) ↔ Valid
  using [rel]

end PPAC.Migration.ConstructionMergerRelations
