/- Pinned MergerWords.Word.product:118: actual snoc fold operation.
Reuse Raw.Cons and the native function constructor, as in the accepted height
operation; default branches only close the EXISTING evalHom's auxiliary algebra.
Consumer: actual Merger Word.product, not an assumed multiplication graph. -/
import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionMergerWordAction
import PPAC.Migration.ConstructionProbeHeightFold
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionMergerWordOperation
ppac_model M in_universe u
open ConstructionProbeRaw (Raw Carrier Old Cons)
open ConstructionProbeLetters (Representatives exists_representatives)
open ConstructionProbeHomEvaluation (Prepend Eval)
open ConstructionRealCuts (Subset)
open ForcingDiagramOrder (Product product product_semantics)
open ForcingSupportSize (MapsTo)
set_option maxRecDepth 8192

def Case (w D L W default s v y : M.Carrier .set) : Prop :=
  (((Project.FirstOrderSemantics.reduct M).mem s L ∧ (Project.FirstOrderSemantics.reduct M).mem v W) ∧ Cons w D L s v y) ∨
    (¬ ((Project.FirstOrderSemantics.reduct M).mem s L ∧ (Project.FirstOrderSemantics.reduct M).mem v W)) ∧ y = default

theorem case_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D L W default s v y z : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hy : Case w D L W default s v y) (hz : Case w D L W default s v z) : y = z := by
  rcases hy with ⟨h,hy⟩ | ⟨hn,he⟩ <;> rcases hz with ⟨h',hz⟩ | ⟨hn',he'⟩
  · exact ConstructionProbeRaw.cons_unique hM hw hy hz
  · exact (hn' h).elim
  · exact (hn h').elim
  · exact he.trans he'.symm

theorem case_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D L W default : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hW : Carrier w D L W)
    (hd : (Project.FirstOrderSemantics.reduct M).mem default W) (s v : M.Carrier .set) :
    ∃ y, (Project.FirstOrderSemantics.reduct M).mem y W ∧ Case w D L W default s v y := by
  classical
  by_cases h : (Project.FirstOrderSemantics.reduct M).mem s L ∧ (Project.FirstOrderSemantics.reduct M).mem v W
  · obtain ⟨y,hy⟩ := ConstructionProbeRaw.exists_cons hM hw h.1 ((hW v).mp h.2)
    exact ⟨y,(hW y).mpr (ConstructionProbeRaw.cons_raw hy).2,Or.inl ⟨h,hy⟩⟩
  · exact ⟨default,hd,Or.inr ⟨h,rfl⟩⟩

theorem case_range {w D L W default s v y : M.Carrier .set}
    (hW : Carrier w D L W) (hd : (Project.FirstOrderSemantics.reduct M).mem default W)
    (hy : Case w D L W default s v y) : (Project.FirstOrderSemantics.reduct M).mem y W := by
  rcases hy with ⟨_,hCons⟩ | ⟨_,rfl⟩
  · exact (hW y).mpr (ConstructionProbeRaw.cons_raw hCons).2
  · exact hd

infer_project_model operationCase {m0} (w D L W default s v y) ↔ Case

def pairCase {m0 : Nat} (w D L W default p y : Fin m0) : Project.Formula 1 m0 :=
  (.existsE (.existsE (.conj (PureKuratowskiProject.code (.bound p.succ.succ) (.bound 1) (.bound 0))
  (operationCase w.succ.succ D.succ.succ L.succ.succ W.succ.succ default.succ.succ 1 0 y.succ.succ))))

theorem pairCase_freeClosed {m0 : Nat} (w D L W default p y : Fin m0) : (pairCase w D L W default p y).FreeClosed := by
  simp -implicitDefEqProofs [pairCase,Definitional.Formula.FreeClosed,operationCase_freeClosed,PureKuratowskiProject.code]

theorem pairCase_semantics (hM : FirstOrder.Theory.Models M nativeZF) {m0 : Nat}
    (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) m0) (w D L W default p y : Fin m0) :
    Project.Formula.satisfies env (pairCase w D L W default p y) ↔ (∃ s v, PureKuratowski.Code M (env.bound p) s v ∧ Case (env.bound w) (env.bound D) (env.bound L) (env.bound W) (env.bound default) s v (env.bound y)) := by
  simp only [pairCase,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff,Project.Term.eval_bound,operationCase_semantics hM,KuratowskiZF.code_correct hM]
  rfl

def Graph (w D L W default N G : M.Carrier .set) : Prop := ∀ s v y,
  Product G s v y ↔ (Project.FirstOrderSemantics.reduct M).mem s N ∧
    (Project.FirstOrderSemantics.reduct M).mem v N ∧ Case w D L W default s v y

theorem exists_operation (hM : FirstOrder.Theory.Models M nativeZF)
    {w D L W default : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hW : Carrier w D L W)
    (hd : (Project.FirstOrderSemantics.reduct M).mem default W) (N : M.Carrier .set) :
    ∃ J G, Representatives N N J ∧ MapsTo J W G ∧ Graph w D L W default N G := by
  obtain ⟨J,hJ⟩ := exists_representatives hM N N
  bind_model_schema schema env he := pairCase [w, D, L, W, default]
    free_at w in_model M using hM (p y) => ∃ s v, PureKuratowski.Code M p s v ∧ Case w D L W default s v y
  obtain ⟨G,hG,hGraph⟩ := DefinableOperation.bounded_binary_graph hM schema env he hJ
    (fun s v _ _ => case_total hM hw hW hd s v) (fun _ _ _ _ _ _ hc hd => case_unique hM hw hc hd)
  exact ⟨J,G,hJ,hG,hGraph⟩

theorem prepend_iff {w D L W default N G Id s v y : M.Carrier .set}
    (hLN : Subset L N) (hWN : Subset W N)
    (hId : ForcingConditionGraphs.IdentityGraph L Id) (hg : Graph w D L W default N G)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s L) (hv : (Project.FirstOrderSemantics.reduct M).mem v W) :
    Prepend Id G s v y ↔ Cons w D L s v y := by
  constructor
  · rintro ⟨a,ha,hprod⟩
    have he := ((hId s a).mp ha).2
    subst a
    rcases ((hg s v y).mp hprod).2.2 with ⟨_,hCons⟩ | ⟨hn,_⟩
    · exact hCons
    · exact (hn ⟨hs,hv⟩).elim
  · intro hCons
    exact ⟨s,(hId s s).mpr ⟨hs,rfl⟩,(hg s v y).mpr ⟨hLN s hs,hWN v hv,Or.inl ⟨⟨hs,hv⟩,hCons⟩⟩⟩

def Initial (D T left F : M.Carrier .set) : Prop := ∀ m y,
  PureKuratowski.PairMember M m y F ↔ (Project.FirstOrderSemantics.reduct M).mem m D ∧ Product T left m y

project_model initial {m0} (D T left F) ↔ Initial
  using [object_iff, source_encoding, source_edge, project_source_rule product]

theorem exists_initial (hM : FirstOrder.Theory.Models M nativeZF)
    {W D I T left : M.Carrier .set} (hI : Representatives W D I) (hT : MapsTo I W T)
    (hl : (Project.FirstOrderSemantics.reduct M).mem left W) :
    ∃ F, MapsTo D W F ∧ Initial D T left F := by
  let schema : Project.BinarySchema 2 := {
    body := ProjectSyntax.encode id (ForcingDiagramOrder.product 2 3 1 0)
    freeClosed := by simp -implicitDefEqProofs [ProjectSyntax.freeClosed] }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 := {
    bound := Fin.cases T (fun _ => left),free := fun _ => W }
  have he (m y : M.Carrier .set) : schema.denote env m y ↔ Product T left m y := by
    simp only [Project.BinarySchema.denote,schema,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),product_semantics (M := M)]
    rfl
  exact ConstructionValueGraphs.of_typed (D := D) (B := W) hM schema env he
    (fun _ hmD => ConstructionProbeAction.projected hM hI hT hl hmD)
    (fun _ _ _ _ => ConstructionProbeHomEvaluation.product_unique hM hT)

theorem initial_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D W T left F H : M.Carrier .set} (hF : MapsTo D W F) (hH : MapsTo D W H)
    (hf : Initial D T left F) (hh : Initial D T left H) : F = H :=
  SetTheory.Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.extensionality hM)
    ((ForcingSupportSize.native_mapsTo hM D W F).mp hF).1.1
    ((ForcingSupportSize.native_mapsTo hM D W H).mp hH).1.1
    (fun m y => (hf m y).trans (hh m y).symm)

end PPAC.Migration.ConstructionMergerWordOperation
