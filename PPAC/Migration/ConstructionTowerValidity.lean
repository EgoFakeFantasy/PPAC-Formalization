/- Pinned MonoidRounds.Round.underFunctor / fromBase_naturality and
ConstructionIteration: full invariants stated DIRECTLY on the SAME record
history. The recursive preservation proof is separate; validity is not
inferred merely from record/function typing or assumed output diagrams. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionTowerTransitions

namespace PPAC.Migration.ConstructionTowerValidity
ppac_model M in_universe u
open ConstructionTowerHistory (Row Records Field Charts Chart)
open ConstructionTowerTransitions (Before)
open ConstructionRoundFields (ObjectFields MapFields Profiles)
open ConstructionProbeMappedPath (NodeMap)
open ForcingConditionGraphs (FunctionOn function_unique)
set_option maxRecDepth 8192

def Stage (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C S i : M.Carrier .set) : Prop :=
  ∀ N m u a W V K f, Row S i N m u a W V K f i →
    ObjectFields hM w Q R top N m u a W V ∧
    MapFields hM w Q D N mul m e u mark a H C W V f ∧
    Profiles w D N mul m f ∧
    ∃ next identity, (Project.FirstOrderSemantics.reduct M).SuccessorOf next i ∧
      FunctionOn next K ∧ PureKuratowski.PairMember M i identity K ∧
      ForcingConditionGraphs.IdentityGraph N identity

def Homs (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q J S : M.Carrier .set) : Prop :=
  ∀ i j D m e a H C K f N n u b W V L g t,
    (Project.FirstOrderSemantics.reduct M).mem i J →
    (Project.FirstOrderSemantics.reduct M).mem j J → Before i j →
    Row S i D m e a H C K f i → Row S j N n u b W V L g j →
    PureKuratowski.PairMember M i t L →
      MapFields hM w Q D N m n e u a b H C W V t ∧ Profiles w D N m n t

def Composition (J S : M.Carrier .set) : Prop :=
  ∀ i j k L K f g h,
    (Project.FirstOrderSemantics.reduct M).mem i J →
    (Project.FirstOrderSemantics.reduct M).mem j J →
    (Project.FirstOrderSemantics.reduct M).mem k J →
    Before i j → Before j k → Field 6 S j L → Field 6 S k K →
    PureKuratowski.PairMember M i f L → PureKuratowski.PairMember M j g K →
    PureKuratowski.PairMember M i h K → NodeMap f g h

def Natural (J S : M.Carrier .set) : Prop :=
  ∀ i j f g K t, (Project.FirstOrderSemantics.reduct M).mem i J →
    (Project.FirstOrderSemantics.reduct M).mem j J → Before i j →
    Field 7 S i f → Field 7 S j g → Field 6 S j K →
    PureKuratowski.PairMember M i t K → NodeMap f t g

def Valid (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C J S : M.Carrier .set) : Prop :=
  Records J S ∧
  (∀ i, (Project.FirstOrderSemantics.reduct M).mem i J → Stage hM w Q R top D mul e mark H C S i) ∧
  Homs hM w Q J S ∧ Composition J S ∧ Natural J S

theorem incoming_rows (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C J S : M.Carrier .set}
    (hV : Valid hM w Q R top D mul e mark H C J S) :
    ConstructionTowerTransitions.IncomingRows J S := by
  intro i K hi hK
  obtain ⟨N,m,u,a,W,V,L,f,hRow⟩ := hV.1.2 i hi
  have hL : Field 6 S i L := ⟨N,m,u,a,W,V,L,f,i,hRow,rfl⟩
  have he := ConstructionTowerHistory.field_unique 6 hV.1.1 hK hL
  subst K
  obtain ⟨_,_,_,next,identity,hSucc,hFn,_,_⟩ := hV.2.1 i hi N m u a W V L f hRow
  exact ⟨next,hSucc,hFn⟩

theorem stage_at (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C J S
      Domains Muls Units Marks Heights Costs Incoming Origins Times : M.Carrier .set}
    (hV : Valid hM w Q R top D mul e mark H C J S)
    (hCharts : Charts J S Domains Muls Units Marks Heights Costs Incoming Origins Times)
    {i : M.Carrier .set} (hi : (Project.FirstOrderSemantics.reduct M).mem i J) :
    ∃ N m u a W V K f,
      Row S i N m u a W V K f i ∧
      PureKuratowski.PairMember M i N Domains ∧ PureKuratowski.PairMember M i m Muls ∧
      PureKuratowski.PairMember M i u Units ∧ PureKuratowski.PairMember M i a Marks ∧
      PureKuratowski.PairMember M i W Heights ∧ PureKuratowski.PairMember M i V Costs ∧
      PureKuratowski.PairMember M i K Incoming ∧ PureKuratowski.PairMember M i f Origins ∧
      ObjectFields hM w Q R top N m u a W V ∧
      MapFields hM w Q D N mul m e u mark a H C W V f ∧ Profiles w D N mul m f ∧
      ∃ next identity, (Project.FirstOrderSemantics.reduct M).SuccessorOf next i ∧
        FunctionOn next K ∧ PureKuratowski.PairMember M i identity K ∧
        ForcingConditionGraphs.IdentityGraph N identity := by
  obtain ⟨N,m,u,a,W,V,K,f,hRow⟩ := hV.1.2 i hi
  obtain ⟨hN,hm,hu,ha,hW,hV',hK,hf,_⟩ := ConstructionTowerHistory.charts_row hCharts hi hRow
  obtain ⟨hObj,hMap,hProf,hSelf⟩ := hV.2.1 i hi N m u a W V K f hRow
  exact ⟨N,m,u,a,W,V,K,f,hRow,hN,hm,hu,ha,hW,hV',hK,hf,hObj,hMap,hProf,hSelf⟩

/-- A chart reading either keeps a row entry or supplies the value observed
at the same index. Functionality makes the two values equal. -/
structure Reading (i chart : M.Carrier .set) where
  value : M.Carrier .set → M.Carrier .set
  agrees : ∀ x, PureKuratowski.PairMember M i x chart → value x = x

namespace Reading
def keep {i chart : M.Carrier .set} : Reading (M := M) i chart := ⟨id,fun _ _ => rfl⟩

def observed {i J chart x : M.Carrier .set} (hf : FunctionOn J chart)
    (hx : PureKuratowski.PairMember M i x chart) : Reading (M := M) i chart :=
  ⟨fun _ => x,fun _ hy => function_unique hf hx hy⟩
end Reading

/-- Replay a valid row with any supplied chart readings, retaining the
original values of every unspecified coordinate. -/
theorem read_row (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top D mul e mark H C J S Domains Muls Units Marks Heights Costs Incoming Origins Times i : M.Carrier .set}
    (valid : Valid hM w Q R top D mul e mark H C J S)
    (charts : Charts J S Domains Muls Units Marks Heights Costs Incoming Origins Times)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i J)
    (domain : Reading (M := M) i Domains := .keep) (prod : Reading (M := M) i Muls := .keep)
    (unit : Reading (M := M) i Units := .keep) (point : Reading (M := M) i Marks := .keep)
    (height : Reading (M := M) i Heights := .keep) (cost : Reading (M := M) i Costs := .keep)
    (origin : Reading (M := M) i Origins := .keep) :
    ∃ values : Fin 8 → M.Carrier .set, Row S i (domain.value (values 0)) (prod.value (values 1))
      (unit.value (values 2)) (point.value (values 3)) (height.value (values 4)) (cost.value (values 5))
      (values 6) (origin.value (values 7)) i := by
  obtain ⟨N,m,u,a,W,V,K,f,row,hN,hm,hu,ha,hW,hV,_,hf,_⟩ := stage_at hM valid charts hi
  refine ⟨(fun k => match k.val with | 0 => N | 1 => m | 2 => u | 3 => a | 4 => W | 5 => V | 6 => K | _ => f),?_⟩
  change Row S i (domain.value N) (prod.value m) (unit.value u) (point.value a) (height.value W) (cost.value V) K (origin.value f) i
  simpa only [domain.agrees _ hN,prod.agrees _ hm,unit.agrees _ hu,point.agrees _ ha,
    height.agrees _ hW,cost.agrees _ hV,origin.agrees _ hf] using row

theorem row_field (k : Fin 9) {S i D m e a H C K f : M.Carrier .set}
    (hRow : Row S i D m e a H C K f i) :
    Field k S i (match k.val with
      | 0 => D | 1 => m | 2 => e | 3 => a | 4 => H
      | 5 => C | 6 => K | 7 => f | _ => i) :=
  ⟨D,m,e,a,H,C,K,f,i,hRow,rfl⟩


project_model stage {m} (w Q R top D mul e mark H C S i) ↔ Stage hM
  atom_rules [
    ObjectFields ↦ (model_args% ConstructionRoundStepSyntax.objectFields),
    MapFields ↦ (model_args% ConstructionRoundStepSyntax.mapFields),
    Profiles ↦ (model_args% ConstructionRoundStepSyntax.profiles)]
  using [source_encoding, source_edge, ConstructionTowerHistory.row, ConstructionRoundStepSyntax.objectFields,
    ConstructionRoundStepSyntax.mapFields, ConstructionRoundStepSyntax.profiles, project_shape_rule isSuccessor,
    project_source_rule ForcingConditionGraphs.functionOn,
    project_source_rule ForcingConditionGraphs.identityGraph]


def homs {m : Nat} (w Q J S : Fin m) : Project.Formula 1 m :=
  project_from Homs {m} (w Q J S) atom_rules [
    MapFields ↦ (model_args% ConstructionRoundStepSyntax.mapFields),
    Profiles ↦ (model_args% ConstructionRoundStepSyntax.profiles)]

certify_project_model homs {m} (w Q J S) ↔ Homs hM
  using [source_encoding, source_edge, ConstructionTowerTransitions.before, ConstructionTowerHistory.row,
    ConstructionRoundStepSyntax.mapFields, ConstructionRoundStepSyntax.profiles]


def composition {m : Nat} (J S : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (.mem (.bound (7 : Fin
  (m+8))) (.bound J.succ.succ.succ.succ.succ.succ.succ.succ)) (.imp (.mem (.bound (6 : Fin (m+8))) (.bound
  J.succ.succ.succ.succ.succ.succ.succ.succ)) (.imp (.mem (.bound (5 : Fin (m+8))) (.bound
  J.succ.succ.succ.succ.succ.succ.succ.succ)) (.imp (ConstructionTowerTransitions.before (7 : Fin (m+8)) (6
  : Fin (m+8))) (.imp (ConstructionTowerTransitions.before (6 : Fin (m+8)) (5 : Fin (m+8))) (.imp
  (ConstructionTowerHistory.field 6 S.succ.succ.succ.succ.succ.succ.succ.succ (6 : Fin (m+8)) (4 : Fin
  (m+8))) (.imp (ConstructionTowerHistory.field 6 S.succ.succ.succ.succ.succ.succ.succ.succ (5 : Fin (m+8))
  (3 : Fin (m+8))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (4 : Fin (m+8)) (7 : Fin (m+8))
  (2 : Fin (m+8)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (3 : Fin (m+8)) (6 : Fin (m+8))
  (1 : Fin (m+8)))) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge (3 : Fin (m+8)) (7 : Fin (m+8))
  (0 : Fin (m+8)))) (ConstructionProbeMappedPathSyntax.nodeMap (2 : Fin (m+8)) (1 : Fin (m+8)) (0 : Fin
  (m+8)))))))))))))))))))))

certify_project_model composition {m} (J S) ↔ Composition
  using [source_encoding, source_edge, ConstructionTowerTransitions.before, ConstructionTowerHistory.field,
    ConstructionProbeMappedPathSyntax.nodeMap]


def natural {m : Nat} (J S : Fin m) : Project.Formula 1 m :=
  project_from Natural {m} (J S) atom_rules [
    NodeMap ↦ (model_args% ConstructionProbeMappedPathSyntax.nodeMap)]

certify_project_model natural {m} (J S) ↔ Natural
  using [source_encoding, source_edge, ConstructionTowerTransitions.before, ConstructionTowerHistory.field,
    ConstructionProbeMappedPathSyntax.nodeMap]


def valid {m : Nat} (w Q R top D mul e mark H C J S : Fin m) : Project.Formula 1 m :=
  project_from Valid {m} (w Q R top D mul e mark H C J S) atom_rules []

infer_project_contract valid {m} (w Q R top D mul e mark H C J S) ↔ Valid hM


end PPAC.Migration.ConstructionTowerValidity
