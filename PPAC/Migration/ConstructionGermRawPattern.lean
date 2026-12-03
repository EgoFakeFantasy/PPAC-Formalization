/- Pinned GermSelectors.rawPattern:413-414.
Actual N -> Eventual(alpha -> B) function, obtained from the detector graph,
label action and total rows. Native unique-function constructors perform
all internal lambda abstraction; no host Type choice of sequences. -/
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionCohenRows
import PPAC.Migration.ConstructionGermEventual

namespace PPAC.Migration.ConstructionGermRawPattern
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ForcingCohenCoordinates (Cartesian)
open ConstructionGermEventual (Space Classes Projection Exact)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def Value (det g R delta n b v : M.Carrier .set) : Prop := ∃ t x y a,
  PureKuratowski.Code M t delta n ∧ PureKuratowski.PairMember M t x det ∧
    PureKuratowski.PairMember M x y g ∧ PureKuratowski.Code M a y b ∧ PureKuratowski.PairMember M a v R

project_model value {m} (det g R delta n b v) ↔ Value
  atom_rules [
    Code ↦ (PureKuratowskiProject.code (.bound coord[2]) (.bound coord[1]) (.bound coord[0]))]
  using [interpretation_rule (KuratowskiZF.code_correct hM), source_encoding,
    closure_rule (PureKuratowskiProject.code), source_edge]

theorem value_unique (hM : FirstOrder.Theory.Models M nativeZF) {X I C B det g R delta n b v v' : M.Carrier .set}
    (hdet : MapsTo X I det) (hg : MapsTo I I g) (hR : MapsTo C B R)
    (hv : Value det g R delta n b v) (hv' : Value det g R delta n b v') : v = v' := by
  obtain ⟨t,x,y,a,ht,htx,hxy,ha,hav⟩ := hv
  obtain ⟨t',x',y',a',ht',htx',hxy',ha',hav'⟩ := hv'
  have et := KuratowskiZF.code_unique hM ht ht'
  subst t'
  have ex := ForcingConditionGraphs.function_unique hdet.1 htx htx'
  subst x'
  have ey := ForcingConditionGraphs.function_unique hg.1 hxy hxy'
  subst y'
  have ea := KuratowskiZF.code_unique hM ha ha'
  subst a'
  exact ForcingConditionGraphs.function_unique hR.1 hav hav'

theorem value_exists (hM : FirstOrder.Theory.Models M nativeZF) {w N X I K C B det g R delta n b : M.Carrier .set}
    (hX : Cartesian N w X) (hC : Cartesian I K C)
    (hdet : MapsTo X I det) (hg : MapsTo I I g) (hR : MapsTo C B R)
    (hd : (Project.FirstOrderSemantics.reduct M).mem delta N)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n w)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b K) : ∃ v, Value det g R delta n b v := by
  obtain ⟨t,ht⟩ := KuratowskiZF.exists_code hM delta n
  obtain ⟨x,htx,_⟩ := hdet.1.2 t ((hX t).mpr ⟨delta,hd,n,hn,ht⟩)
  obtain ⟨y,hxy,_⟩ := hg.1.2 x (hdet.2 t x htx)
  obtain ⟨a,ha⟩ := KuratowskiZF.exists_code hM y b
  obtain ⟨v,hav,_⟩ := hR.1.2 a ((hC a).mpr ⟨y,hg.2 x y hxy,b,hb,ha⟩)
  exact ⟨v,t,x,y,a,ht,htx,hxy,ha,hav⟩

def Slice (alpha B det g R delta n F : M.Carrier .set) : Prop := MapsTo alpha B F ∧ ∀ b v,
  PureKuratowski.PairMember M b v F ↔ (Project.FirstOrderSemantics.reduct M).mem b alpha ∧ Value det g R delta n b v

project_model slice {m} (alpha B det g R delta n F) ↔ Slice
  atom_rules [
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1]))]
  using [object_iff, interpretation_rule (value_semantics hM), source_encoding, closure_rule (value_freeClosed),
    source_edge, project_source_rule ForcingSupportSize.mapsTo]

theorem slice_unique (hM : FirstOrder.Theory.Models M nativeZF) {alpha B det g R delta n F G : M.Carrier .set}
    (hF : Slice alpha B det g R delta n F) (hG : Slice alpha B det g R delta n G) : F = G := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.project_models_iff.mp hM).1
    ((ForcingSupportSize.native_mapsTo hM alpha B F).mp hF.1).1.1
    ((ForcingSupportSize.native_mapsTo hM alpha B G).mp hG.1).1.1
  intro b v
  exact (hF.2 b v).trans (hG.2 b v).symm

theorem exists_slice (hM : FirstOrder.Theory.Models M nativeZF) {w N X I K C B det g R alpha delta n : M.Carrier .set}
    (hX : Cartesian N w X) (hC : Cartesian I K C)
    (hdet : MapsTo X I det) (hg : MapsTo I I g) (hR : MapsTo C B R)
    (hAlpha : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K)
    (hd : (Project.FirstOrderSemantics.reduct M).mem delta N)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n w) : ∃ F, Slice alpha B det g R delta n F := by
  let schema : Project.BinarySchema 5 := { body := value 2 3 4 5 6 1 0, freeClosed := value_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 5 := {
    bound := Fin.cases det (Fin.cases g (Fin.cases R (Fin.cases delta (fun _ => n)))), free := fun _ => R }
  have he b v : schema.denote env b v ↔ Value det g R delta n b v := value_semantics hM ((env.push b).push v) 2 3 4 5 6 1 0
  obtain ⟨F,hF,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env (source := alpha) (target := B) (by
      intro b hb
      obtain ⟨v,hv⟩ := value_exists hM hX hC hdet hg hR hd hn (hAlpha b hb)
      exact ⟨v,(he b v).mpr hv⟩)
    (fun b _ v v' hv hv' => value_unique hM hdet hg hR ((he b v).mp hv) ((he b v').mp hv')) (by
      intro b v _ hv
      obtain ⟨_,_,_,a,_,_,_,_,hav⟩ := (he b v).mp hv
      exact hR.2 a v hav)
  exact ⟨F,(ForcingSupportSize.native_mapsTo hM alpha B F).mpr hF,
    fun b v => (hEdge b v).trans (and_congr Iff.rfl (he b v))⟩

def Sequence (w alpha B A det g R delta s : M.Carrier .set) : Prop := MapsTo w A s ∧ ∀ n F,
  PureKuratowski.PairMember M n F s ↔ (Project.FirstOrderSemantics.reduct M).mem n w ∧ Slice alpha B det g R delta n F

project_model sequence {m} (w alpha B A det g R delta s) ↔ Sequence
  atom_rules [
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1]))]
  using [object_iff, interpretation_rule (slice_semantics hM), source_encoding, closure_rule (slice_freeClosed),
    source_edge, project_source_rule ForcingSupportSize.mapsTo]

theorem sequence_unique (hM : FirstOrder.Theory.Models M nativeZF) {w alpha B A det g R delta s t : M.Carrier .set}
    (hs : Sequence w alpha B A det g R delta s) (ht : Sequence w alpha B A det g R delta t) : s = t := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff (ModelTransfer.project_models_iff.mp hM).1
    ((ForcingSupportSize.native_mapsTo hM w A s).mp hs.1).1.1
    ((ForcingSupportSize.native_mapsTo hM w A t).mp ht.1).1.1
  intro n F
  exact (hs.2 n F).trans (ht.2 n F).symm

theorem exists_sequence (hM : FirstOrder.Theory.Models M nativeZF) {w N X I K C B A det g R alpha delta : M.Carrier .set}
    (hX : Cartesian N w X) (hC : Cartesian I K C)
    (hdet : MapsTo X I det) (hg : MapsTo I I g) (hR : MapsTo C B R)
    (hAlpha : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K)
    (hA : Space alpha B A) (hd : (Project.FirstOrderSemantics.reduct M).mem delta N) :
    ∃ s, Sequence w alpha B A det g R delta s := by
  let schema : Project.BinarySchema 6 := { body := slice 2 3 4 5 6 7 1 0, freeClosed := slice_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 6 := {
    bound := Fin.cases alpha (Fin.cases B (Fin.cases det (Fin.cases g (Fin.cases R (fun _ => delta))))), free := fun _ => R }
  have he n F : schema.denote env n F ↔ Slice alpha B det g R delta n F := slice_semantics hM ((env.push n).push F) 2 3 4 5 6 7 1 0
  obtain ⟨s,hs,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env (source := w) (target := A) (by
      intro n hn
      obtain ⟨F,hF⟩ := exists_slice hM hX hC hdet hg hR hAlpha hd hn
      exact ⟨F,(he n F).mpr hF⟩)
    (fun n _ F G hF hG => slice_unique hM ((he n F).mp hF) ((he n G).mp hG))
    (fun n F _ hF => (hA F).mpr ((he n F).mp hF).1)
  exact ⟨s,(ForcingSupportSize.native_mapsTo hM w A s).mpr hs,
    fun n F => (hEdge n F).trans (and_congr Iff.rfl (he n F))⟩

def At (w alpha B A det g R pr delta E : M.Carrier .set) : Prop := ∃ s,
  Sequence w alpha B A det g R delta s ∧ PureKuratowski.PairMember M s E pr

project_model atFormula {m} (w alpha B A det g R pr delta E) ↔ At
  atom_rules []
  using [interpretation_rule (sequence_semantics hM), source_encoding, closure_rule (sequence_freeClosed),
    source_edge]

def RawPattern (w N alpha B A Q det g R pr P : M.Carrier .set) : Prop := MapsTo N Q P ∧ ∀ delta E,
  PureKuratowski.PairMember M delta E P ↔ (Project.FirstOrderSemantics.reduct M).mem delta N ∧ At w alpha B A det g R pr delta E

project_model rawPattern {m} (w N alpha B A Q det g R pr P) ↔ RawPattern
  atom_rules [
    MapsTo ↦ (ProjectSyntax.encode id (Source.SetLanguage.mapsTo coord[0] coord[2] coord[1])),
    At ↦ (model_args% atFormula)]
  using [object_iff, interpretation_rule (atFormula_semantics hM), source_encoding,
    closure_rule (atFormula_freeClosed), source_edge, project_source_rule ForcingSupportSize.mapsTo]

theorem exists_rawPattern (hM : FirstOrder.Theory.Models M nativeZF) {w N X I K C B A S Q det g R pr alpha : M.Carrier .set}
    (hX : Cartesian N w X) (hC : Cartesian I K C)
    (hdet : MapsTo X I det) (hg : MapsTo I I g) (hR : MapsTo C B R)
    (hAlpha : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K)
    (hA : Space alpha B A) (hS : Space w A S) (hpr : MapsTo S Q pr) :
    ∃ P, RawPattern w N alpha B A Q det g R pr P := by
  let schema : Project.BinarySchema 8 := { body := atFormula 2 3 4 5 6 7 8 9 1 0, freeClosed := atFormula_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 8 := {
    bound := Fin.cases w (Fin.cases alpha (Fin.cases B (Fin.cases A (Fin.cases det (Fin.cases g (Fin.cases R (fun _ => pr))))))), free := fun _ => R }
  have he delta E : schema.denote env delta E ↔ At w alpha B A det g R pr delta E :=
    atFormula_semantics hM ((env.push delta).push E) 2 3 4 5 6 7 8 9 1 0
  obtain ⟨P,hP,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env (source := N) (target := Q) (by
      intro delta hd
      obtain ⟨s,hs⟩ := exists_sequence hM hX hC hdet hg hR hAlpha hA hd
      obtain ⟨E,hsE,_⟩ := hpr.1.2 s ((hS s).mpr hs.1)
      exact ⟨E,(he delta E).mpr ⟨s,hs,hsE⟩⟩) (by
      intro delta _ E F hE hF
      obtain ⟨s,hs,hsE⟩ := (he delta E).mp hE
      obtain ⟨t,ht,htF⟩ := (he delta F).mp hF
      have e := sequence_unique hM hs ht
      subst t
      exact ForcingConditionGraphs.function_unique hpr.1 hsE htF) (by
      intro delta E _ hE
      obtain ⟨s,_,hsE⟩ := (he delta E).mp hE
      exact hpr.2 s E hsE)
  exact ⟨P,(ForcingSupportSize.native_mapsTo hM N Q P).mpr hP,
    fun delta E => (hEdge delta E).trans (and_congr Iff.rfl (he delta E))⟩

theorem construction (hM : FirstOrder.Theory.Models M nativeZF) {w N X I K C B det g R alpha : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hX : Cartesian N w X) (hC : Cartesian I K C)
    (hdet : MapsTo X I det) (hg : MapsTo I I g) (hR : MapsTo C B R)
    (hAlpha : (Project.FirstOrderSemantics.reduct M).MemberSubset alpha K) :
    ∃ A S Q pr P, Space alpha B A ∧ Space w A S ∧ MapsTo S Q pr ∧ Classes w S Q ∧
      Projection w S pr ∧ Exact w pr ∧ RawPattern w N alpha B A Q det g R pr P := by
  obtain ⟨A,hA⟩ := ZF.exists_functionSpace (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) alpha B
  have hA' : Space alpha B A := fun F => (hA F).trans (ForcingSupportSize.native_mapsTo hM alpha B F).symm
  obtain ⟨S,Q,pr,hS,hpr,hQ,hProj,hExact⟩ := ConstructionGermEventual.construction hM A hw
  obtain ⟨P,hP⟩ := exists_rawPattern hM hX hC hdet hg hR hAlpha hA' hS hpr
  exact ⟨A,S,Q,pr,P,hA',hS,hpr,hQ,hProj,hExact,hP⟩

end PPAC.Migration.ConstructionGermRawPattern
