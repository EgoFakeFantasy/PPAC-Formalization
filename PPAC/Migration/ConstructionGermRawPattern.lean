/- Pinned GermSelectors.rawPattern:413-414.
Actual N -> Eventual(alpha -> B) function, obtained from the detector graph,
label action and total rows. Native unique-function constructors perform
all internal lambda abstraction; no host Type choice of sequences. -/
import PPAC.Migration.ModelFormulaContract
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

def value {m : Nat} (det g R delta n b v : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.existsE (.existsE
    (.conj (PureKuratowskiProject.code (.bound 3) (.bound delta.succ.succ.succ.succ) (.bound n.succ.succ.succ.succ))
      (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge det.succ.succ.succ.succ 3 2))
        (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge g.succ.succ.succ.succ 2 1))
          (.conj (PureKuratowskiProject.code (.bound 0) (.bound 1) (.bound b.succ.succ.succ.succ))
            (ProjectSyntax.encode id (Source.SetLanguage.edge R.succ.succ.succ.succ 0 v.succ.succ.succ.succ)))))))))

interpret_project_formula value {m} (det g R delta n b v) ↔ Value
  closed_with [ProjectSyntax.freeClosed, PureKuratowskiProject.code]
  interpreted_with [KuratowskiZF.code_correct hM, GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    KuratowskiZF.source_edge]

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

def slice {m : Nat} (alpha B det g R delta n F : Fin m) : Project.Formula 1 m := .conj
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo F alpha B))
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge F.succ.succ 1 0))
    (.conj (.mem (.bound 1) (.bound alpha.succ.succ))
      (value det.succ.succ g.succ.succ R.succ.succ delta.succ.succ n.succ.succ 1 0)))))

interpret_project_formula slice {m} (alpha B det g R delta n F) ↔ Slice
  closed_with [ProjectSyntax.freeClosed, value_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, value_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportSize.mapsTo_semantics (M := M)]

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

def sequence {m : Nat} (w alpha B A det g R delta s : Fin m) : Project.Formula 1 m := .conj
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo s w A))
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge s.succ.succ 1 0))
    (.conj (.mem (.bound 1) (.bound w.succ.succ))
      (slice alpha.succ.succ B.succ.succ det.succ.succ g.succ.succ R.succ.succ delta.succ.succ 1 0)))))

interpret_project_formula sequence {m} (w alpha B A det g R delta s) ↔ Sequence
  closed_with [ProjectSyntax.freeClosed, slice_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, slice_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportSize.mapsTo_semantics (M := M)]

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

def atFormula {m : Nat} (w alpha B A det g R pr delta E : Fin m) : Project.Formula 1 m := .existsE (.conj
  (sequence w.succ alpha.succ B.succ A.succ det.succ g.succ R.succ delta.succ 0)
  (ProjectSyntax.encode id (Source.SetLanguage.edge pr.succ 0 E.succ)))

interpret_project_formula atFormula {m} (w alpha B A det g R pr delta E) ↔ At
  closed_with [ProjectSyntax.freeClosed, sequence_freeClosed]
  interpreted_with [sequence_semantics hM, GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    KuratowskiZF.source_edge]

def RawPattern (w N alpha B A Q det g R pr P : M.Carrier .set) : Prop := MapsTo N Q P ∧ ∀ delta E,
  PureKuratowski.PairMember M delta E P ↔ (Project.FirstOrderSemantics.reduct M).mem delta N ∧ At w alpha B A det g R pr delta E

def rawPattern {m : Nat} (w N alpha B A Q det g R pr P : Fin m) : Project.Formula 1 m := .conj
  (ProjectSyntax.encode id (Source.SetLanguage.mapsTo P N Q))
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge P.succ.succ 1 0))
    (.conj (.mem (.bound 1) (.bound N.succ.succ))
      (atFormula w.succ.succ alpha.succ.succ B.succ.succ A.succ.succ det.succ.succ g.succ.succ R.succ.succ pr.succ.succ 1 0)))))

interpret_project_formula rawPattern {m} (w N alpha B A Q det g R pr P) ↔ RawPattern
  closed_with [ProjectSyntax.freeClosed, atFormula_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, atFormula_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    ForcingSupportSize.mapsTo_semantics (M := M)]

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
