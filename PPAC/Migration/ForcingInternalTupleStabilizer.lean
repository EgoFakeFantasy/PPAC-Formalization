/- The tupleStabilizer used in SymmetricNames.separate at OpenAI 1581d4c.
For a schema leaf, the assignment length and value graph are objects. -/
import PPAC.Migration.ForcingTupleStabilizer
import PPAC.Migration.ConstructibleSource

namespace PPAC.Migration.ForcingInternalTupleStabilizer
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open Source (Formula)
open Definitional
open ReplacementPredicates (paramsUp)
open ForcingProductFamily (Presentation actionFormula)
open ForcingStabilizer (Fixed)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192

universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def admitted {m : Nat} (rho : Fin 7 → Fin m) (G F values d : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) d.castSucc).imp (.ex
    ((GraphSyntax.valueAt values.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
      (ForcingHS.hs actionFormula (paramsUp (paramsUp rho)) G.castSucc.castSucc
        (rho 6).castSucc.castSucc F.castSucc.castSucc (Fin.last (m+1))))))

def Admitted (env : Fin 7 → M.Carrier .set) (G F values d : M.Carrier .set) : Prop :=
  ∀ i, (Project.FirstOrderSemantics.reduct M).mem i d → ∃ name,
    (PureKuratowski.PairMember M i name values ∧
      ∀ other, PureKuratowski.PairMember M i other values → other = name) ∧
    ForcingHS.HS actionFormula env G (env 6) F name

private theorem edge_eq {m : Nat} (f x y : Fin m) :
    GraphSyntax.edge f x y = Source.SetLanguage.edge f x y := rfl

theorem admitted_semantics {m : Nat} (v : Fin m → M.Carrier .set) (rho : Fin 7 → Fin m)
    (G F values d : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (admitted rho G F values d) ↔
      Admitted (fun i => v (rho i)) (v G) (v F) (v values) (v d) := by
  simp only [admitted, Admitted, GraphSyntax.valueAt, edge_eq, Source.Formula.Realize,
    KuratowskiZF.source_edge (M := M), ForcingHS.hs_semantics (M := M),
    paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

def fixes {m : Nat} (rho : Fin 7 → Fin m) (G values d S : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) S.castSucc).iff
    ((Formula.mem (Fin.last m) G.castSucc).conj (.all (.all
      (((Formula.mem (Fin.last (m+1)).castSucc d.castSucc.castSucc.castSucc).conj
        (Source.SetLanguage.edge values.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc
          (Fin.last (m+2)))).imp
        (ForcingStabilizer.fixed actionFormula (paramsUp (paramsUp (paramsUp rho)))
          (rho 6).castSucc.castSucc.castSucc (Fin.last (m+2)) (Fin.last m).castSucc.castSucc))))))

def Fixes (env : Fin 7 → M.Carrier .set) (G values d S : M.Carrier .set) : Prop :=
  ∀ g, (Project.FirstOrderSemantics.reduct M).mem g S ↔
    (Project.FirstOrderSemantics.reduct M).mem g G ∧ ∀ i name,
      ((Project.FirstOrderSemantics.reduct M).mem i d ∧ PureKuratowski.PairMember M i name values) →
      Fixed actionFormula env (env 6) name g

theorem fixes_semantics {m : Nat} (v : Fin m → M.Carrier .set) (rho : Fin 7 → Fin m)
    (G values d S : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (fixes rho G values d S) ↔
      Fixes (fun i => v (rho i)) (v G) (v values) (v d) (v S) := by
  simp only [fixes, Fixes, Source.Formula.iff, Source.Formula.Realize, KuratowskiZF.source_edge (M := M),
    ForcingStabilizer.fixed_semantics (M := M), paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc]
  exact ⟨fun h g => ⟨(h g).1, (h g).2⟩, fun h g => ⟨(h g).mp, (h g).mpr⟩⟩

def stage {m : Nat} (rho : Fin 7 → Fin m) (I G F values d : Fin m) : Formula m :=
  (admitted rho G F values d).imp (.ex
    ((ForcingConjugationGraph.subgroup I.castSucc G.castSucc (Fin.last m)).conj
      ((Formula.mem (Fin.last m) F.castSucc).conj
        (fixes (paramsUp rho) G.castSucc values.castSucc d.castSucc (Fin.last m)))))

def Stage (env : Fin 7 → M.Carrier .set) (I G F values d : M.Carrier .set) : Prop :=
  Admitted env G F values d → ∃ S, ForcingConjugationGraph.Subgroup I G S ∧
    (Project.FirstOrderSemantics.reduct M).mem S F ∧ Fixes env G values d S

theorem stage_semantics {m : Nat} (v : Fin m → M.Carrier .set) (rho : Fin 7 → Fin m)
    (I G F values d : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (stage rho I G F values d) ↔
      Stage (fun i => v (rho i)) (v I) (v G) (v F) (v values) (v d) := by
  simp only [stage, Stage, Source.Formula.Realize, admitted_semantics (M := M), fixes_semantics (M := M),
    ForcingConjugationGraph.subgroup_semantics (M := M), paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

/-- The common stabilizer is obtained by induction in the model's omega.
The induction property is a fixed separation matrix on the value graph. -/
theorem closure (hM : FirstOrder.Theory.Models M nativeZF) {m : Nat}
    (v : Fin m → M.Carrier .set) (rho : Fin 7 → Fin m) (I K B w G F values : Fin m)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega (v w))
    (hp : Presentation (v (rho 0)) (v I) (v K) (v B) (v w)
      (v (rho 1)) (v (rho 2)) (v (rho 3)) (v (rho 4)) (v (rho 5)) (v (rho 6)))
    (hG : ForcingLabelPermutations.Carrier (v I) (v G))
    (hF : ForcingNormalFilter.Normal (v I) (v G) (v F)) :
    ∀ d, (Project.FirstOrderSemantics.reduct M).mem d (v w) →
      Stage (fun i => v (rho i)) (v I) (v G) (v F) (v values) d := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  let query := stage (paramsUp rho) I.castSucc G.castSucc F.castSucc values.castSucc (Fin.last m)
  apply hw.induction (Stage (fun i => v (rho i)) (v I) (v G) (v F) (v values))
  · have hSep := (GodelDefOutput.separation_semantics (Project.FirstOrderSemantics.reduct M).mem query).mp
      ((Translation.realizes_sentence M _).mp
        ((SeparationSyntax.source_separation query).semantically_entails M hM))
    obtain ⟨S, hS⟩ := hSep v (v w)
    refine ⟨S, fun d => (hS d).trans (and_congr_right (fun _ => ?_))⟩
    simpa only [query, paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc] using
      (stage_semantics (M := M) (Fin.lastCases d v) (paramsUp rho) I.castSucc G.castSucc F.castSucc
        values.castSucc (Fin.last m))
  · intro d empty _
    exact ⟨v G, ForcingSupportFilter.top_subgroup hM hG, hF.1,
      fun g => ⟨fun hg => ⟨hg, fun i _ hi => (empty i hi.1).elim⟩, And.left⟩⟩
  · intro d _ ih next hd names
    obtain ⟨S, hS, hSF, hfix⟩ := ih (fun i hi => names i ((hd i).mpr (Or.inl hi)))
    obtain ⟨name, hName, hHS⟩ := names d hd.predecessor_mem
    obtain ⟨T, hT, hTF⟩ := ForcingHS.symmetric_of_hs hHS
    have hTG := ForcingProductStabilizer.subgroup hM (fun i => v (rho i)) hp hG (ForcingHS.isName hHS) hT
    obtain ⟨U, hU⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) S T
    refine ⟨U, ForcingSupportIntersection.subgroup_intersection hM hG hS hTG hU,
      hF.2.2.1 S T U hSF hTF hU, fun g => ?_⟩
    constructor
    · intro hg
      obtain ⟨hgS, hgT⟩ := (hU g).mp hg
      obtain ⟨hgG, old⟩ := (hfix g).mp hgS
      refine ⟨hgG, fun i y hy => ?_⟩
      rcases (hd i).mp hy.1 with hi | hi
      · exact old i y ⟨hi, hy.2⟩
      · obtain rfl := (ModelTransfer.extensionality hM).eq_of_same_members i d hi
        obtain rfl := hName.2 y hy.2
        exact ((hT g).mp hgT).2
    · rintro ⟨hgG, fixed⟩
      exact (hU g).mpr ⟨(hfix g).mpr ⟨hgG, fun i y hy =>
        fixed i y ⟨(hd i).mpr (Or.inl hy.1), hy.2⟩⟩,
        (hT g).mpr ⟨hgG, fixed d name ⟨hd.predecessor_mem, hName.1⟩⟩⟩

end PPAC.Migration.ForcingInternalTupleStabilizer
