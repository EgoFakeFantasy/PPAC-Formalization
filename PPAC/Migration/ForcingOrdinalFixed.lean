/- Pinned OrdinalCodes.FixedName.collect, selectedRankFixed,
selectedRank_fixed and selectionType_fixed. Consumes the SAME actual
internal rank graph and the existing collected HS/fixed producers. -/
import PPAC.Migration.ForcingOrdinalRanks
import PPAC.Migration.ForcingCollectedHS

namespace PPAC.Migration.ForcingOrdinalFixed
ppac_model M in_universe u
open Source (Formula)
open ReplacementPredicates (paramsUp rel)
open ForcingMapConditions (MapRel)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingCollectedName (Collected)
open ForcingStabilizer (Action)
set_option maxRecDepth 8192

def Fixed (v : Fin 7 → M.Carrier .set) (G F H name : M.Carrier .set) : Prop :=
  ForcingHS.HS actionFormula v G (v 6) F name ∧ ∀ g,
    (Project.FirstOrderSemantics.reduct M).mem g H → ∀ a,
    MapRel actionFormula v g a → Action (v 6) a name name

def fixed {m : Nat} (ra : Fin 7 → Fin m) (G F H name : Fin m) : Formula m :=
  (ForcingHS.hs actionFormula ra G (ra 6) F name).conj (.all
    ((Formula.mem (Fin.last m) H.castSucc).imp (.all
      ((rel actionFormula (paramsUp (paramsUp ra)) (Fin.last m).castSucc (Fin.last (m+1))).imp
        (ForcingStabilizer.action (ra 6).castSucc.castSucc (Fin.last (m+1))
          name.castSucc.castSucc name.castSucc.castSucc)))))

theorem fixed_semantics {m : Nat} (env : Fin m → M.Carrier .set) (ra : Fin 7 → Fin m)
    (G F H name : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (fixed ra G F H name) ↔
      Fixed (fun i => env (ra i)) (env G) (env F) (env H) (env name) := by
  simp only [fixed,Fixed,Formula.Realize,ForcingHS.hs_semantics (M := M),
    ForcingMapConditions.rel_semantics (M := M),ForcingStabilizer.action_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

def FixedAt (v : Fin 7 → M.Carrier .set) (G F H history i : M.Carrier .set) : Prop :=
  ∀ name, PureKuratowski.PairMember M i name history → Fixed v G F H name

def fixedAt {m : Nat} (ra : Fin 7 → Fin m) (G F H history i : Fin m) : Formula m :=
  .all ((Source.SetLanguage.edge history.castSucc i.castSucc (Fin.last m)).imp
    (fixed (paramsUp ra) G.castSucc F.castSucc H.castSucc (Fin.last m)))

theorem fixedAt_semantics {m : Nat} (env : Fin m → M.Carrier .set) (ra : Fin 7 → Fin m)
    (G F H history i : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (fixedAt ra G F H history i) ↔
      FixedAt (fun j => env (ra j)) (env G) (env F) (env H) (env history) (env i) := by
  simp only [fixedAt,FixedAt,Formula.Realize,KuratowskiZF.source_edge,fixed_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

def FixedFamily (v : Fin 7 → M.Carrier .set) (G F H J history : M.Carrier .set) : Prop :=
  ∀ i, (Project.FirstOrderSemantics.reduct M).mem i J → FixedAt v G F H history i

def fixedFamily {m : Nat} (ra : Fin 7 → Fin m) (G F H J history : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) J.castSucc).imp
    (fixedAt (paramsUp ra) G.castSucc F.castSucc H.castSucc history.castSucc (Fin.last m)))

theorem fixedFamily_semantics {m : Nat} (env : Fin m → M.Carrier .set) (ra : Fin 7 → Fin m)
    (G F H J history : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (fixedFamily ra G F H J history) ↔
      FixedFamily (fun j => env (ra j)) (env G) (env F) (env H) (env J) (env history) := by
  simp only [fixedFamily,FixedFamily,Formula.Realize,fixedAt_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]

/-- Source hR: the index stays literally fixed; only its condition moves. -/
def Invariant {n : Nat} (R : Formula (n+2)) (env : Fin n → M.Carrier .set)
    (v : Fin 7 → M.Carrier .set) (H X : M.Carrier .set) : Prop :=
  ∀ g a i p q, (Project.FirstOrderSemantics.reduct M).mem g H →
    MapRel actionFormula v g a → (Project.FirstOrderSemantics.reduct M).mem i X →
    (Project.FirstOrderSemantics.reduct M).mem p (v 6) → PureKuratowski.PairMember M p q a →
    MapRel R env i p → MapRel R env i q

/-- Exact use of FixedName.collect: same index, same child, moved condition. -/
theorem collected_fixed (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (R : Formula (n+2)) (env : Fin n → M.Carrier .set) (v : Fin 7 → M.Carrier .set)
    {I K B w G F H J history name : M.Carrier .set}
    (hp : Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingNormalFilter.Normal I G F)
    (hH : ForcingConjugationGraph.Subgroup I G H)
    (hHF : (Project.FirstOrderSemantics.reduct M).mem H F)
    (hFamily : FixedFamily v G F H J history) (hInvariant : Invariant R env v H J)
    (hn : Collected R env J history (v 6) name) : Fixed v G F H name := by
  have hHS : ForcingCollectedHS.FamilyHS v G (v 6) F J history :=
    fun i child hi hic => (hFamily i hi child hic).1
  have hPerm := (ForcingCollectedHS.indexed_permutes_iff hM R env v H J history).mp (by
    intro g hg a hga i child p hi hic hp hR
    have ha := ForcingProductFamily.action_permutation ((mapRel_action v g a).mp hga)
    obtain ⟨q,hpq,_⟩ := ha.1.1.2 p hp
    exact ⟨i,child,q,hi,hic,hInvariant g a i p q hg hga hi hp hpq hR,
      (hFamily i hi child hic).2 g hg a hga,hpq⟩)
  exact ⟨ForcingCollectedHS.collect_HS hM R env v hp hG hF hH hHF hHS hPerm hn,
    fun g hg a hga => ForcingCollectedHS.fixed hM R env v hp hG hH hHS hPerm hn hg hga⟩

/-- The accepted rank equation IS the existing collect on the internal predecessor set. -/
theorem rank_collected (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {R : Formula (n+2)} {env : Fin n → M.Carrier .set}
    {X order P history a value J : M.Carrier .set}
    (hRanks : ForcingOrdinalRanks.Ranks R env X order P history)
    (ha : (Project.FirstOrderSemantics.reduct M).mem a X)
    (hav : PureKuratowski.PairMember M a value history)
    (hJ : (Project.FirstOrderSemantics.reduct M).IsPredecessorSet
      (KuratowskiZF.interpretation hM) J order X a) : Collected R env J history P value := by
  intro z
  rw [hRanks.2 a value ha hav z]
  constructor
  · rintro ⟨child,p,⟨hp,b,hb,hba,hbc,hR⟩,hc⟩
    exact ⟨child,p,⟨hp,b,(hJ b).mpr ⟨hb,hba⟩,hbc,hR⟩,hc⟩
  · rintro ⟨child,p,⟨hp,b,hb,hbc,hR⟩,hc⟩
    exact ⟨child,p,⟨hp,b,((hJ b).mp hb).1,((hJ b).mp hb).2,hbc,hR⟩,hc⟩

theorem ranks_fixed (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (R : Formula (n+2)) (env : Fin n → M.Carrier .set) (v : Fin 7 → M.Carrier .set)
    {I K B w G F H X order history : M.Carrier .set}
    (hp : Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingNormalFilter.Normal I G F)
    (hH : ForcingConjugationGraph.Subgroup I G H)
    (hHF : (Project.FirstOrderSemantics.reduct M).mem H F)
    (hInvariant : Invariant R env v H X)
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder
      (KuratowskiZF.interpretation hM) order X)
    (hRanks : ForcingOrdinalRanks.Ranks R env X order (v 6) history) :
    FixedFamily v G F H X history := by
  let inputs : Fin 11 → M.Carrier .set := Fin.lastCases history (Fin.lastCases H (Fin.lastCases F (Fin.lastCases G v)))
  let query : Formula 12 := (fixedAt (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) 7 8 9 10 11).imp .bot
  have hq : ∀ a, Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
      (Fin.lastCases a inputs) query ↔ ¬ FixedAt v G F H history a := by
    intro a
    simp only [query,Formula.Realize,fixedAt_semantics (M := M),inputs,Fin.lastCases_castSucc]
    rfl
  have hsep := (GodelDefOutput.separation_semantics (Project.FirstOrderSemantics.reduct M).mem query).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation query).semantically_entails M hM))
  obtain ⟨bad,hBad⟩ := hsep inputs X
  apply hOrder.induction (ModelTransfer.extensionality hM) (FixedAt v G F H history)
    ⟨bad,fun a => (hBad a).trans (and_congr Iff.rfl (hq a))⟩
  intro a ha ih value hav
  obtain ⟨J,hJ⟩ := ZF.exists_wellOrderPredecessorSet (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) order X a
  apply collected_fixed hM R env v hp hG hF hH hHF
    (fun b hb => ih b ((hJ b).mp hb).1 ((hJ b).mp hb).2)
    (fun g act i p q hg hga hi hp hpq hR => hInvariant g act i p q hg hga ((hJ i).mp hi).1 hp hpq hR)
    (rank_collected hM hRanks ha hav hJ)

/-- Joint source construction: all ranks and the total type share H literally. -/
theorem exists_fixed_ranks (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (R : Formula (n+2)) (env : Fin n → M.Carrier .set) (v : Fin 7 → M.Carrier .set)
    {I K B w G F H X order : M.Carrier .set}
    (hp : Presentation (v 0) I K B w (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (hG : ForcingLabelPermutations.Carrier I G) (hF : ForcingNormalFilter.Normal I G F)
    (hH : ForcingConjugationGraph.Subgroup I G H)
    (hHF : (Project.FirstOrderSemantics.reduct M).mem H F)
    (hInvariant : Invariant R env v H X)
    (hOrder : (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder
      (KuratowskiZF.interpretation hM) order X) :
    ∃ history selection, ForcingOrdinalRanks.Ranks R env X order (v 6) history ∧
      Collected R env X history (v 6) selection ∧ FixedFamily v G F H X history ∧ Fixed v G F H selection := by
  obtain ⟨history,selection,hr,hs,_,_⟩ := ForcingOrdinalRanks.ranks_and_type_exists hM R env (v 6) hOrder
  have hf := ranks_fixed hM R env v hp hG hF hH hHF hInvariant hOrder hr
  exact ⟨history,selection,hr,hs,hf,collected_fixed hM R env v hp hG hF hH hHF hf hInvariant hs⟩

end PPAC.Migration.ForcingOrdinalFixed
