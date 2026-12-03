/- Pinned BlockIndex.cut_bot/inner_limit/outer_limit and flatten continuity.
Use actual dependent-index data and its already proved Cover facts. Native
ordinal classification supplies limit cases; actual range continuity supplies
strictly earlier cuts. No new order, recursion, limit object or proof kernel. -/
import PPAC.Migration.ConstructionBlockCuts
import PPAC.Migration.ConstructionBlockContinuity

namespace PPAC.Migration.ConstructionCutLimits
ppac_model M in_universe u
open ConstructionBlockCuts (Cut AllSuccessors)
open ConstructionBlockIndex (Data)
open ConstructionFirstAppearance (Cover At)
open ForcingWithTopCarrier (Empty)
open ForcingConditionGraphs (function_input)
set_option maxRecDepth 8192

def Bottom (zero I R bottom : M.Carrier .set) : Prop :=
  Cut zero zero bottom ∧ (Project.FirstOrderSemantics.reduct M).mem bottom I ∧
    ∀ c, (Project.FirstOrderSemantics.reduct M).mem c I → bottom = c ∨ PureKuratowski.PairMember M bottom c R

def LimitCut (I R bottom c : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem c I ∧ c ≠ bottom ∧ ¬ ∃ b, Cover I R b c

def Cases (kappa Indices zero c : M.Carrier .set) : Prop :=
  Empty (M := M) c ∨ ∃ i J j,
    (Project.FirstOrderSemantics.reduct M).mem i kappa ∧ PureKuratowski.PairMember M i J Indices ∧
    (Project.FirstOrderSemantics.reduct M).mem j J ∧ Cut i j c ∧
    ((Project.FirstOrderSemantics.reduct M).IsLimitOrdinal j ∨
      j = zero ∧ (Project.FirstOrderSemantics.reduct M).IsLimitOrdinal i)

theorem ordinal_limit (hM : FirstOrder.Theory.Models M nativeZF)
    {a zero : M.Carrier .set} (ha : (Project.FirstOrderSemantics.reduct M).IsOrdinal a)
    (hz : Empty (M := M) zero) (hne : a ≠ zero)
    (hno : ¬ ∃ b, (Project.FirstOrderSemantics.reduct M).SuccessorOf a b) :
    (Project.FirstOrderSemantics.reduct M).IsLimitOrdinal a := by
  rcases ha.classify (ModelTransfer.extensionality hM) with he | ⟨b,_,hs⟩ | hl
  · exact (hne (ForcingWithTopCarrier.empty_unique hM he hz)).elim
  · exact (hno ⟨b,hs⟩).elim
  · exact hl

/-- The literal initial cut and its leastness in the SAME actual index. -/
theorem exists_bottom (hM : FirstOrder.Theory.Models M nativeZF)
    {kappa traces Indices A r I R zero : M.Carrier .set}
    (hk : (Project.FirstOrderSemantics.reduct M).IsOrdinal kappa)
    (hd : Data hM kappa traces Indices A r I R)
    (hall : AllSuccessors kappa traces Indices I R zero)
    (hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i kappa) :
    ∃ bottom, Bottom zero I R bottom := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨_,_,_,_,_,hz,_,_,_⟩ := hall i hi
  have hkp := ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  have hzK := Structure.IsOrdinal.empty_mem_of_nonempty hkp hk ⟨i,hi⟩ hz
  obtain ⟨J,last,_,hJ,_,_,hzJ,_,_⟩ := hall zero hzK
  obtain ⟨bottom,hbI,hb⟩ := ConstructionBlockCuts.exists_cut hM hd hJ hzJ
  refine ⟨bottom,hb,hbI,?_⟩
  intro c hcI
  have hdCopy := hd
  obtain ⟨_,_,hA,_,_,hI,_,hR⟩ := hdCopy
  rcases (hI c).mp hcI with he | ⟨p,hp,hsc⟩
  · obtain ⟨q,_,hsb⟩ := hb
    exact Or.inr ((hR bottom c).mpr ⟨hbI,hcI,Or.inl ⟨ForcingWithTopCarrier.single_nonempty hsb,he⟩⟩)
  · obtain ⟨k,L,l,hkK,hL,hl,hcode⟩ := (hA p).mp hp
    have hc : Cut k l c := ⟨p,hcode,hsc⟩
    classical
    by_cases ek : k = zero
    · subst k
      by_cases el : l = zero
      · subst l
        exact Or.inl (ConstructionBlockCuts.cut_unique hM hb hc)
      · have hzl := Structure.IsOrdinal.empty_mem_of_nonempty hkp ((hd.2.1.2 zero L hL).mem hl)
          (ConstructionTowerIterationCases.nonzero_nonempty hM hz el) hz
        exact Or.inr ((ConstructionBlockCuts.cut_lt hM hd hb hc hbI hcI).mpr (Or.inr ⟨rfl,hzl⟩))
    · have hzk := Structure.IsOrdinal.empty_mem_of_nonempty hkp (hk.mem hkK)
        (ConstructionTowerIterationCases.nonzero_nonempty hM hz ek) hz
      exact Or.inr ((ConstructionBlockCuts.cut_lt hM hd hb hc hbI hcI).mpr (Or.inl hzk))

theorem inner_limit (hM : FirstOrder.Theory.Models M nativeZF)
    {kappa traces Indices A r I R zero i J j c : M.Carrier .set}
    (hk : (Project.FirstOrderSemantics.reduct M).IsOrdinal kappa)
    (hd : Data hM kappa traces Indices A r I R)
    (hall : AllSuccessors kappa traces Indices I R zero)
    (hJ : PureKuratowski.PairMember M i J Indices)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j J) (hc : Cut i j c)
    (hne : j ≠ zero) (hno : ¬ ∃ b, Cover I R b c) :
    (Project.FirstOrderSemantics.reduct M).IsLimitOrdinal j := by
  obtain ⟨_,_,_,_,_,hz,_,_,_⟩ := hall i (function_input hd.2.1.1 hJ)
  exact ordinal_limit hM ((hd.2.1.2 i J hJ).mem hj) hz hne
    (ConstructionBlockCuts.inner_no_predecessor hM hk hd hJ hj hc hno)

theorem outer_limit (hM : FirstOrder.Theory.Models M nativeZF)
    {kappa traces Indices I R zero i c bottom : M.Carrier .set}
    (hk : (Project.FirstOrderSemantics.reduct M).IsOrdinal kappa)
    (hall : AllSuccessors kappa traces Indices I R zero)
    (hb : Bottom zero I R bottom)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i kappa) (hc : Cut i zero c)
    (hl : LimitCut I R bottom c) :
    (Project.FirstOrderSemantics.reduct M).IsLimitOrdinal i := by
  obtain ⟨_,_,_,_,_,hz,_,_,_⟩ := hall i hi
  have hne : i ≠ zero := by
    intro he
    subst i
    exact hl.2.1 (ConstructionBlockCuts.cut_unique hM hc hb.1)
  exact ordinal_limit hM (hk.mem hi) hz hne
    (ConstructionBlockCuts.outer_no_predecessor hM hk hall hi hc hl.2.2)

/-- Every noninitial predecessor-free index is the final top, an inner
limit, or a zero-position cut at an outer limit. -/
theorem classify (hM : FirstOrder.Theory.Models M nativeZF)
    {kappa traces Indices A r I R zero bottom c : M.Carrier .set}
    (hk : (Project.FirstOrderSemantics.reduct M).IsOrdinal kappa)
    (hd : Data hM kappa traces Indices A r I R)
    (hall : AllSuccessors kappa traces Indices I R zero)
    (hb : Bottom zero I R bottom) (hl : LimitCut I R bottom c) : Cases kappa Indices zero c := by
  have hdCopy := hd
  obtain ⟨_,_,hA,_,_,hI,_,_⟩ := hdCopy
  rcases (hI c).mp hl.1 with he | ⟨p,hp,hsc⟩
  · exact Or.inl he
  · obtain ⟨i,J,j,hi,hJ,hj,hcode⟩ := (hA p).mp hp
    have hc : Cut i j c := ⟨p,hcode,hsc⟩
    refine Or.inr ⟨i,J,j,hi,hJ,hj,hc,?_⟩
    classical
    by_cases he : j = zero
    · subst j
      exact Or.inr ⟨rfl,outer_limit hM hk hall hb hi hc hl⟩
    · exact Or.inl (inner_limit hM hk hd hall hJ hj hc he hl.2.2)

/-- Construct the bottom and full classifier from the actual Family. -/
theorem construction (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q values top zero one K mu history F kappa traces Indices A r I R : M.Carrier .set}
    (hk : (Project.FirstOrderSemantics.reduct M).IsOrdinal kappa)
    (hf : ConstructionBlockTraces.Family hM w Q values top zero one K mu history F kappa traces)
    (hd : Data hM kappa traces Indices A r I R)
    (hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i kappa) :
    ∃ bottom, Bottom zero I R bottom ∧ AllSuccessors kappa traces Indices I R zero ∧
      ∀ c, LimitCut I R bottom c → Cases kappa Indices zero c := by
  have hall := ConstructionBlockCuts.all_successors hM hk hf hd
  obtain ⟨bottom,hb⟩ := exists_bottom hM hk hd hall hne
  exact ⟨bottom,hb,hall,fun _ hl => classify hM hk hd hall hb hl⟩

def cases {m : Nat} (kappa Indices zero c : Fin m) : Project.Formula 1 m :=
  (.disj (ProjectSyntax.encode id (ForcingWithTopCarrier.empty c)) (.existsE (.existsE (.existsE (.conj (.mem
  (.bound 2) (.bound kappa.succ.succ.succ)) (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge
  Indices.succ.succ.succ 2 1)) (.conj (.mem (.bound 0) (.bound 1)) (.conj (ConstructionBlockCuts.cut 2 0
  c.succ.succ.succ) (.disj (Project.Formula.isLimitOrdinal (.bound 0)) (.conj (Project.Formula.extensionalEq
  (.bound 0) (.bound zero.succ.succ.succ)) (Project.Formula.isLimitOrdinal (.bound 2))))))))))))

end PPAC.Migration.ConstructionCutLimits
