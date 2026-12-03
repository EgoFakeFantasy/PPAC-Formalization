import PPAC.Migration.CheckerTreeTheory
import PPAC.Migration.CheckerLogicalReflexivity

namespace PPAC.Migration.CheckerTreeBranches
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerTreeInduction CheckerOpenTruth CheckerLogicalValues
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

def rowAt {m} (k : Fin 27) (w q : Fin m) := (LogicalAllPatterns.patternNodes w q)[k.val]'k.isLt

def Row (w z c A : (V).Domain) (k : Fin 27) :=
  ∀ {m} (v : Fin m → (V).Domain) (W Z a q : Fin m) (ys : Fin 3 → (V).Domain), v W = w → v Z = z →
    ys 0 = v a → Head (M := M) 0 w ys (v q) → Source.Formula.Realize (V).mem v (rowAt k W q) →
    Sound (M := M) w z c A (v a) (ys 2)

theorem rows {w z c A Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q)
    (quant : ∀ k : Fin 27, 20 ≤ k.val → k.val < 26 → Row (M := M) w z c A k) (k : Fin 27) : Row (M := M) w z c A k := by
  intro m
  by_cases prop : k.val < 20
  · intro v W Z a q ys ew ze _ hd accept ty t ht
    subst w
    subst z
    exact CheckerPropositional.original hM v W Z a q ⟨k.val,prop⟩ ow ez accept hd ty mdl ((space t).mp ht)
  by_cases last : k = 26
  · subst k
    intro v W Z a q ys ew ze _ hd accept ty t ht
    subst w
    subst z
    exact CheckerLogicalReflexivity.rule26 hM v W Z a q ow ez accept hd ty mdl ((space t).mp ht)
  exact quant k (by omega) (by omega)

include hM in
theorem logical {w z c A} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (laws : ∀ k : Fin 27, Row (M := M) w z c A k) : Case (M := M) w z c A 0 := by
  intro m v W Z P xs ew ze ctor spec _
  let r := @HornBinderSyntax.old m 3
  let s := @HornBinderSyntax.slot m 3
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 3 spec
  have save (i : Fin m) : e (r i) = v i := keep i
  have eq := matched (M := M) hM (ew ▸ ow) (save W) (save P) (xs := xs) (ys := s) ctor matrix.2.1
  obtain ⟨q,head,logicalSpec⟩ := matrix.2.2
  let d := Fin.lastCases (motive := fun _ => (V).Domain) q e
  let old := @Fin.castSucc (m+3)
  let W' := old (r W)
  let Z' := old (r Z)
  let q' := Fin.last (m+3)
  let ys := ProofLogicalSyntax.queryFields (fun i => old (s i))
  have ew' : d W' = w := by simp only [W',old,d,Fin.lastCases_castSucc,save,ew]
  have ze' : d Z' = z := by simp only [Z',old,d,Fin.lastCases_castSucc,save,ze]
  have hd := (head_at d 0 W' ys q').mp head
  rw [ew'] at hd
  let E := SourceInterpretation.zf hM d
  have empty : Source.Formula.Realize (V).mem d (OmegaSyntax.empty Z') := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,ze'] using ez
  have localRows := SourceInterpretation.read d (.impE (.conjR (LogicalAllPatterns.node_iff E W' Z' q'
    (.hyp ((ConstructibleParameters.omega_at _ d W').mpr (ew' ▸ ow))) (.hyp empty))) (.hyp logicalSpec))
  obtain ⟨φ,hφ,yes⟩ := choice d _ localRows
  obtain ⟨i,hi,hEq⟩ := List.mem_iff_getElem.mp hφ
  let k : Fin 27 := ⟨i,hi⟩
  have accepted : Source.Formula.Realize (V).mem d (rowAt k W' q') := by
    change Source.Formula.Realize (V).mem d ((LogicalAllPatterns.patternNodes W' q')[i])
    rw [hEq]
    exact yes
  have use := laws k d W' Z' (old (s 0)) q' (d ∘ ys) ew' ze' rfl hd accepted
  have free : d (old (s 0)) = v (xs 0) := by simp only [old,d,Fin.lastCases_castSucc]; exact eq 0
  have form : (d ∘ ys) 2 = v (xs 1) := by
    change d (old (s 1)) = v (xs 1)
    simp only [old,d,Fin.lastCases_castSucc]
    exact eq 1
  rw [free,form] at use
  exact use

end PPAC.Migration.CheckerTreeBranches
