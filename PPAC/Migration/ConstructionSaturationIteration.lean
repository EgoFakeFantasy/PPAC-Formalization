/- Pinned CompleteRounds.Saturation.tower / ConstructionIteration.
The actual outer history operator, with the EXISTING initial/limit and the
trace-bearing complete-round successor. It is total and unique on ALL
internal set histories. Instantiate the original native ordinal recursor;
no host well-foundedness and no arbitrary supplied step/tower. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionSaturationIterationCases

namespace PPAC.Migration.ConstructionSaturationIteration
ppac_model M in_universe u
open ConstructionSaturationIterationCases (Context Case)
open ConstructionTowerValidity (Valid)
open ConstructionTowerCardinality (AllSmall)
set_option maxRecDepth 8192
variable {w Q R top D mul e mark H C zero one u K mu lengthBound S J output length history : M.Carrier .set}

def Good (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C mu lengthBound S J : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).IsOrdinal J ∧
  (Project.FirstOrderSemantics.reduct M).mem J lengthBound ∧
  Valid hM w Q R top D mul e mark H C J S ∧ AllSmall J S mu

def Operation (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu lengthBound S output : M.Carrier .set) : Prop :=
  (∃ J, Good hM w Q R top D mul e mark H C mu lengthBound S J ∧
    Case hM w Q R top D mul e mark H C zero one K mu J S output) ∨
  (¬ (∃ J, Good hM w Q R top D mul e mark H C mu lengthBound S J)) ∧ output = zero

theorem total_unique (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    (S : M.Carrier .set) :
    ∃ output, Operation hM w Q R top D mul e mark H C zero one K mu lengthBound S output ∧
      ∀ other, Operation hM w Q R top D mul e mark H C zero one K mu lengthBound S other → other = output := by
  classical
  by_cases hGood : ∃ J, Good hM w Q R top D mul e mark H C mu lengthBound S J
  · obtain ⟨J,hJ,hBound,hV,hSmall⟩ := hGood
    obtain ⟨out,hCase⟩ := ConstructionSaturationIterationCases.case_exists hM hOrder hChoice hCtx hJ hV hSmall
    refine ⟨out,Or.inl ⟨J,⟨hJ,hBound,hV,hSmall⟩,hCase⟩,?_⟩
    intro other hOther
    rcases hOther with ⟨L,hL,hCase'⟩ | ⟨hn,_⟩
    · have hLV := hL.2.2.1
      have eq := ConstructionTowerIteration.length_unique hM hLV.1.1 hV.1.1
      subst L
      have hCtxCopy := hCtx
      obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := hCtxCopy
      exact ConstructionSaturationIterationCases.case_unique hM hOrder hJ hz hV hCase' hCase
    · exact False.elim (hn ⟨J,hJ,hBound,hV,hSmall⟩)
  · refine ⟨zero,Or.inr ⟨hGood,rfl⟩,?_⟩
    intro other hOther
    rcases hOther with ⟨J,hJ,_⟩ | ⟨_,he⟩
    · exact False.elim (hGood ⟨J,hJ⟩)
    · exact he

theorem valid_step (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    (hGood : Good hM w Q R top D mul e mark H C mu lengthBound S J)
    (hOp : Operation hM w Q R top D mul e mark H C zero one K mu lengthBound S output) :
    Case hM w Q R top D mul e mark H C zero one K mu J S output ∧
      ∃ next S', ConstructionTowerAppend.Append J S output next S' ∧
        Valid hM w Q R top D mul e mark H C next S' ∧ AllSmall next S' mu := by
  rcases hOp with ⟨L,hL,hCase⟩ | ⟨hn,_⟩
  · have hLV := hL.2.2.1
    have hJV := hGood.2.2.1
    have eq := ConstructionTowerIteration.length_unique hM hLV.1.1 hJV.1.1
    subst L
    exact ⟨hCase,ConstructionSaturationIterationCases.case_continues hM hOrder hChoice hCtx
      hGood.1 hGood.2.1 hGood.2.2.1 hGood.2.2.2 hCase⟩
  · exact False.elim (hn ⟨J,hGood⟩)

def good {m : Nat} (w Q R top D mul e mark H C mu lengthBound S J : Fin m) : Project.Formula 1 m :=
  (.conj (Project.Formula.isOrdinal (.bound J)) (.conj (.mem (.bound J) (.bound lengthBound)) (.conj
  (ConstructionTowerValidity.valid w Q R top D mul e mark H C J S) (ConstructionTowerCardinality.allSmall J
  S mu))))

interpret_project_formula good {m} (w Q R top D mul e mark H C mu lengthBound S J) ↔ Good hM
  closed_with [Project.Formula.isOrdinal, ConstructionTowerValidity.valid_freeClosed,
    ConstructionTowerCardinality.allSmall_freeClosed]
  interpreted_with [Project.Formula.satisfies_isOrdinal_iff, ConstructionTowerValidity.valid_semantics hM,
    ConstructionTowerCardinality.allSmall_semantics hM]


def operation {m : Nat} (w Q R top D mul e mark H C zero one K mu lengthBound S output : Fin m) : Project.Formula 1 m :=
  (.disj (.existsE (.conj (good w.succ Q.succ R.succ top.succ D.succ mul.succ e.succ mark.succ H.succ C.succ
  mu.succ lengthBound.succ S.succ (0 : Fin (m+1))) (ConstructionSaturationIterationCases.caseValue w.succ
  Q.succ R.succ top.succ D.succ mul.succ e.succ mark.succ H.succ C.succ zero.succ one.succ K.succ mu.succ (0
  : Fin (m+1)) S.succ output.succ))) (.conj (.neg (.existsE (good w.succ Q.succ R.succ top.succ D.succ
  mul.succ e.succ mark.succ H.succ C.succ mu.succ lengthBound.succ S.succ (0 : Fin (m+1)))))
  (Project.Formula.extensionalEq (.bound output) (.bound zero))))

interpret_project_formula operation {m} (w Q R top D mul e mark H C zero one K mu lengthBound S output) ↔ Operation hM
  closed_with [good_freeClosed, ConstructionSaturationIterationCases.caseValue_freeClosed,
    Project.Formula.extensionalEq]
  interpreted_with [good_semantics hM, ConstructionSaturationIterationCases.caseValue_semantics hM,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM)]


def operatorSchema : Project.BinarySchema 15 where
  body := operation 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 1 0
  freeClosed := operation_freeClosed ..

def operatorEnv (w Q R top D mul e mark H C zero one K mu lengthBound : M.Carrier .set) :
    SetTheory.Env (Project.FirstOrderSemantics.reduct M) 15 where
  bound := fun i => match i.val with
    | 0 => w
    | 1 => Q
    | 2 => R
    | 3 => top
    | 4 => D
    | 5 => mul
    | 6 => e
    | 7 => mark
    | 8 => H
    | 9 => C
    | 10 => zero
    | 11 => one
    | 12 => K
    | 13 => mu
    | _ => lengthBound
  free := fun _ => zero


theorem schema_semantics (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu lengthBound S output : M.Carrier .set) :
    operatorSchema.denote (operatorEnv w Q R top D mul e mark H C zero one K mu lengthBound) S output ↔
      Operation hM w Q R top D mul e mark H C zero one K mu lengthBound S output :=
  operation_semantics hM (((operatorEnv w Q R top D mul e mark H C zero one K mu lengthBound).push S).push output)
    2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 1 0

theorem class_function (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound) :
    (Project.FirstOrderSemantics.reduct M).IsClassFunctionOnTransfiniteSequences
      (KuratowskiZF.interpretation hM)
      (operatorSchema.denote (operatorEnv w Q R top D mul e mark H C zero one K mu lengthBound)) := by
  intro history _
  obtain ⟨out,hOp,hUnique⟩ := total_unique hM hOrder hChoice hCtx history
  exact ⟨out,(schema_semantics hM w Q R top D mul e mark H C zero one K mu lengthBound history out).mpr hOp,
    fun other hOther => hUnique other ((schema_semantics hM w Q R top D mul e mark H C zero one K mu lengthBound history other).mp hOther)⟩

def Recursive (hM : FirstOrder.Theory.Models M nativeZF)
    (w Q R top D mul e mark H C zero one K mu lengthBound length history : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).IsRecursiveSequence (KuratowskiZF.interpretation hM)
    (Operation hM w Q R top D mul e mark H C zero one K mu lengthBound) history length

theorem recursive_exists (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    (hCtx : Context hM w Q R top D mul e mark H C zero one u K mu lengthBound)
    {length : M.Carrier .set} (hLength : (Project.FirstOrderSemantics.reduct M).IsOrdinal length) :
    ∃ history, Recursive hM w Q R top D mul e mark H C zero one K mu lengthBound length history := by
  obtain ⟨history,hSequence,hRecursion⟩ := ZF.recursiveSequence_exists
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM)
    (operatorEnv w Q R top D mul e mark H C zero one K mu lengthBound) operatorSchema (class_function hM hOrder hChoice hCtx) hLength
  refine ⟨history,hSequence,?_⟩
  intro index hi value hv
  obtain ⟨restriction,hr,hop⟩ := hRecursion index hi value hv
  exact ⟨restriction,hr,(schema_semantics hM w Q R top D mul e mark H C zero one K mu lengthBound restriction value).mp hop⟩



def recursive {m : Nat} (w Q R top D mul e mark H C zero one K mu lengthBound length history : Fin m) : Project.Formula 1 m :=
  (.conj (Project.Formula.isSequenceOfLength PureKuratowskiProject.convention (.bound history) (.bound
  length)) (.forallE (.imp (.mem (.bound (0 : Fin (m+1))) (.bound length.succ)) (.forallE (.imp
  (ProjectSyntax.encode id (Source.SetLanguage.edge history.succ.succ (1 : Fin (m+2)) (0 : Fin (m+2))))
  (.existsE (.conj (Project.Formula.isRestriction PureKuratowskiProject.convention (.bound (0 : Fin (m+3)))
  (.bound history.succ.succ.succ) (.bound (2 : Fin (m+3)))) (operation w.succ.succ.succ Q.succ.succ.succ
  R.succ.succ.succ top.succ.succ.succ D.succ.succ.succ mul.succ.succ.succ e.succ.succ.succ
  mark.succ.succ.succ H.succ.succ.succ C.succ.succ.succ zero.succ.succ.succ one.succ.succ.succ
  K.succ.succ.succ mu.succ.succ.succ lengthBound.succ.succ.succ (0 : Fin (m+3)) (1 : Fin (m+3))))))))))

interpret_project_formula recursive {m} (w Q R top D mul e mark H C zero one K mu lengthBound length history) ↔ Recursive hM
  closed_with [ProjectSyntax.freeClosed, Project.Formula.isSequenceOfLength_freeClosed,
    Project.Formula.isRestriction_freeClosed, operation_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    Project.Formula.satisfies_isSequenceOfLength_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isRestriction_iff (KuratowskiZF.interpretation hM), operation_semantics hM,
    Structure.IsRecursiveSequence, Structure.ObeysRecursion]



end PPAC.Migration.ConstructionSaturationIteration
