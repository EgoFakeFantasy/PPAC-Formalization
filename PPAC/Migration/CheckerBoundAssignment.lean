import PPAC.Migration.CheckerNamedOpening
import PPAC.Migration.CheckerAtomEvaluation
import PPAC.Migration.HenkinNameList

namespace PPAC.Migration.CheckerBoundAssignment
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinIndex HenkinCongruence
open CheckerNamedOpening (NamedField Column push)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- Reverse exactly the internally finite parameter prefix. Entries at every
other index of the ambient omega are copied from the same assignment. -/
theorem reverse {w n f L} (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem n w)
    (fn : (V).IsSetFunctionFromTo I f w L) :
    ∃ r, (V).IsSetFunctionFromTo I r w L ∧
      (∀ i, (V).mem i n → ∀ j, Index (M := M) w i n j → ∀ x, (V).PairMember I i x r ↔ (V).PairMember I j x f) ∧
      ∀ i, (V).mem i w → ¬ (V).mem i n → ∀ x, (V).PairMember I i x r ↔ (V).PairMember I i x f := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let env : Env V 3 := ((⟨fun _ => w,fun _ => w⟩ : Env V 1).push n).push f
  let schema : Project.BinarySchema 3 := ⟨.disj (.conj (.mem (.bound 1) (.bound 3))
      (.existsE (.conj (index_m 5 2 4 0) (Project.Formula.orderedPairMem PureKuratowskiProject.convention .newest (.bound 1) (.bound 3)))))
      (.conj (.neg (.mem (.bound 1) (.bound 3))) (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound 2))),
    by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  have read (i x : (V).Domain) : schema.denote env i x ↔
      ((V).mem i n ∧ ∃ j, Index (M := M) w i n j ∧ (V).PairMember I j x f) ∨ (¬ (V).mem i n ∧ (V).PairMember I i x f) := by
    simp only [schema,Project.BinarySchema.denote,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_neg_iff,
      index_at hM,Project.Formula.satisfies_orderedPairMem_iff I]
    rfl
  have atIndex {i j x} (hi : (V).mem i n) (idx : Index (M := M) w i n j) :
      schema.denote env i x ↔ (V).PairMember I j x f := by
    refine (read i x).trans ⟨?_,fun edge => Or.inl ⟨hi,j,idx,edge⟩⟩
    rintro (⟨_,k,ik,edge⟩ | ⟨no,_⟩)
    · exact HenkinIndex.unique hM ow ((hw.isOrdinal zf).transitive n nw i hi) ik idx ▸ edge
    · exact False.elim (no hi)
  have outside {i x} (hi : ¬ (V).mem i n) : schema.denote env i x ↔ (V).PairMember I i x f := by
    rw [read]
    exact ⟨fun h => h.elim (fun h => False.elim (hi h.1)) And.right, fun edge => Or.inr ⟨hi,edge⟩⟩
  obtain ⟨r,rf,edges⟩ := ZF.exists_setFunctionFromTo_of_denote (target := L) zf I schema env (source := w) (by
    intro i iw
    by_cases hi : (V).mem i n
    · obtain ⟨j,idx⟩ := exists_index hM ow nw hi
      obtain ⟨x,_,edge⟩ := fn.2.2 j idx.1
      exact ⟨x,(atIndex hi idx).mpr edge⟩
    · obtain ⟨x,_,edge⟩ := fn.2.2 i iw
      exact ⟨x,(outside hi).mpr edge⟩) (by
    intro i _ x y hx hy
    by_cases hi : (V).mem i n
    · obtain ⟨j,idx⟩ := exists_index hM ow nw hi
      exact fn.1.2 _ _ _ ((atIndex hi idx).mp hx) ((atIndex hi idx).mp hy)
    · exact fn.1.2 _ _ _ ((outside hi).mp hx) ((outside hi).mp hy)) (by
    intro i x _ hx
    rcases (read i x).mp hx with ⟨_,j,_,edge⟩ | ⟨_,edge⟩
    · exact fn.output_mem_of_pairMember edge
    · exact fn.output_mem_of_pairMember edge)
  refine ⟨r,rf,fun i hi j idx x => (edges i x).trans ?_,fun i iw hi x => (edges i x).trans ?_⟩
  · exact ⟨fun h => (atIndex hi idx).mp h.2,fun edge => ⟨(hw.isOrdinal zf).transitive n nw i hi,(atIndex hi idx).mpr edge⟩⟩
  · exact ⟨fun h => (outside hi).mp h.2,fun edge => ⟨iw,(outside hi).mpr edge⟩⟩

/-- Agreement between the original program's numerical assignment and the
names supplied to a closed forcing query, with the actual de Bruijn order. -/
def Assigned (w E width f : (V).Domain) (names : (V).Domain → (V).Domain → Prop) :=
  ∀ pos, (V).mem pos width → ∀ i, Index (M := M) w pos width i → ∀ value, (V).PairMember I pos value f →
    ∃ c, (V).mem c w ∧ (V).PairMember I c value E ∧ names i c

/-- Read the representatives through the actual bound column used in a closed query. -/
theorem Assigned.to_column {w E n f b D names} (h : Assigned hM w E n f names)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (nw : (V).mem n w)
    (col : Column (M := M) w n b D names) : Assigned hM w E n f (NamedField (M := M) w b D) := by
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  intro pos hi i idx x hit
  obtain ⟨c,cw,eqr,atName⟩ := h pos hi i idx x hit
  have pw := (hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive n nw pos hi
  exact ⟨c,cw,eqr,col i (HenkinIndex.bound hM ow pw idx) c cw atName⟩

theorem initial {w z F H P T X E R K B n count f r base D L}
    (d : Data hM w z F H P T X E R) (quot : HenkinQuotient.Presentation hM X E R K B)
    (nw : (V).mem n w) (cover : (V).MemberSubset n count)
    (inK : ∀ x, (V).mem x L → (V).mem x K) (fn : (V).IsSetFunctionFromTo I f w L)
    (flip : ∀ i, (V).mem i n → ∀ j, Index (M := M) w i n j → ∀ x, (V).PairMember I i x r → (V).PairMember I j x f)
    (fields : ∀ i, (V).mem i count → ∀ t, HenkinNameList.Field (M := M) w D i t ↔
      ∃ a, (V).PairMember I i a f ∧ NameTerm (M := M) w a base t) :
    Assigned hM w E n r (NamedField (M := M) w base D) := by
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  intro pos range i idx x edge
  have actual := flip pos range i idx x edge
  have cap := cover i (bound hM d.omega ((hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive n nw pos range) idx)
  have rep := ((quot.names x).mp (inK x (fn.output_mem_of_pairMember actual))).1
  let v := w ::: D ::: i ::: Fin.elim0
  obtain ⟨t,_,field⟩ := SourceInterpretation.read v (StructuralListFieldValues.exists_value (SourceInterpretation.zf hM v)
    0 1 2 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr d.omega)) (.hyp idx.1))
  let en := Fin.lastCases (motive := fun _ => (V).Domain) t v
  have fd := (field_at en (0 : Fin 3).castSucc (1 : Fin 3).castSucc (2 : Fin 3).castSucc (Fin.last 3)).mp field
  obtain ⟨a,hit,named⟩ := (fields i cap t).mp fd
  exact ⟨x,((d.names x).mp rep).1,HenkinCongruence.refl hM d rep,t,fd,fn.1.2 _ _ _ hit actual ▸ named⟩

theorem extend {w z E n next f updated value name names} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (nw : (V).mem n w) (su : (V).SuccessorOf next n)
    (cw : (V).mem name w) (named : (V).PairMember I name value E)
    (old : Assigned hM w E n f names) (put : SetTheory.Internal.Senv_update_d I f n value updated) :
    Assigned hM w E next updated (push (M := M) z name names) := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  intro pos range i idx x edge
  rcases (su pos).mp range with before | last
  · have pw := (hw.isOrdinal zf).transitive n nw pos before
    have ne : pos ≠ n := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) n (e ▸ before)
    have original := ((put.2 pos x).mp edge).elim (fun h => False.elim (ne h.1)) And.right
    obtain ⟨j,oldIdx⟩ := exists_index hM ow nw before
    obtain ⟨J,sj,jw⟩ := hw.1.2 j oldIdx.1
    obtain rfl := HenkinIndex.unique hM ow pw idx (HenkinIndex.next hM ow pw nw jw su sj oldIdx)
    obtain ⟨c,cw,eqr,oldName⟩ := old pos before j oldIdx x original
    exact ⟨c,cw,eqr,Or.inr ⟨j,sj,oldName⟩⟩
  · obtain rfl := zf.1.eq_of_same_members pos n last
    obtain rfl := HenkinIndex.unique hM ow nw idx (at_birth hM ow ez nw su)
    have same : x = value := ((put.2 pos x).mp edge).elim And.right (fun h => False.elim (h.1 rfl))
    exact ⟨name,cw,same.symm ▸ named,Or.inl ⟨rfl,rfl⟩⟩

end PPAC.Migration.CheckerBoundAssignment
