import PPAC.Migration.CheckerRenameReading
import PPAC.Migration.CheckerBoundAssignment

namespace PPAC.Migration.CheckerAssignmentPullback
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinIndex CheckerFilterProjection CheckerRenameAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private theorem value {w g a b R} (encoded : HenkinAtomicShift.Encoded (M := M) w g a b R) {i} (hi : (V).mem i a) :
    ∃ j, (V).mem j b ∧ Edge (M := M) g i j ∧ ∀ k, Edge (M := M) g i k → k = j := by
  let v : Fin 6 → (V).Domain := w ::: g ::: a ::: b ::: R ::: i ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have ix : Source.Derives Γ (SyntaxMapCodeSyntax.encoded 0 1 2 3 4) := .hyp ((HenkinAtomicShift.encoded_at v 0 1 2 3 4).mpr encoded)
  have ia : Source.Derives Γ (.mem 5 2) := .hyp (show (V).mem (v 5) (v 2) from hi)
  obtain ⟨j,jb,hit,uniq⟩ := SourceInterpretation.read (M := M) v (SyntaxIndexMapSyntax.value_exists 0 1 2 3 5 (.conjR ix) ia)
  let e : Fin 7 → (V).Domain := Fin.lastCases j v
  refine ⟨j,jb,(edge_at e 1 5 6).mp hit,?_⟩
  intro k atK
  let f : Fin 8 → (V).Domain := Fin.lastCases k e
  exact uniq k ((edge_at f 1 5 7).mpr atK)

include hM in
private theorem flip {w p c j} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (pw : (V).mem p w) (idx : Index (M := M) w p c j) : Index (M := M) w j c p := by
  obtain ⟨jw,d,dw,suc,add⟩ := idx
  let v : Fin 4 → (V).Domain := w ::: p ::: j ::: d ::: Fin.elim0
  refine ⟨pw,d,dw,suc,(sum_at v 0 2 1 3).mp ?_⟩
  exact SourceInterpretation.read v (ZFArithmetic.add_commute (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp pw) (.hyp jw) (.hyp ((sum_at v 0 1 2 3).mpr add)))

private theorem pair {g i j} : Edge (M := M) g i j ↔ (V).PairMember I i j g :=
  KuratowskiZF.source_edge (M := M) (g ::: i ::: j ::: Fin.elim0) 0 1 2

/-- Pull a total assignment through the actual graph of an internal renaming.
Two reversals use the native evaluator's physical slot order. The construction
also covers maps identifying variables and maps between nonstandard scopes. -/
theorem exists_aligned {w a b g R u Q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (encoded : HenkinAtomicShift.Encoded (M := M) w g a b R) (fu : (V).IsSetFunctionFromTo I u w Q) :
    ∃ t, (V).IsSetFunctionFromTo I t w Q ∧ Aligned hM w a b g t u := by
  have aw : (V).mem a w := encoded.2.1.1
  have bw : (V).mem b w := encoded.2.1.2
  let zf := ModelTransfer.project_models_iff.mp hM
  let trans := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).isOrdinal zf
  obtain ⟨r,fr,rev,_⟩ := CheckerBoundAssignment.reverse hM ow bw fu
  let env : Env V 3 := ((⟨fun _ => a,fun _ => a⟩ : Env V 1).push g).push r
  let schema : Project.BinarySchema 3 := ⟨.disj (.conj (.mem (.bound 1) (.bound 4))
      (.existsE (.conj (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 2) .newest (.bound 4))
        (Project.Formula.orderedPairMem PureKuratowskiProject.convention .newest (.bound 1) (.bound 3)))))
      (.conj (.neg (.mem (.bound 1) (.bound 4))) (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound 2))),
    by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  have read (i X : (V).Domain) : schema.denote env i X ↔
      ((V).mem i a ∧ ∃ j, Edge (M := M) g i j ∧ (V).PairMember I j X r) ∨ (¬ (V).mem i a ∧ (V).PairMember I i X r) := by
    simp only [schema,Project.BinarySchema.denote,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_neg_iff,
      Project.Formula.satisfies_orderedPairMem_iff I,pair hM]
    rfl
  have atValue {i j X} (ia : (V).mem i a) (edge : Edge (M := M) g i j) : schema.denote env i X ↔ (V).PairMember I j X r := by
    obtain ⟨k,_,_,unique⟩ := value encoded ia
    refine (read i X).trans ⟨?_,fun h => Or.inl ⟨ia,j,edge,h⟩⟩
    rintro (⟨_,s,gs,hit⟩ | ⟨no,_⟩)
    · exact ((unique s gs).trans (unique j edge).symm) ▸ hit
    · exact False.elim (no ia)
  have outside {i X} (ia : ¬ (V).mem i a) : schema.denote env i X ↔ (V).PairMember I i X r :=
    (read i X).trans ⟨fun h => h.elim (fun f => False.elim (ia f.1)) And.right,fun h => Or.inr ⟨ia,h⟩⟩
  obtain ⟨f,ff,atF⟩ := ZF.exists_setFunctionFromTo_of_denote zf I schema env (source := w) (target := Q) (by
    intro i iw
    by_cases ia : (V).mem i a
    · obtain ⟨j,jb,edge,_⟩ := value encoded ia
      obtain ⟨X,_,hit⟩ := fr.2.2 j (trans.transitive b bw j jb)
      exact ⟨X,(atValue ia edge).mpr hit⟩
    · obtain ⟨X,_,hit⟩ := fr.2.2 i iw
      exact ⟨X,(outside ia).mpr hit⟩) (by
    intro i _ X Y hx hy
    by_cases ia : (V).mem i a
    · obtain ⟨j,_,edge,_⟩ := value encoded ia
      exact fr.1.2 _ _ _ ((atValue ia edge).mp hx) ((atValue ia edge).mp hy)
    · exact fr.1.2 _ _ _ ((outside ia).mp hx) ((outside ia).mp hy)) (by
    intro i X _ hx
    rcases (read i X).mp hx with ⟨_,j,_,hit⟩ | ⟨_,hit⟩
    · exact fr.output_mem_of_pairMember hit
    · exact fr.output_mem_of_pairMember hit)
  obtain ⟨t,ft,src,_⟩ := CheckerBoundAssignment.reverse hM ow aw ff
  refine ⟨t,ft,?_⟩
  intro p pa i ix X hit
  have ia := HenkinIndex.bound hM ow (trans.transitive a aw p pa) ix
  obtain ⟨j,jb,edge,_⟩ := value encoded ia
  obtain ⟨q,revIndex⟩ := HenkinIndex.exists_index hM ow bw jb
  have jw := trans.transitive b bw j jb
  have fX := (src p pa i ix X).mp hit
  exact ⟨j,q,edge,HenkinIndex.bound hM ow jw revIndex,flip hM ow jw revIndex,
    (rev j jb q revIndex X).mp ((atValue ia edge).mp ((atF i X).mp fX).2)⟩

/-- The renamed image of a universally valid judgment is true on every
assignment, including when the original substitution identifies variables. -/
theorem transport {w z a b g R s S n q c Q B A} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ i, ¬ (V).mem i z) (nw : (V).mem n w) (eg : HenkinAtomicShift.Encoded (M := M) w g a b R)
    (es : HenkinAtomicShift.Encoded (M := M) w s z z S) (ren : CheckerRenameInduction.Rename (M := M) w R S a z b n q)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I A w Q)
    (valid : ∀ t, (V).mem t A → CheckerProgram.Read (M := M) true w z a z n c t) :
    ∀ u, (V).mem u A → CheckerProgram.Read (M := M) true w z b z q c u := by
  intro u hu
  obtain ⟨t,ft,aligned⟩ := exists_aligned hM ow eg ((fs u).mp hu)
  have ht := (fs t).mpr ft
  exact (CheckerRenameReading.preserves hM ow ez mdl fs n nw a b g s R S q t u eg es ren aligned ht hu).mp (valid t ht)

end PPAC.Migration.CheckerAssignmentPullback
