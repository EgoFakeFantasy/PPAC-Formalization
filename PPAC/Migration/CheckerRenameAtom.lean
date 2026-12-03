import PPAC.Migration.CheckerSchemaPlacement

namespace PPAC.Migration.CheckerRenameAtom
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinIndex HenkinAtoms CheckerFilterProjection CheckerRenameAssignment CheckerAtomEvaluation CheckerProgram
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM in
theorem position {w a p i term} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (pw : (V).mem p w) (idx : Index (M := M) w p a i) (code : VariableCode (M := M) true w i term) :
    Position (M := M) w a term p := by
  obtain ⟨iw,d,_,sa,sum⟩ := idx
  obtain ⟨j,sj,jw⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.2 i iw
  exact ⟨pw,i,j,code,sj,jw,CheckerSubsetSlots.sum_succ hM ow pw iw sum sj sa⟩

/-- The term branch of the native renamer reads the same class on both sides. -/
theorem term {m} (v : Fin m → (V).Domain) (w r s a z b x y : Fin m) {t u Q}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ k, ¬ (V).mem k (v z))
    (raw : Source.Formula.Realize (V).mem v (SyntaxRenameTermSyntax.renamed w r s a z b z x y))
    (aligned : Aligned hM (v w) (v a) (v b) (v r) t u) (fn : (V).IsSetFunctionFromTo I t (v w) Q) :
    ∃ p q W, Position (M := M) (v w) (v a) (v x) p ∧ Position (M := M) (v w) (v b) (v y) q ∧
      (V).PairMember I p W t ∧ (V).PairMember I q W u := by
  rcases raw.2 with ⟨i,j,ia,ij,cx,cy⟩ | ⟨i,j,iz,_⟩
  case inr => exact False.elim (ez i (by simpa only [Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using iz))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) j (Fin.lastCases (motive := fun _ => (V).Domain) i v)
  let first := (Fin.last m).castSucc
  let last := Fin.last (m+1)
  let up (k : Fin m) := k.castSucc.castSucc
  have src : (V).mem i (v a) := by simpa only [Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last] using ia
  have im : Edge (M := M) (v r) i j := by
    simpa only [e,first,last,up,Fin.lastCases_castSucc,Fin.lastCases_last] using (edge_at e (up r) first last).mp ij
  have left : VariableCode (M := M) true (v w) i (v x) := by
    simpa only [e,first,up,Fin.lastCases_castSucc,Fin.lastCases_last] using (variable_at e true (up w) first (up x)).mp cx
  have right : VariableCode (M := M) true (v w) j (v y) := by
    simpa only [e,last,up,Fin.lastCases_castSucc,Fin.lastCases_last] using (variable_at e true (up w) last (up y)).mp cy
  have aw : (V).mem (v a) (v w) := raw.1.1.1.1
  let hw := ForcingSeparationTrace.source_omega hM v w ((ConstructibleParameters.omega_at _ v w).mpr ow)
  have iw := (hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive _ aw _ src
  obtain ⟨p,pw,d,dw,sd,sum⟩ := exists_index hM ow aw src
  let f := v w ::: p ::: i ::: d ::: Fin.elim0
  have swapped := SourceInterpretation.read f (ZFArithmetic.add_commute (SourceInterpretation.zf hM f) 0 2 1 3
    (.hyp ((ConstructibleParameters.omega_at _ f 0).mpr ow)) (.hyp iw) (.hyp pw) (.hyp ((sum_at f 0 2 1 3).mpr sum)))
  have idx : Index (M := M) (v w) p (v a) i := ⟨iw,d,dw,sd,(sum_at f 0 1 2 3).mp swapped⟩
  have pa := bound hM ow iw (show Index (M := M) (v w) i (v a) p from ⟨pw,d,dw,sd,sum⟩)
  obtain ⟨W,_,hit⟩ := fn.2.2 p pw
  obtain ⟨k,q,ik,qb,qi,qW⟩ := aligned p pa i idx W hit
  let env := i ::: j ::: k ::: v
  let old (n : Fin m) := n.succ.succ.succ
  have rel := CheckerAtomReading.move (e := env) old (fun _ => rfl) raw
  rw [SyntaxRenameTermSyntax.renamed_rename] at rel
  have same : j = k := SourceInterpretation.read env (GraphProperties.single_valued (old r) (old a) 0 1 2
    (ZFContext.arithmetic (SourceInterpretation.zf hM env)).base.extensionality (.hyp rel.1.1.2.1)
    (.hyp ((edge_at env (old r) 0 1).mpr im)) (.hyp ((edge_at env (old r) 0 2).mpr ik)))
  exact ⟨p,q,W,position hM ow pw idx left,position hM ow ((hw.isOrdinal (ModelTransfer.project_models_iff.mp hM)).transitive _ raw.1.1.1.2 _ qb) qi (same ▸ right),hit,qW⟩

theorem equality_reading {w z a n Q B c t x y p q X Y}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ k, ¬ (V).mem k z)
    (ty : HenkinRebase.Typed (M := M) w a z n) (hd : Equality (M := M) w x y n)
    (px : Position (M := M) w a x p) (py : Position (M := M) w a y q) (mdl : SetTheory.Internal.Smdl_d I c Q B)
    (fn : (V).IsSetFunctionFromTo I t w Q) (ix : (V).PairMember I p X t) (jy : (V).PairMember I q Y t) :
    Read (M := M) true w z a z n c t ↔ X = Y := by
  let v := w ::: z ::: a ::: n ::: c ::: t ::: x ::: y ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have typed : Source.Derives Γ (FormulaCodeSyntax.formulaCode 0 3 2 1) := .hyp ((HenkinRebase.typed_at v 0 2 1 3).mpr ty)
  have scopes := Source.Derives.conjR (FormulaCodeProperties.guards 0 3 2 1 typed)
  have sum := (sum_at v 0 1 2 2).mp (SourceInterpretation.read v (ZFArithmetic.add_commute zf 0 2 1 2 hw
    (.conjL scopes) (.conjR scopes) (ZFArithmetic.add_zero zf 0 2 1 hw (.conjL scopes) (.hyp ez))))
  have each (bit : Bool) (hit : Source.Formula.Realize (V).mem v (CheckerBinary.reads bit 0 1 2 1 3 4 5)) :
      if bit then X = Y else X ≠ Y := by
    obtain ⟨code,run,result⟩ := CheckerAtomReading.reading hM v true bit 0 1 2 1 3 4 5 (SyntaxAtomSyntax.two 6 7)
      ow ((equality_at v 0 6 7 3).mpr hd) hit
    have val := at_positions hM true ow (SourceInterpretation.read v (.conjL scopes)) run sum hd px py mdl fn ix jy
    cases bit with
    | true => exact val.mp result
    | false => exact fun same => result (val.mpr same)
  constructor
  · exact fun h => each true ((read_at v true 0 1 2 1 3 4 5).mpr h)
  · intro eq
    rcases SourceInterpretation.read v (CheckerDecision.total zf 0 1 2 3 4 5 hw (.hyp ez) typed) with yes | no
    · exact (read_at v true 0 1 2 1 3 4 5).mp yes
    · exact False.elim (each false no eq)

theorem atom {m} (v : Fin m → (V).Domain) (w r s a z b x y x' y' n q : Fin m) {t u Q B c}
    (eq : Bool) (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ k, ¬ (V).mem k (v z))
    (original : Head (M := M) eq (v w) (v x) (v y) (v n)) (image : Head (M := M) eq (v w) (v x') (v y') (v q))
    (rx : Source.Formula.Realize (V).mem v (SyntaxRenameTermSyntax.renamed w r s a z b z x x'))
    (ry : Source.Formula.Realize (V).mem v (SyntaxRenameTermSyntax.renamed w r s a z b z y y'))
    (aligned : Aligned hM (v w) (v a) (v b) (v r) t u)
    (ty : HenkinRebase.Typed (M := M) (v w) (v a) (v z) (v n)) (out : HenkinRebase.Typed (M := M) (v w) (v b) (v z) (v q))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q) (un : (V).IsSetFunctionFromTo I u (v w) Q) :
    Read (M := M) true (v w) (v z) (v a) (v z) (v n) c t ↔ Read (M := M) true (v w) (v z) (v b) (v z) (v q) c u := by
  obtain ⟨_,_,_,px,qx,lx,rx'⟩ := term hM v w r s a z b x x' ow ez rx aligned fn
  obtain ⟨_,_,_,py,qy,ly,ry'⟩ := term hM v w r s a z b y y' ow ez ry aligned fn
  cases eq with
  | true => exact (equality_reading hM ow ez ty original px py mdl fn lx ly).trans (equality_reading hM ow ez out image qx qy mdl un rx' ry').symm
  | false =>
    exact (CheckerQuotient.member_reading hM ow ez ty original px py mdl fn lx ly).trans
      (CheckerQuotient.member_reading hM ow ez out image qx qy mdl un rx' ry').symm

end PPAC.Migration.CheckerRenameAtom
