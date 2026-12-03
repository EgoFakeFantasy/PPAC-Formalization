import PPAC.Migration.CheckerInstanceRows

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules CheckerLogicalValues CheckerTreeBranches
open HenkinOpeningFrame HenkinExistentialTruth HenkinIndex CheckerAtomEvaluation
open ObjectHorn (Expr)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons


private theorem reified_position {w z a n N tab term target t X}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (tables : Tables (M := M) w z a n N tab)
    (mix : MixedTerm (M := M) w (tab 2) (tab 3) z a a z term target)
    (value : TermValue hM w a term t X) :
    ∃ p, Position (M := M) w a target p ∧ (V).PairMember I p X t := by
  obtain ⟨i,p,_,vx,pa,ix,hit⟩ := value
  let v : Fin 12 → (V).Domain := w ::: z ::: a ::: n ::: N ::: term ::: target ::: i ::: tab
  let env (j : Fin 4) : Fin 12 := ⟨8+j.val,by omega⟩
  have cols : v ∘ env = tab := by
    funext j
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  let Γ := SourceInterpretation.valuation (V).mem v
  let E := SourceInterpretation.zf hM v
  have st := (tables_at (M := M) v 0 1 2 3 4 env).mpr (cols.symm ▸ tables)
  have hs : Source.Derives Γ (SyntaxCodedMixedTermSyntax.substituted 0 (env 2) (env 3) 1 2 2 1 5 6) :=
    .hyp ((mixedTerm_at v 0 (env 2) (env 3) 1 2 2 1 5 6).mpr mix)
  have om : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have field := Source.Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field E false 0 (env 2) (env 3) 1 2 2 1 5 6 7 om
    (.conjL (SyntaxCodedMixedTermTyping.input_of_substituted _ _ _ _ _ _ _ _ _ hs)) (.hyp ((variable_at v false 0 7 5).mpr vx)))) hs
  have bound := (variable_at v true 0 7 6).mp (SourceInterpretation.read v
    (ForcingProofReification.reification_identity_bound_code E 0 1 2 (env 1) (env 3) 7 6 (.hyp st.2.1) (.hyp st.2.2.1.2) field))
  have pw := ((ForcingSeparationTrace.source_omega hM v 0 ((ConstructibleParameters.omega_at _ v 0).mpr ow)).isOrdinal
    (ModelTransfer.project_models_iff.mp hM)).transitive _ aw _ pa
  exact ⟨p,CheckerRenameAtom.position hM ow pw ix bound,hit⟩

private theorem equality_values {w z a n left right t X Y c Q B}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (ty : HenkinRebase.Typed (M := M) w z a n) (head : Equality (M := M) w left right n)
    (x : TermValue hM w a left t X) (y : TermValue hM w a right t Y)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (ft : (V).IsSetFunctionFromTo I t w Q) :
    Holds (M := M) w z a n c t ↔ X = Y := by
  obtain ⟨N,rp⟩ := total hM ow ty
  obtain ⟨tab,tables,mix⟩ := actual_tables rp
  obtain ⟨l,r,eql,ml,mr⟩ := HenkinMixedHeads.atom hM (member := false) ow head mix
  have aw := (HenkinRebase.natural_fields hM ty).1
  obtain ⟨p,lp,px⟩ := reified_position hM ow aw tables ml x
  obtain ⟨q,rq,qy⟩ := reified_position hM ow aw tables mr y
  exact (hold_at hM ow rp).trans (CheckerRenameAtom.equality_reading hM ow ez (typed rp) eql lp rq mdl ft px qy)

private theorem matrix_for_body {w z a one body c Q B t}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z) (su : (V).SuccessorOf one z)
    (tb : HenkinRebase.Typed (M := M) w one a body)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (ft : (V).IsSetFunctionFromTo I t w Q) :
    Nonempty (Matrix (M := M) w z a one body) := by
  let v : Fin 5 → (V).Domain := w ::: z ::: a ::: one ::: body ::: Fin.elim0
  let E := SourceInterpretation.zf hM v
  have om : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  obtain ⟨aw,bw⟩ := HenkinRebase.natural_fields hM tb
  obtain ⟨n,_,code⟩ := SourceInterpretation.read v (SyntaxConstructors.exists_constructor E 1 9 0 (fun _ => 4) om (.conjI (.hyp bw) (.eqRefl _)))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) n v
  let F := SourceInterpretation.zf hM e
  let Γ := SourceInterpretation.valuation (V).mem e
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ e 0).mpr ow)
  have zero : Source.Derives Γ (OmegaSyntax.empty 1) := .hyp ((ConstructibleParameters.numeral_at _ e 0 1).mpr ez)
  have zw := OmegaStructureAlgebra.zero_member 0 1 (ZFContext.arithmetic F).base.extensionality omega zero
  have hd := (HenkinExistential.quantified_at e true 0 4 5).mp code
  have law := FormulaCodeKnownLogical.quantified_iff F true 0 1 2 4 5 3 omega (.hyp code) (.hyp ((HenkinRebase.succ_at hM e 3 1).mpr su))
  have ty := (HenkinRebase.typed_at e 0 1 2 5).mp (SourceInterpretation.read e
    (.impE (.conjR law) (.conjI (.conjI zw (.hyp aw)) (.hyp ((HenkinRebase.typed_at e 0 3 2 4).mpr tb)))))
  obtain ⟨f,_⟩ := open_matrix hM true ow ez su ty hd mdl ft
  exact ⟨f⟩

theorem rule25 {w z c Q B space} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) : Row (M := M) w z c space 25 := by
  intro m v W Z a row ys ew ze scope hd accepted ty t ht
  subst w
  subst z
  obtain ⟨xs,one,nat,su,root,tx,ty',tb,ix,iy⟩ := read25 hM v W Z a row ow ez scope hd accepted
  obtain ⟨eq,tail,outer,eqval,rest⟩ := split_imp hM _ _ ow nat root
  obtain ⟨l,r,inner,lv,rv⟩ := split_imp hM _ _ ow nat rest
  have le : l = xs 4 := lv.2
  have re : r = xs 5 := rv.2
  rw [le,re] at inner
  let args : Fin 2 → Expr 6 := Fin.cases (.var 1) (fun _ => .var 2)
  obtain ⟨ds,head,fields⟩ := node hM 3 args ow nat eqval
  have ex : ds 0 = xs 1 := (fields 0).2
  have ey : ds 1 = xs 2 := (fields 1).2
  let e : Fin 4 → (V).Domain := v W ::: eq ::: ds
  have parts : e ∘ SyntaxAtomSyntax.two 2 3 = ds := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have eql := (equality_at e 0 2 3 1).mp ((head_at e 3 0 (SyntaxAtomSyntax.two 2 3) 1).mpr (parts.symm ▸ head))
  change Equality (M := M) (v W) (ds 0) (ds 1) eq at eql
  rw [ex,ey] at eql
  obtain ⟨te,tt⟩ := CheckerPointOpening.binary_types hM 2 ow outer ty
  obtain ⟨tl,tr⟩ := CheckerPointOpening.binary_types hM 2 ow inner tt
  have ft := (fs t).mp ht
  obtain ⟨X,xQ,vx⟩ := term_value hM ow ez tx ft
  obtain ⟨Y,_,vy⟩ := term_value hM ow ez ty' ft
  apply (CheckerOpenTruth.binary hM 2 ow ez ty te tt outer mdl ft).mpr
  intro truth
  have same := (equality_values hM ow ez te eql vx vy mdl ft).mp truth
  subst Y
  obtain ⟨f⟩ := matrix_for_body hM ow ez su tb mdl ft
  obtain ⟨u,put,fu⟩ := SetTheory.Internal.senv_update_exists_l I (ModelTransfer.project_models_iff.mp hM) ft (HenkinRebase.natural_fields hM tl).1 xQ
  have hu := (fs u).mpr fu
  apply (CheckerOpenTruth.binary hM 2 ow ez tt tl tr inner mdl ft).mpr
  exact (Matrix.instance_read hM f ow ez su tb iy tr vy put mdl fs ht hu).mp ∘
    (Matrix.instance_read hM f ow ez su tb ix tl vx put mdl fs ht hu).mpr

end PPAC.Migration.CheckerLogicalBinding
