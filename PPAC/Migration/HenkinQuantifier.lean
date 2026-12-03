import PPAC.Migration.HenkinExistential

namespace PPAC.Migration.HenkinQuantifier
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxWeakenFreeSyntax (weakened weakened_rename)
open SyntaxLogicalSyntax (singleCode singleCode_rename)
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384

theorem shift_quantifier (universal : Bool) {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w a u b B n q x X : Fin m)
    (ow : Derives Γ (omega w)) (su : Derives Γ (successor u a)) (head : Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n))
    (wx : Derives Γ (weakened w u b B x X)) (wn : Derives Γ (weakened w a b B n q)) :
    Derives Γ (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w X q) := by
  have xt := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ wx
  have e := SyntaxConstructors.exists_constructor zf 1 (SyntaxLogicalSyntax.quantifierTag universal) w (fun _ => X) ow
    (.conjI (.conjL (FormulaCodeProperties.guards _ _ _ _ xt)) (.eqRefl _))
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v =>
    (Formula.mem (v 0) (r w)).conj (singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w) (r X) (v 0))) e _ ?_
  intro l Δ r v zf₁ move row
  have ow' := of_eq (omega_rename _ r) (move ow)
  have wx' := of_eq (weakened_rename _ _ _ _ _ _ r) (move wx)
  have wn' := of_eq (weakened_rename _ _ _ _ _ _ r) (move wn)
  have inp := SyntaxWeakenFreeOutput.input_of_weakened zf₁ _ _ _ _ _ _ ow' wn'
  have ctx := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ (.conjL inp))
  have law := SyntaxWeakenFreeLogicalInternal.quantified_iff zf₁ universal _ _ _ _ _ _ _ _ _ ow' (.conjL ctx) (.conjR ctx)
    (.conjR inp) (of_eq (successor_rename _ _ r) (move su)) (of_eq (singleCode_rename _ _ _ _ r) (move head)) (.conjR row)
  have same := SyntaxWeakenFreeUnique.unique zf₁ _ _ _ _ _ _ _ ow' (.impE (.conjR law) wx') wn'
  let φ := singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w).castSucc (r X).castSucc (Fin.last l)
  have atArg (t : Fin l) : φ.instantiate t = singleCode (SyntaxLogicalSyntax.quantifierTag universal) (r w) (r X) t := by
    simp only [φ,Formula.instantiate,singleCode_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
  rw [singleCode_rename]
  exact of_eq (atArg _) (.eqSubst φ same (of_eq (atArg _).symm (.conjR row)))

theorem shift_head {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w a u b B n q x X : Fin m)
    (ow : Derives Γ (omega w)) (su : Derives Γ (successor u a)) (head : Derives Γ (singleCode 10 w x n))
    (wx : Derives Γ (weakened w u b B x X)) (wn : Derives Γ (weakened w a b B n q)) :
    Derives Γ (singleCode 10 w X q) :=
  shift_quantifier false zf w a u b B n q x X ow su head wx wn

private def law (universal : Bool) : Source.Formula 9 := (omega 0).imp ((successor 2 1).imp ((singleCode (SyntaxLogicalSyntax.quantifierTag universal) 0 7 5).imp
  ((weakened 0 2 3 4 7 8).imp ((weakened 0 1 3 4 5 6).imp (singleCode (SyntaxLogicalSyntax.quantifierTag universal) 0 8 6)))))

private theorem source (universal : Bool) : Source.Derives (Source.SetLanguage.ZF.at 0) (law universal).close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply shift_quantifier universal (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5 6 7 8
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinExistential
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
attribute [local irreducible] HenkinRebase.Shift singleCode weakened

include hM in
private theorem next_head (universal : Bool) {w a u b B n q x X} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (su : (V).SuccessorOf u a) (head : Quantified (M := M) universal w x n)
    (wx : HenkinRebase.Shift (M := M) w u b x B X) (wn : HenkinRebase.Shift (M := M) w a b n B q) :
    Quantified (M := M) universal w X q := by
  let v : Fin 9 → (V).Domain := Fin.cases w (Fin.cases a (Fin.cases u (Fin.cases b
    (Fin.cases B (Fin.cases n (Fin.cases q (Fin.cases x (fun _ => X))))))))
  have h := HenkinRebase.source_at hM (law universal) (source universal) v
  unfold law at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ ((HenkinRebase.succ_at hM v 2 1).mpr su)
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((quantified_at v universal 0 7 5).mpr head)
  have h₄ := HenkinRebase.apply_imp (M := M) h₃ ((HenkinRebase.shift_at v 0 2 3 7 4 8).mpr wx)
  exact (quantified_at v universal 0 8 6).mp (HenkinRebase.apply_imp (M := M) h₄ ((HenkinRebase.shift_at v 0 1 3 5 4 6).mpr wn))

private def reached (universal : Bool) {k} (w a u b x n B : Fin k) : Project.Formula 1 k := .imp
  (.disj (Project.Formula.extensionalEq (.bound b) (.bound B)) (.mem (.bound b) (.bound B)))
  (.existsE (.existsE (.conj (HenkinRebase.rebase_m w.succ.succ u.succ.succ b.succ.succ x.succ.succ B.succ.succ 1)
    (.conj (HenkinRebase.rebase_m w.succ.succ a.succ.succ b.succ.succ n.succ.succ B.succ.succ 0)
      (ProjectSyntax.encode id (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w.succ.succ 1 0))))))

theorem rebase_quantifier (universal : Bool) {w a u b x n B N} (ow : ConstructibleParameters.omegaValue (V).mem w) (su : (V).SuccessorOf u a)
    (tx : HenkinRebase.Typed (M := M) w u b x) (tn : HenkinRebase.Typed (M := M) w a b n)
    (head : Quantified (M := M) universal w x n) (rn : HenkinRebase.Rebased hM w a b n B N) :
    ∃ X, HenkinRebase.Rebased hM w u b x B X ∧ Quantified (M := M) universal w X N := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let S := fun d => ∃ X Q, HenkinRebase.Rebased hM w u b x d X ∧ HenkinRebase.Rebased hM w a b n d Q ∧ Quantified (M := M) universal w X Q
  have init : S b := ⟨x,n,HenkinRebase.rebase_start hM ow tx,HenkinRebase.rebase_start hM ow tn,head⟩
  let v : Env V 6 := (((((⟨fun _ => w,fun _ => w⟩ : Env V 1).push a).push u).push b).push x).push n
  let φ : Project.UnarySchema 6 := ⟨reached universal 6 5 4 3 2 1 0,by
    simp -implicitDefEqProofs [reached,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]⟩
  have all := hw.induction (fun d => b = d ∨ (V).mem b d → S d) (by
    obtain ⟨T,cut⟩ := ZF.separation_exists_d zf φ v w
    refine ⟨T,fun d => (cut d).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,reached,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_disj_iff,
      Project.Formula.satisfies_extensionalEq_iff_eq zf.1,Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_conj_iff,HenkinRebase.rebase_at hM,GodelDefRecursion.encode_semantics zf.1,quantified_at]
    rfl) (by
    intro e empty le
    rcases le with rfl | lt
    · exact init
    · exact False.elim (empty b lt)) (by
    intro d _ ih e succ le
    rcases le with rfl | lt
    · exact init
    have prev : b = d ∨ (V).mem b d := ((succ b).mp lt).elim Or.inr (fun eq => Or.inl (zf.1.eq_of_same_members b d eq))
    obtain ⟨y,q,ry,rq,hd⟩ := ih prev
    obtain ⟨Y,rY,sy⟩ := HenkinRebase.rebase_next hM ow ry succ
    obtain ⟨Q,rQ,sq⟩ := HenkinRebase.rebase_next hM ow rq succ
    exact ⟨Y,Q,rY,rQ,next_head hM universal ow su hd sy sq⟩)
  obtain ⟨X,Q,rx,rq,h⟩ := all B (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM rn)).1 (HenkinRebase.origin_le hM ow rn)
  obtain rfl := HenkinRebase.rebase_unique hM ow rn rq
  exact ⟨X,rx,h⟩

theorem rebase_head {w a u b x n B N} (ow : ConstructibleParameters.omegaValue (V).mem w) (su : (V).SuccessorOf u a)
    (tx : HenkinRebase.Typed (M := M) w u b x) (tn : HenkinRebase.Typed (M := M) w a b n)
    (head : Head (M := M) w x n) (rn : HenkinRebase.Rebased hM w a b n B N) :
    ∃ X, HenkinRebase.Rebased hM w u b x B X ∧ Head (M := M) w X N :=
  rebase_quantifier hM false ow su tx tn head rn

private def fieldsLaw : Source.Formula 4 := (omega 0).imp ((singleCode 10 0 1 3).imp
  ((singleCode 10 0 2 3).imp (.equal 1 2)))

private theorem fields_source : Source.Derives (Source.SetLanguage.ZF.at 0) fieldsLaw.close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply SyntaxLogicalFields.single_fields (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 10 0 1 2 3
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

include hM in
private theorem same_body {w x y n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hx : Head (M := M) w x n) (hy : Head (M := M) w y n) : x = y := by
  let v : Fin 4 → (V).Domain := Fin.cases w (Fin.cases x (Fin.cases y (fun _ => n)))
  have h := HenkinRebase.source_at hM fieldsLaw fields_source v
  unfold fieldsLaw at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ ((head_at v 0 1 3).mpr hx)
  exact HenkinRebase.apply_imp (M := M) h₂ ((head_at v 0 2 3).mpr hy)

open HenkinTrajectory HenkinTheory
local notation "I" => KuratowskiZF.interpretation hM

/-- Each accepted existential at a reached scope has an accepted
instance in a scope on the very same path, opened with its new name. -/
theorem witness {w z u H P T F j s tick b D x n}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z) (su : (V).SuccessorOf u z)
    (qf : QuotedFalse (M := M) w F) (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s)
    (fn : (V).IsSetFunctionFromTo I H w P) (adj : Adjacent hM w z F H) (diagram : Diagram hM w z H T)
    (js : (V).PairMember I j s H) (ls : Label (M := M) s tick b D) (tx : HenkinRebase.Typed (M := M) w u b x)
    (tn : HenkinRebase.Typed (M := M) w z b n) (head : Head (M := M) w x n) (hn : (V).PairMember I b n T) :
    ∃ i k t c B G X a term U W, (V).PairMember I k t H ∧ Label (M := M) t i B G ∧
      HenkinRebase.Rebased hM w u b x c X ∧ Opens (M := M) w z c a B term X U W ∧ (V).PairMember I B W T := by
  obtain ⟨_,_,l,v,lv,acc⟩ := (diagram b n).mp hn
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have lw := fn.input_mem_of_pairMember lv
  have jw := fn.input_mem_of_pairMember js
  have upper : ∃ pad, (V).mem pad w ∧ (j = pad ∨ (V).mem j pad) ∧ (l = pad ∨ (V).mem l pad) := by
    rcases (hw.isOrdinal zf).wellOrder.linear.compare j jw l lw with same | jl | lj
    · exact ⟨l,lw,Or.inl (zf.1.eq_of_same_members j l same),Or.inl rfl⟩
    · exact ⟨l,lw,Or.inr jl,Or.inl rfl⟩
    · exact ⟨j,jw,Or.inl rfl,Or.inr lj⟩
  obtain ⟨pad,pw,jp,lp⟩ := upper
  obtain ⟨i,k,s',t,old,c,C,B,G,A,pi,_,is',kt,ls',lt,ra,rec⟩ := meets hM ow car fn adj js ls tn pw jp
  have li := lp.elim (fun eq => eq.symm ▸ pi) (fun p => (hw.members_areOrdinals zf i (fn.input_mem_of_pairMember is')).transitive pad pi l p)
  obtain ⟨_,_,_,A',label,ra',ca⟩ := persistent hM ow ez car fn adj li lv is' acc
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls' label
  obtain rfl := HenkinRebase.rebase_unique hM ow ra ra'
  obtain ⟨X,rx,hX⟩ := rebase_head hM ow su tx tn head ra
  obtain ⟨X',a,term,U,W,hX',op,hit⟩ := witness_in_diagram hM ow ez qf car fn diagram is' kt ls' lt
    (HenkinRebase.rebased_typed hM ra) ca ⟨X,hX⟩ rec
  obtain rfl := same_body hM ow hX hX'
  exact ⟨i,k,t,c,B,G,X,a,term,U,W,kt,lt,rx,op,hit⟩

end PPAC.Migration.HenkinQuantifier
