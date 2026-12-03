import PPAC.Migration.HenkinDecision

namespace PPAC.Migration.HenkinExistential
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofBackground (implication implication_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename singleCode singleCode_rename)
private abbrev test := OriginalAxiomCodeTest.test false
set_option maxRecDepth 16384

private theorem rules_out_refutation {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (atp : Derives Γ (formulaCode w A z b)) (qf : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (ok : Derives Γ (HenkinConditions.consistent w z b D F)) (da : Derives Γ (implication test w z b D A))
    (bad : Derives Γ (InternalProofCurry.result test w z b D A F)) : Derives Γ .bot := by
  have hf := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] w F Fin.elim0 ow (.eqRefl _) qf
  have ft := Derives.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff zf false w z b F ow hf))
    (.conjR (FormulaCodeProperties.guards _ _ _ _ dt))
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v =>
    (binaryCode 2 (r w) (r A) (r F) (v 0)).conj (implication test (r w) (r z) (r b) (r D) (v 0))) bad .bot ?_
  intro l Δ r v zf₁ move row
  have ow' := of_eq (omega_rename _ r) (move ow)
  have dt' := of_eq (formulaCode_rename _ _ _ _ r) (move dt)
  have a' := of_eq (formulaCode_rename _ _ _ _ r) (move atp)
  have f' := of_eq (formulaCode_rename _ _ _ _ r) (move ft)
  have shape := Derives.conjL row
  have nt := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff zf₁ _ _ _ _ _ _ ow' shape))
    (.conjI (.conjR (FormulaCodeProperties.guards _ _ _ _ dt')) (.conjI a' f'))
  exact .impE (of_eq (HenkinConditions.consistent_rename _ _ _ _ _ r) (move ok))
    (ForcingNegMemberProof.discharge zf₁ test _ _ _ _ _ _ _ ow' (of_eq (empty_rename _ r) (move ez))
      dt' nt shape (of_eq (implication_rename test _ _ _ _ _ r) (move da)) (.conjR row))

def fresh {m} (w z b D A F B G : Fin m) := existsMany 9
  (HenkinStep.freshAt (old 9 w) (old 9 z) (old 9 b) (old 9 D) (old 9 A) (old 9 F) (old 9 B) (old 9 G) (slot 9))

/-- The very decision recorded by the fair run supplies all nine
witness fields if its existential request is already accepted. -/
theorem fresh_of_accepted {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D A F B G : Fin m)
    (ow : Derives Γ (omega w)) (ez : Derives Γ (empty z)) (dt : Derives Γ (formulaCode w D z b))
    (atp : Derives Γ (formulaCode w A z b)) (qf : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w F))
    (ok : Derives Γ (HenkinConditions.consistent w z b D F)) (da : Derives Γ (implication test w z b D A))
    (ex : Derives Γ (HenkinStep.hasBody w A)) (rec : Derives Γ (HenkinStep.record w z b D A F B G)) :
    Derives Γ (fresh w z b D A F B G) := by
  apply Derives.disjE (.conjR (.conjR (.conjR rec)))
  · exact .botE (rules_out_refutation (ZFContext.add zf _) _ _ _ _ _ _ (add ow _) (add ez _) (add dt _)
      (add atp _) (add qf _) (add ok _) (add da _) (.conjR (.conjR (.hyp (Or.inl rfl)))))
  · apply Derives.disjE (.hyp (Or.inl rfl))
    · exact .botE (.impE (.conjL (.conjR (.hyp (Or.inl rfl)))) (add (add ex _) _))
    · exact .hyp (Or.inl rfl)

private def law : Formula 8 := (omega 0).imp ((empty 1).imp ((formulaCode 0 3 1 2).imp
  ((formulaCode 0 4 1 2).imp ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 5).imp
    ((HenkinConditions.consistent 0 1 2 3 5).imp ((implication test 0 1 2 3 4).imp ((HenkinStep.hasBody 0 4).imp
      ((HenkinStep.record 0 1 2 3 4 5 6 7).imp (fresh 0 1 2 3 4 5 6 7)))))))))

private theorem source : Source.Derives (Source.SetLanguage.ZF.at 0) law.close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply fresh_of_accepted (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 3 4 5 6 7
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinTrajectory
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private abbrev cons {α : Type} {n} (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
local infixr:60 " ::: " => cons

/-- Read a fixed block of original source quantifiers in the ambient
model. Old parameters keep their actual values. -/
private theorem read_fields {m} (v : Fin m → (V).Domain) (k : Nat) (p : Source.Formula (m+k))
    (row : Source.Formula.Realize (V).mem v (existsMany k p)) :
    ∃ g : Fin (m+k) → (V).Domain, (∀ i, g (old k i) = v i) ∧ Source.Formula.Realize (V).mem g p := by
  induction k with
  | zero => exact ⟨v,fun _ => rfl,row⟩
  | succ k ih =>
    obtain ⟨g,eq,h⟩ := ih (.ex p) row
    obtain ⟨a,ha⟩ := HenkinRebase.read_ex (M := M) p h
    exact ⟨Fin.lastCases a g,fun i => (Fin.lastCases_castSucc ..).trans (eq i),ha⟩

def Quantified (universal : Bool) (w body A : (V).Domain) := Source.Formula.Realize (V).mem (w ::: body ::: A ::: Fin.elim0)
  (singleCode (SyntaxLogicalSyntax.quantifierTag universal) 0 1 2)

theorem quantified_at {m} (v : Fin m → (V).Domain) (universal : Bool) (w body A : Fin m) :
    Source.Formula.Realize (V).mem v (singleCode (SyntaxLogicalSyntax.quantifierTag universal) w body A) ↔
      Quantified (M := M) universal (v w) (v body) (v A) := by
  let r : Fin 3 → Fin m := w ::: body ::: A ::: Fin.elim0
  have e := singleCode_rename (SyntaxLogicalSyntax.quantifierTag universal) (0 : Fin 3) 1 2 r
  change _ = singleCode (SyntaxLogicalSyntax.quantifierTag universal) w body A at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  have eq : (fun i => v (r i)) = v w ::: v body ::: v A ::: Fin.elim0 := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [eq]
  rfl

abbrev Head := Quantified (M := M) false

theorem head_at {m} (v : Fin m → (V).Domain) (w body A : Fin m) :
    Source.Formula.Realize (V).mem v (singleCode 10 w body A) ↔ Head (M := M) (v w) (v body) (v A) :=
  quantified_at v false w body A

/-- In the target scope, t is the actual fresh free variable zero, U is
the weakened matrix, and W is its top-bound-variable instance at t. -/
def Opens (w z b a B t body U W : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: z ::: b ::: a ::: B ::: t ::: body ::: U ::: W ::: Fin.elim0) (ForcingFreshOpeningInverse.input 0 1 2 3 4 5 6 7 8)

include hM in
theorem scope_of_open {w z b a B t body U W} (op : Opens (M := M) w z b a B t body U W)
    (ow : ConstructibleParameters.omegaValue (V).mem w) : (V).SuccessorOf B b := by
  let v : Fin 9 → (V).Domain := w ::: z ::: b ::: a ::: B ::: t ::: body ::: U ::: W ::: Fin.elim0
  have weak := (HenkinRebase.shift_at v 0 3 2 6 4 7).mp op.2.2.2.2.1
  exact HenkinRebase.shift_succ hM ow weak

private theorem opens_at {m} (v : Fin m → (V).Domain) (w z b a B t body U W : Fin m) :
    Source.Formula.Realize (V).mem v (ForcingFreshOpeningInverse.input w z b a B t body U W) ↔
    Opens (M := M) (v w) (v z) (v b) (v a) (v B) (v t) (v body) (v U) (v W) := by
  let r : Fin 9 → Fin m := w ::: z ::: b ::: a ::: B ::: t ::: body ::: U ::: W ::: Fin.elim0
  have e := ForcingFreshOpeningInverse.input_rename (0 : Fin 9) 1 2 3 4 5 6 7 8 r
  change _ = ForcingFreshOpeningInverse.input w z b a B t body U W at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  have eq : (fun i => v (r i)) = v w ::: v z ::: v b ::: v a ::: v B ::: v t ::: v body ::: v U ::: v W ::: Fin.elim0 := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))))) i
  rw [eq]
  rfl

private theorem body_exists_at {m} (v : Fin m → (V).Domain) (w A : Fin m) :
    Source.Formula.Realize (V).mem v (HenkinStep.hasBody w A) ↔ ∃ body, Head (M := M) (v w) body (v A) := by
  simp only [HenkinStep.hasBody,Source.Formula.Realize,head_at,Fin.lastCases_last,Fin.lastCases_castSucc]

attribute [local irreducible] HenkinStep.record HenkinStep.hasBody HenkinConditions.consistent
  FormulaCodeSyntax.formulaCode InternalProofBackground.implication SyntaxLogicalSyntax.singleCode
  ForcingFreshOpeningInverse.input

include hM in
theorem opened {w z b D A F B G}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (st : State (M := M) w z b D F) (atp : HenkinRebase.Typed (M := M) w z b A)
    (qf : QuotedFalse (M := M) w F) (da : Consequence (M := M) w z b D A)
    (ex : ∃ body, Head (M := M) w body A) (rec : Record (M := M) w z b D A F B G) :
    ∃ body a t U W, Head (M := M) w body A ∧ Opens (M := M) w z b a B t body U W ∧
      HenkinRebase.Typed (M := M) w z B W ∧ Consequence (M := M) w z B G W := by
  let v : Fin 8 → (V).Domain := w ::: z ::: b ::: D ::: A ::: F ::: B ::: G ::: Fin.elim0
  have h := HenkinRebase.source_at hM law source v
  unfold law at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ (show Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) from ez)
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.typed_at v 0 1 2 3).mpr st.1)
  have h₄ := HenkinRebase.apply_imp (M := M) h₃ ((HenkinRebase.typed_at v 0 1 2 4).mpr atp)
  have h₅ := HenkinRebase.apply_imp (M := M) h₄ ((quote_at v 0 5).mpr qf)
  have h₆ := HenkinRebase.apply_imp (M := M) h₅ ((cons_at v 0 1 2 3 5).mpr st.2)
  have h₇ := HenkinRebase.apply_imp (M := M) h₆ ((consequence_at v 0 1 2 3 4).mpr da)
  have h₈ := HenkinRebase.apply_imp (M := M) h₇ ((body_exists_at v 0 4).mpr ex)
  have h₉ := HenkinRebase.apply_imp (M := M) h₈ ((record_at v 0 1 2 3 4 5 6 7).mpr rec)
  obtain ⟨g,eq,row⟩ := read_fields v 9 _ h₉
  change Source.Formula.Realize (V).mem g (HenkinStep.freshAt (old 9 0) (old 9 1) (old 9 2) (old 9 3)
    (old 9 4) (old 9 5) (old 9 6) (old 9 7) (slot 9)) at row
  let d := fun i : Fin 9 => g (slot 9 i)
  have hd := (head_at g _ _ _).mp row.1
  have op := (opens_at g _ _ _ _ _ _ _ _ _).mp row.2.2.1.1.1
  have ty := (HenkinRebase.typed_at g _ _ _ _).mp row.2.2.1.1.2.2.1
  have pr := (consequence_at g _ _ _ _ _).mp row.2.2.1.2.2.2.2.2.2
  have eqB : B = d 3 := (eq 6).symm.trans row.2.2.2.1
  have eqG : G = d 8 := (eq 7).symm.trans row.2.2.2.2
  refine ⟨d 0,d 2,d 4,d 5,d 6,?_,?_,?_,?_⟩
  · simp only [eq] at hd
    exact hd
  · rw [eqB]
    simp only [eq] at op
    exact op
  · rw [eqB]
    simp only [eq] at ty
    exact ty
  · rw [eqB,eqG]
    simp only [eq] at pr
    exact pr

/-- The witness at a scheduled positive existential belongs to the same
set of scoped formulas that represented the limit before that decision. -/
theorem witness_in_diagram {w z H P T F b D A B G tick i j s t}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z)
    (qf : QuotedFalse (M := M) w F) (car : ∀ u, (V).mem u P ↔ Valid (M := M) w z F u)
    (fn : (V).IsSetFunctionFromTo I H w P) (diagram : HenkinTheory.Diagram hM w z H T)
    (is : (V).PairMember I i s H) (jt : (V).PairMember I j t H) (ls : Label (M := M) s tick b D)
    (lt : Label (M := M) t i B G) (atp : HenkinRebase.Typed (M := M) w z b A)
    (da : Consequence (M := M) w z b D A) (ex : ∃ body, Head (M := M) w body A)
    (rec : Record (M := M) w z b D A F B G) :
    ∃ body a term U W, Head (M := M) w body A ∧ Opens (M := M) w z b a B term body U W ∧
      (V).PairMember I B W T := by
  obtain ⟨_,_,_,_,ls',st⟩ := (car s).mp (fn.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  obtain ⟨body,a,term,U,W,head,op,ty,pr⟩ := opened hM ow ez st atp qf da ex rec
  obtain ⟨bw,ww⟩ := HenkinRebase.natural_fields hM ty
  exact ⟨body,a,term,U,W,head,op,(diagram B W).mpr ⟨bw,ww,j,t,jt,i,B,G,W,lt,HenkinRebase.rebase_start hM ow ty,pr⟩⟩

end PPAC.Migration.HenkinExistential
