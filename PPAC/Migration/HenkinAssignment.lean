import PPAC.Migration.HenkinAtomicDiagram

namespace PPAC.Migration.HenkinAssignment
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
open HenkinAtoms (cons map_cons map_nil)
local infixr:65 " ::: " => cons

def Num (k : Nat) (j : (V).Domain) := Source.Formula.Realize (V).mem (j ::: Fin.elim0) (SyntaxNumeralSyntax.numeral k 0)

theorem num_at {n} (v : Fin n → (V).Domain) (k : Nat) (j : Fin n) :
    Source.Formula.Realize (V).mem v (SyntaxNumeralSyntax.numeral k j) ↔ Num (M := M) k (v j) := by
  read_tuple Num ((V).mem, v) [j] using (SyntaxNumeralSyntax.numeral_rename k)

section
include hM

theorem numeral_mem_omega {k w x} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hx : Num (M := M) k x) : (V).mem x w := by
  let v := w ::: x ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) k 0 1
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v k 1).mpr hx)))

theorem numeral_unique {k a b} (na : Num (M := M) k a) (nb : Num (M := M) k b) : a = b := by
  let v := a ::: b ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxNumerals.unique (SourceInterpretation.zf hM v) k 0 1
    (.hyp ((num_at v k 0).mpr na)) (.hyp ((num_at v k 1).mpr nb)))

theorem numeral_lt {i n : Nat} {j a : (V).Domain} (lt : i < n)
    (ij : Num (M := M) i j) (na : Num (M := M) n a) : (V).mem j a := by
  let v := j ::: a ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxNumerals.less (SourceInterpretation.zf hM v) i n lt 0 1
    (.hyp ((num_at v i 0).mpr ij)) (.hyp ((num_at v n 1).mpr na)))

theorem numeral_successor {k a A} (na : Num (M := M) k a) (sa : (V).SuccessorOf A a) : Num (M := M) (k+1) A := by
  let v := a ::: A ::: Fin.elim0
  exact (num_at v (k+1) 1).mp (SourceInterpretation.read v (SyntaxNumeralSyntax.intro_succ
    (Γ := SourceInterpretation.valuation (V).mem v) k 1 0 (.hyp ((num_at v k 0).mpr na))
      (.hyp ((HenkinRebase.succ_at hM v 1 0).mpr sa))))
end

def Table (w l a b L : (V).Domain) := Source.Formula.Realize (V).mem (w ::: l ::: a ::: b ::: L ::: Fin.elim0) (SyntaxMixedImageCodeSyntax.termList 0 1 2 3 4)

theorem table_at {n} (v : Fin n → (V).Domain) (w l a b L : Fin n) :
    Source.Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList w l a b L) ↔ Table (M := M) (v w) (v l) (v a) (v b) (v L) := by
  read_tuple Table ((V).mem, v) [w l a b L] using SyntaxMixedImageCodeSyntax.termList_rename

def Field (w L i t : (V).Domain) := Source.Formula.Realize (V).mem (w ::: L ::: i ::: t ::: Fin.elim0) (StructuralListFieldSyntax.field 0 1 2 3)

theorem field_at {n} (v : Fin n → (V).Domain) (w L i t : Fin n) :
    Source.Formula.Realize (V).mem v (StructuralListFieldSyntax.field w L i t) ↔ Field (M := M) (v w) (v L) (v i) (v t) := by
  read_tuple Field ((V).mem, v) [w L i t] using StructuralListFieldSyntax.field_rename

include hM in
theorem field_unique {w D j x y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (jw : (V).mem j w) (hx : Field (M := M) w D j x) (hy : Field (M := M) w D j y) : x = y := by
  let v := w ::: D ::: j ::: x ::: y ::: Fin.elim0
  exact SourceInterpretation.read v (StructuralListFieldValues.unique (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp jw)
    (.hyp ((field_at v 0 1 2 3).mpr hx)) (.hyp ((field_at v 0 1 2 4).mpr hy)))

def Mixed (w R S a c z b p q : (V).Domain) := Source.Formula.Realize (V).mem (w ::: R ::: S ::: a ::: c ::: z ::: b ::: p ::: q ::: Fin.elim0) (SyntaxMixedFormulaJudgmentSyntax.substituted 0 1 2 3 4 5 6 7 8)

theorem mixed_at {n} (v : Fin n → (V).Domain) (w R S a c z b p q : Fin n) :
    Source.Formula.Realize (V).mem v (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a c z b p q) ↔ Mixed (M := M) (v w) (v R) (v S) (v a) (v c) (v z) (v b) (v p) (v q) := by
  read_tuple Mixed ((V).mem, v) [w R S a c z b p q] using SyntaxMixedFormulaJudgmentSyntax.substituted_rename

def Proven (w z b p : (V).Domain) := Source.Formula.Realize (V).mem (w ::: z ::: b ::: p ::: Fin.elim0) (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) 0 1 2 3)

theorem proven_at {n} (v : Fin n → (V).Domain) (w z b p : Fin n) :
    Source.Formula.Realize (V).mem v (InternalProofConjunction.proved (OriginalAxiomCodeTest.test false) w z b p) ↔ Proven (M := M) (v w) (v z) (v b) (v p) := by
  read_tuple Proven ((V).mem, v) [w z b p] using (InternalProofConjunction.proved_rename (OriginalAxiomCodeTest.test false))

include hM
theorem numeral (k : Nat) {w} (ow : ConstructibleParameters.omegaValue (V).mem w) :
    ∃ j, (V).mem j w ∧ Num (M := M) k j := by
  let v : Fin 1 → (V).Domain := fun _ => w
  have e := SourceInterpretation.read v (SyntaxNumerals.exists_numeral (SourceInterpretation.zf hM v) k 0
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)))
  obtain ⟨j,hj,num⟩ := e
  exact ⟨j,hj,(num_at (Fin.lastCases (motive := fun _ => (V).Domain) j v) k (Fin.last 1)).mp num⟩

/-- Code a finite tuple of arbitrary actual terms as the original checker's image list.
The length is the chosen numeral; every field is read from the very same list. -/
theorem arguments {k : Nat} {w z b l} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (zw : (V).mem z w) (bw : (V).mem b w) (nl : Num (M := M) k l)
    (xs : Fin k → (V).Domain) (typed : ∀ i, Term (M := M) w z b (xs i)) :
    ∃ L, Table (M := M) w l z b L ∧ ∀ (i : Fin k) j, Num (M := M) i.val j → Field (M := M) w L j (xs i) := by
  let v : Fin (k+4) → (V).Domain := w ::: l ::: z ::: b ::: xs
  let ix := fun i : Fin k => i.succ.succ.succ.succ
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have types (i : Fin k) : Source.Derives Γ (SyntaxTermSyntax.term 0 2 3 (ix i)) :=
    .hyp ((term_at v 0 2 3 (ix i)).mpr (typed i))
  have all := SyntaxForestSyntax.intro_inputs k 0 ix (fun i => SyntaxTerms.range zf _ _ _ _ omega (types i))
  obtain ⟨L,_,forest⟩ := SourceInterpretation.read v (SyntaxForests.exists_forest zf k 0 ix omega all)
  let e := Fin.lastCases (motive := fun _ => (V).Domain) L v
  let u := fun j : Fin (k+4) => j.castSucc
  let top := Fin.last (k+4)
  let Δ := SourceInterpretation.valuation (V).mem e
  have lift {φ : Source.Formula (k+4)} (h : Source.Derives Γ φ) : Source.Derives Δ (φ.rename u) := .hyp (by
    apply (DefinableMinimaChoice.realize_rename _ _ _ _).mpr
    simpa only [e,u,Fin.lastCases_castSucc] using SourceInterpretation.read v h)
  have om := SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename _ u) (lift omega)
  have hf : Source.Derives Δ (SyntaxForestSyntax.forest k (u 0) (u ∘ ix) top) := .hyp forest
  have ctx : Source.Derives Γ (SyntaxTermSyntax.contexts 0 2 3) := .hyp ⟨zw,bw⟩
  have nlen : Source.Derives Γ (SyntaxNumeralSyntax.numeral k 1) := .hyp ((num_at v k 1).mpr nl)
  have table := ArgumentForestTyping.list_of_forest (SourceInterpretation.zf hM e) k (u 0) (u 1) (u 2) (u 3) top (u ∘ ix) om
    (SyntaxRenameQuerySyntax.of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (lift nlen))
    (SyntaxRenameQuerySyntax.of_eq (SyntaxTermSyntax.contexts_rename _ _ _ u) (lift ctx)) hf
    (ArgumentForestProgramSyntax.intro_typed _ _ _ _ _ (fun i =>
      SyntaxRenameQuerySyntax.of_eq (SyntaxTermSyntax.term_rename _ _ _ _ u) (lift (types i))))
  refine ⟨L,?_,?_⟩
  · have t := (table_at e (u 0) (u 1) (u 2) (u 3) top).mp (SourceInterpretation.read e table)
    simp only [e,u,top,Fin.lastCases_castSucc,Fin.lastCases_last] at t
    exact t
  intro i j nj
  let f := j ::: e
  let up := fun t : Fin (k+5) => t.succ
  let Θ := SourceInterpretation.valuation (V).mem f
  have move {φ : Source.Formula (k+5)} (h : Source.Derives Δ φ) : Source.Derives Θ (φ.rename up) :=
    .hyp ((DefinableMinimaChoice.realize_rename _ _ _ _).mpr (SourceInterpretation.read e h))
  have law := SyntaxForestFieldValues.field_at (SourceInterpretation.zf hM f) k (up (u 0)) (up ∘ u ∘ ix) (up top)
    i 0 (up (u (ix i))) (SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename _ up) (move om))
    (SyntaxRenameQuerySyntax.of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ up) (move hf)) (.hyp ((num_at f i.val 0).mpr nj))
  have out := (field_at f (up (u 0)) (up top) 0 (up (u (ix i)))).mp (SourceInterpretation.read f (.impE (.conjR law) (.eqRefl _)))
  simpa only [f,cons,up,e,u,ix,top,Fin.cases_zero,Fin.cases_succ,Fin.lastCases_castSucc,Fin.lastCases_last,v] using out

end PPAC.Migration.HenkinAssignment
