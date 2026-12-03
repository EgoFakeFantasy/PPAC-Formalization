import PPAC.Migration.HenkinIndex

namespace PPAC.Migration.HenkinAtoms
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
def cons {α : Type} {n} (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
local infixr:65 " ::: " => cons
theorem map_cons {α β : Type} (f : α → β) {n} (x : α) (xs : Fin n → α) :
    (fun j => f ((x ::: xs) j)) = (f x ::: (fun j => f (xs j))) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j
theorem map_nil {α β : Type} (f : α → β) : (fun j => f (Fin.elim0 j)) = (Fin.elim0 : Fin 0 → β) :=
  funext (fun j => j.elim0)

def VariableCode (bound : Bool) (w k t : (V).Domain) := Source.Formula.Realize (V).mem (w ::: k ::: t ::: Fin.elim0)
  (SyntaxVariableSyntax.code bound 0 1 2)

theorem variable_at {m} (v : Fin m → (V).Domain) (bound : Bool) (w k t : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxVariableSyntax.code bound w k t) ↔ VariableCode (M := M) bound (v w) (v k) (v t) := by
  let r : Fin 3 → Fin m := w ::: k ::: t ::: Fin.elim0
  have e := SyntaxVariableSyntax.code_rename bound (0 : Fin 3) 1 2 r
  change _ = SyntaxVariableSyntax.code bound w k t at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,VariableCode,map_cons,map_nil]

abbrev Var (w k t : (V).Domain) := VariableCode (M := M) false w k t

theorem var_at {m} (v : Fin m → (V).Domain) (w k t : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxVariableSyntax.code false w k t) ↔ Var (M := M) (v w) (v k) (v t) :=
  variable_at v false w k t

def Term (w z b t : (V).Domain) := Source.Formula.Realize (V).mem (w ::: z ::: b ::: t ::: Fin.elim0) (SyntaxTermSyntax.term 0 1 2 3)

theorem term_at {m} (v : Fin m → (V).Domain) (w z b t : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxTermSyntax.term w z b t) ↔ Term (M := M) (v w) (v z) (v b) (v t) := by
  let r : Fin 4 → Fin m := w ::: z ::: b ::: t ::: Fin.elim0
  have e := SyntaxTermSyntax.term_rename (0 : Fin 4) 1 2 3 r
  change _ = SyntaxTermSyntax.term w z b t at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Term,map_cons,map_nil]

def Equality (w t s n : (V).Domain) := Source.Formula.Realize (V).mem (w ::: t ::: s ::: n ::: Fin.elim0) (SyntaxAtomSyntax.equalCode 0 1 2 3)

theorem equality_at {m} (v : Fin m → (V).Domain) (w t s n : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxAtomSyntax.equalCode w t s n) ↔ Equality (M := M) (v w) (v t) (v s) (v n) := by
  let r : Fin 4 → Fin m := w ::: t ::: s ::: n ::: Fin.elim0
  have e := SyntaxAtomSyntax.equalCode_rename (0 : Fin 4) 1 2 3 r
  change _ = SyntaxAtomSyntax.equalCode w t s n at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Equality,map_cons,map_nil]

def Symbol (w sym : (V).Domain) := Source.Formula.Realize (V).mem (w ::: sym ::: Fin.elim0) (SyntaxAtomSyntax.zeroScalar 0 1)

theorem symbol_at {m} (v : Fin m → (V).Domain) (w sym : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxAtomSyntax.zeroScalar w sym) ↔ Symbol (M := M) (v w) (v sym) := by
  let r : Fin 2 → Fin m := w ::: sym ::: Fin.elim0
  have e := SyntaxAtomSyntax.zeroScalar_rename (0 : Fin 2) 1 r
  change _ = SyntaxAtomSyntax.zeroScalar w sym at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Symbol,map_cons,map_nil]

def Member (w sym t s n : (V).Domain) := Source.Formula.Realize (V).mem (w ::: sym ::: t ::: s ::: n ::: Fin.elim0) (SyntaxAtomSyntax.memberCode 0 1 2 3 4)

theorem member_at {m} (v : Fin m → (V).Domain) (w sym t s n : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxAtomSyntax.memberCode w sym t s n) ↔ Member (M := M) (v w) (v sym) (v t) (v s) (v n) := by
  let r : Fin 5 → Fin m := w ::: sym ::: t ::: s ::: n ::: Fin.elim0
  have e := SyntaxAtomSyntax.memberCode_rename (0 : Fin 5) 1 2 3 4 r
  change _ = SyntaxAtomSyntax.memberCode w sym t s n at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Member,map_cons,map_nil]

def NameTerm (w r b t : (V).Domain) := ∃ k, HenkinIndex.Index (M := M) w r b k ∧ Var (M := M) w k t

def name_m {n} (w r b t : Fin n) : Project.Formula 1 n := .existsE (.conj
  (HenkinIndex.index_m w.succ r.succ b.succ 0) (ProjectSyntax.encode id (SyntaxVariableSyntax.code false w.succ 0 t.succ)))

@[simp] theorem name_closed {n} (w r b t : Fin n) : (name_m w r b t).FreeClosed := by
  simp -implicitDefEqProofs [name_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

include hM
theorem name_at {n} (v : Env V n) (w r b t : Fin n) : Project.Formula.satisfies v (name_m w r b t) ↔
    NameTerm (M := M) (v.bound w) (v.bound r) (v.bound b) (v.bound t) := by
  simp only [name_m,NameTerm,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    HenkinIndex.index_at hM,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),var_at]
  rfl

attribute [local irreducible] SyntaxVariableSyntax.code SyntaxTermSyntax.term SyntaxAtomSyntax.equalCode SyntaxAtomSyntax.memberCode

theorem name_exists {w r b} (ow : ConstructibleParameters.omegaValue (V).mem w) (bw : (V).mem b w) (rb : (V).mem r b) :
    ∃ t, NameTerm (M := M) w r b t := by
  obtain ⟨k,idx⟩ := HenkinIndex.exists_index hM ow bw rb
  let v : Fin 2 → (V).Domain := w ::: k ::: Fin.elim0
  have out := SourceInterpretation.read v (SyntaxVariables.exists_code (SourceInterpretation.zf hM v) false 0 1
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp idx.1))
  simp -implicitDefEqProofs only [SyntaxVariableSyntax.existsCode,Source.Formula.Realize,var_at,Fin.lastCases_castSucc,Fin.lastCases_last] at out
  obtain ⟨t,_,ht⟩ := out
  exact ⟨t,k,idx,ht⟩

theorem name_unique {w r b t s} (ow : ConstructibleParameters.omegaValue (V).mem w) (rw' : (V).mem r w)
    (nt : NameTerm (M := M) w r b t) (ns : NameTerm (M := M) w r b s) : t = s := by
  obtain ⟨i,hi,ti⟩ := nt
  obtain ⟨j,hj,sj⟩ := ns
  obtain rfl := HenkinIndex.unique hM ow rw' hi hj
  let v : Fin 4 → (V).Domain := w ::: i ::: t ::: s ::: Fin.elim0
  exact SourceInterpretation.read v (SyntaxVariables.unique (SourceInterpretation.zf hM v) false 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((var_at v 0 1 2).mpr ti)) (.hyp ((var_at v 0 1 3).mpr sj)))

theorem name_typed {w z r b t} (ow : ConstructibleParameters.omegaValue (V).mem w) (zw : (V).mem z w) (bw : (V).mem b w)
    (rw' : (V).mem r w) (nt : NameTerm (M := M) w r b t) : Term (M := M) w z b t := by
  obtain ⟨i,idx,ti⟩ := nt
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: t ::: i ::: Fin.elim0
  exact (term_at v 0 1 2 3).mp (SourceInterpretation.read v (SyntaxTermSyntax.intro_term false 0 1 2 3 4
    (.hyp ⟨⟨zw,bw⟩,HenkinIndex.bound hM ow rw' idx⟩) (.hyp ((var_at v 0 4 3).mpr ti))))

theorem equality_exists {w z b x y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tx : Term (M := M) w z b x) (ty : Term (M := M) w z b y) : ∃ n, Equality (M := M) w x y n ∧ HenkinRebase.Typed (M := M) w z b n := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: x ::: y ::: Fin.elim0
  have out := SourceInterpretation.read v (FormulaCodeConstructors.equal (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.conjI (.hyp ((term_at v 0 1 2 3).mpr tx)) (.hyp ((term_at v 0 1 2 4).mpr ty))))
  obtain ⟨n,hn⟩ := out
  let e := Fin.lastCases (motive := fun _ => (V).Domain) n v
  have he := (equality_at e (0 : Fin 5).castSucc (3 : Fin 5).castSucc (4 : Fin 5).castSucc (Fin.last 5)).mp
    (by simpa only [SyntaxAtomSyntax.equalCode,SyntaxAtomSyntax.two_map] using hn.1.2.1)
  have ht := (HenkinRebase.typed_at e (0 : Fin 5).castSucc (1 : Fin 5).castSucc (2 : Fin 5).castSucc (Fin.last 5)).mp hn.1.2.2
  exact ⟨n,he,ht⟩

theorem member_exists {w z b x y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tx : Term (M := M) w z b x) (ty : Term (M := M) w z b y) :
    ∃ sym n, Symbol (M := M) w sym ∧ Member (M := M) w sym x y n ∧ HenkinRebase.Typed (M := M) w z b n := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: x ::: y ::: Fin.elim0
  have out := SourceInterpretation.read v (FormulaCodeConstructors.membership (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((term_at v 0 1 2 3).mpr tx)) (.hyp ((term_at v 0 1 2 4).mpr ty)))
  obtain ⟨sym,hs,n,hn⟩ := out
  let e := Fin.lastCases (motive := fun _ => (V).Domain) sym v
  let f := Fin.lastCases (motive := fun _ => (V).Domain) n e
  have hsym := (symbol_at e (0 : Fin 5).castSucc (Fin.last 5)).mp hs
  have he := (member_at f (0 : Fin 5).castSucc.castSucc (Fin.last 5).castSucc (3 : Fin 5).castSucc.castSucc
    (4 : Fin 5).castSucc.castSucc (Fin.last 6)).mp
    (by simpa only [SyntaxAtomSyntax.memberCode,SyntaxAtomSyntax.three_map] using hn.1.2.1)
  have ht := (HenkinRebase.typed_at f (0 : Fin 5).castSucc.castSucc (1 : Fin 5).castSucc.castSucc (2 : Fin 5).castSucc.castSucc (Fin.last 6)).mp hn.1.2.2
  exact ⟨sym,n,hsym,he,ht⟩

end PPAC.Migration.HenkinAtoms
