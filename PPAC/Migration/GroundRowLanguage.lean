import PPAC.Migration.KuratowskiZF
import PPAC.Migration.GodelDefRecursion
import PPAC.Migration.HenkinAtoms
import PPAC.Migration.ForcingTupleStabilizer
import PPAC.Migration.Internal.HornBinderSyntax

namespace PPAC.Migration.GroundRowLanguage
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
variable {N : FirstOrder.Structure.{0,0,0,0} ℒ}
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
local notation "G" => Project.FirstOrderSemantics.reduct N
local infixr:65 " ::: " => HenkinAtoms.cons

/-- A tuple is extended by pairing the new bound variable with the old tuple.
The unused tail can be any ground object. -/
def Packed (N : FirstOrder.Structure.{0,0,0,0} ℒ) : {n : Nat} → (Fin n → N.Carrier .set) → N.Carrier .set → Prop
  | 0, _, _ => True
  | n+1, v, s => ∃ t, PureKuratowski.Code N s (v (Fin.last n)) t ∧ Packed N (fun i => v i.castSucc) t

theorem Packed.push {n} {v : Fin n → N.Carrier .set} {s x next : N.Carrier .set} (p : Packed N v s)
    (code : PureKuratowski.Code N next x s) : Packed N (Fin.lastCases x v) next := by
  exact ⟨s,by simpa only [Fin.lastCases_last] using code,by simpa only [Fin.lastCases_castSucc] using p⟩

theorem pack_exists (zf : FirstOrder.Theory.Models N nativeZF) (seed : N.Carrier .set) {n} (v : Fin n → N.Carrier .set) :
    ∃ s, Packed N v s := by
  induction n with
  | zero => exact ⟨seed,True.intro⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih (fun i => v i.castSucc)
    obtain ⟨s,code⟩ := KuratowskiZF.exists_code zf (v (Fin.last n)) t
    exact ⟨s,t,code,ht⟩

/-- The fixed ground formula decoding one column of a tuple. -/
def field : (n : Nat) → Fin n → {m : Nat} → Fin m → Fin m → Source.Formula m
  | 0, i, _, _, _ => i.elim0
  | n+1, i, m, s, x => Fin.lastCases
    (.ex (PairSyntax.ordered s.castSucc x.castSucc (Fin.last m)))
    (fun j => .ex (.ex (.conj (PairSyntax.ordered s.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1)))
      (field n j (Fin.last (m+1)) x.castSucc.castSucc)))) i

theorem field_at {n m} (vals : Fin n → N.Carrier .set) (v : Fin m → N.Carrier .set) (s x : Fin m)
    (p : Packed N vals (v s)) (i : Fin n) :
    Source.Formula.Realize (G).mem v (field n i s x) ↔ v x = vals i := by
  induction n generalizing m with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨tail,pair,rest⟩ := p
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [field,Fin.lastCases_last,Source.Formula.Realize,KuratowskiZF.source_code,Fin.lastCases_castSucc]
      constructor
      · rintro ⟨t,code⟩
        exact (PureKuratowski.code_injective code pair).1
      · intro eq
        exact ⟨tail,eq.symm ▸ pair⟩
    · simp only [field,Fin.lastCases_castSucc,Source.Formula.Realize,KuratowskiZF.source_code,Fin.lastCases_last]
      constructor
      · rintro ⟨x',t,code,atT⟩
        obtain ⟨eq₁,eq₂⟩ := PureKuratowski.code_injective code pair
        rw [eq₁,eq₂] at atT
        simpa only [Fin.lastCases_castSucc] using (ih (fun k => vals k.castSucc) (Fin.lastCases tail (Fin.lastCases (vals (Fin.last n)) v))
          (Fin.last (m+1)) x.castSucc.castSucc (by simpa only [Fin.lastCases_last] using rest) j).mp atT
      · intro eq
        let e : Fin (m+2) → N.Carrier .set := Fin.lastCases tail (Fin.lastCases (vals (Fin.last n)) v)
        refine ⟨vals (Fin.last n),tail,pair,(ih (fun k => vals k.castSucc) e (Fin.last (m+1)) x.castSucc.castSucc ?_ j).mpr ?_⟩
        · simpa only [e,Fin.lastCases_last] using rest
        · simpa only [e,Fin.lastCases_castSucc] using eq

/-- The graph of tuple formation, using the original ordered-pair formula. -/
def layout : (n : Nat) → {m : Nat} → (Fin n → Fin m) → Fin m → Source.Formula m
  | 0, _, _, t => .equal t t
  | n+1, m, cols, t => .ex (.conj (PairSyntax.ordered t.castSucc (cols (Fin.last n)).castSucc (Fin.last m))
    (layout n (fun i => (cols i.castSucc).castSucc) (Fin.last m)))

theorem layout_at {m} (v : Fin m → N.Carrier .set) (n) (cols : Fin n → Fin m) (t : Fin m) :
    Source.Formula.Realize (G).mem v (layout n cols t) ↔ Packed N (v ∘ cols) (v t) := by
  induction n generalizing m with
  | zero => exact ⟨fun _ => trivial,fun _ => rfl⟩
  | succ n ih =>
    simp only [layout,Source.Formula.Realize,KuratowskiZF.source_code,Fin.lastCases_last,Fin.lastCases_castSucc,Packed]
    apply exists_congr
    intro tail
    apply and_congr Iff.rfl
    simpa only [Function.comp_def,Fin.lastCases_castSucc,Fin.lastCases_last] using
      ih (Fin.lastCases tail v) (fun i => (cols i.castSucc).castSucc) (Fin.last m)

def relation (p : Source.Formula 2) : Project.BinarySchema 0 := ⟨ProjectSyntax.encode id p,ProjectSyntax.freeClosed ..⟩

theorem relation_at (zf : FirstOrder.Theory.Models N nativeZF) (env : Env G 0) (p : Source.Formula 2) (s y : N.Carrier .set) :
    (relation p).denote env s y ↔ Source.Formula.Realize (G).mem (y ::: s ::: Fin.elim0) p := by
  apply (GodelDefRecursion.encode_semantics (ModelTransfer.extensionality zf) p id ((env.push s).push y)).trans
  have eq : (fun i : Fin 2 => ((env.push s).push y).bound (id i)) = (y ::: s ::: Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  exact Iff.of_eq (congrArg (fun a => Source.Formula.Realize (G).mem a p) eq)

def pushRel : Source.Formula 2 := .ex (PairSyntax.ordered (0 : Fin 2).castSucc (Fin.last 2) (1 : Fin 2).castSucc)

theorem push_at (s y : N.Carrier .set) :
    Source.Formula.Realize (G).mem (y ::: s ::: Fin.elim0) pushRel ↔ ∃ x, PureKuratowski.Code N y x s := by
  simp only [pushRel,Source.Formula.Realize,KuratowskiZF.source_code,Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

def extend {m} {α : Type} (v : Fin m → α) : (n : Nat) → (Fin n → α) → Fin (m+n) → α
  | 0, _ => v
  | n+1, xs => Fin.lastCases (xs (Fin.last n)) (extend v n (fun j => xs j.castSucc))

theorem extend_old {m} {α : Type} (v : Fin m → α) (n) (xs : Fin n → α) (i : Fin m) :
    extend v n xs (Internal.HornBinderSyntax.old n i) = v i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fin.lastCases (xs (Fin.last n)) (extend v n (fun j => xs j.castSucc)) (Internal.HornBinderSyntax.old n i).castSucc = v i
    rw [Fin.lastCases_castSucc]
    exact ih _

theorem extend_slot {m} {α : Type} (v : Fin m → α) (n) (xs : Fin n → α) (i : Fin n) :
    extend v n xs (Internal.HornBinderSyntax.slot n i) = xs i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    exact Fin.lastCases (by
      simp only [Internal.HornBinderSyntax.slot,Fin.lastCases_last,extend]
      exact Fin.lastCases_last)
      (fun j => by simp only [extend,Internal.HornBinderSyntax.slot,Fin.lastCases_castSucc]; exact ih _ j) i

private theorem exists_at {m} (v : Fin m → N.Carrier .set) (n) (φ : Source.Formula (m+n)) :
    Source.Formula.Realize (G).mem v (Internal.HornBinderSyntax.existsMany n φ) ↔
      ∃ xs, Source.Formula.Realize (G).mem (extend v n xs) φ := by
  induction n with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ n ih =>
    rw [Internal.HornBinderSyntax.existsMany,ih]
    constructor
    · rintro ⟨xs,a,h⟩
      refine ⟨Fin.lastCases a xs,?_⟩
      have tail : (fun j : Fin n => Fin.lastCases a xs j.castSucc) = xs := funext (fun _ => Fin.lastCases_castSucc _)
      change Source.Formula.Realize (G).mem (Fin.lastCases (Fin.lastCases a xs (Fin.last n)) (extend v n _)) φ
      rw [Fin.lastCases_last,tail]
      exact h
    · rintro ⟨xs,h⟩
      exact ⟨fun i => xs i.castSucc,xs (Fin.last n),h⟩

/-- Bind every field of the input tuple once and apply the given source
formula without expanding its connectives in the forcing checker. -/
def fixed {n} (φ : Source.Formula n) : Source.Formula 2 :=
  let s := Internal.HornBinderSyntax.old n (1 : Fin 2)
  let cols := @Internal.HornBinderSyntax.slot 2 n
  Internal.HornBinderSyntax.existsMany n ((ForcingSound.conjunction ((List.finRange n).map
    (fun i => field n i s (cols i)))).conj (φ.rename cols))

theorem fixed_at {n} (φ : Source.Formula n) {v : Fin n → N.Carrier .set} {s : N.Carrier .set}
    (p : Packed N v s) (dummy : N.Carrier .set) : Source.Formula.Realize (G).mem (dummy ::: s ::: Fin.elim0) (fixed φ) ↔
    Source.Formula.Realize (G).mem v φ := by
  let u : Fin 2 → N.Carrier .set := dummy ::: s ::: Fin.elim0
  let old := Internal.HornBinderSyntax.old n (1 : Fin 2)
  let cols := @Internal.HornBinderSyntax.slot 2 n
  let e (xs : Fin n → N.Carrier .set) := extend u n xs
  have same xs (i : Fin n) : e xs (cols i) = xs i := extend_slot u n xs i
  have layout (xs : Fin n → N.Carrier .set) : (fun i => e xs (cols i)) = xs := funext (same xs)
  have pack (xs : Fin n → N.Carrier .set) : Packed N v (e xs old) := by
    change Packed N v (extend u n xs (Internal.HornBinderSyntax.old n 1))
    rw [extend_old]
    exact p
  have col xs (i : Fin n) : Source.Formula.Realize (G).mem (e xs) (field n i old (cols i)) ↔ xs i = v i := by
    rw [field_at v (e xs) old (cols i) (pack xs) i,same]
  have read xs : Source.Formula.Realize (G).mem (e xs) (φ.rename cols) ↔ Source.Formula.Realize (G).mem xs φ := by
    simpa only [Function.comp_def,layout] using DefinableMinimaChoice.realize_rename (G).mem φ cols (e xs)
  apply (exists_at u n _).trans
  constructor
  · rintro ⟨xs,fields,hit⟩
    have atFields := (ForcingTupleStabilizer.finite_conjunction (M := N) (e xs) (fun i => field n i old (cols i))).mp fields
    have eq : xs = v := funext (fun i => (col xs i).mp (atFields i))
    exact eq ▸ (read xs).mp hit
  · intro yes
    exact ⟨v,(ForcingTupleStabilizer.finite_conjunction (M := N) (e v) (fun i => field n i old (cols i))).mpr (fun i => (col v i).mpr rfl),
      (read v).mpr yes⟩

/-- Splice a tuple of ground parameters onto the actual assignment. -/
def Appends (N : FirstOrder.Structure.{0,0,0,0} ℒ) : Nat → N.Carrier .set → N.Carrier .set → N.Carrier .set → Prop
  | 0, _, base, out => out = base
  | k+1, param, base, out => ∃ x tail prior, PureKuratowski.Code N param x tail ∧ PureKuratowski.Code N out x prior ∧ Appends N k tail base prior

def appendBody : Nat → {m : Nat} → Fin m → Fin m → Fin m → Source.Formula m
  | 0, _, _, base, out => .equal out base
  | k+1, m, param, base, out =>
    let a := (Fin.last m).castSucc.castSucc
    let b := (Fin.last (m+1)).castSucc
    let c := Fin.last (m+2)
    .ex (.ex (.ex ((PairSyntax.ordered param.castSucc.castSucc.castSucc a b).conj
      ((PairSyntax.ordered out.castSucc.castSucc.castSucc a c).conj (appendBody k b base.castSucc.castSucc.castSucc c)))))

theorem append_at {m} (v : Fin m → N.Carrier .set) (k) (param base out : Fin m) :
    Source.Formula.Realize (G).mem v (appendBody k param base out) ↔ Appends N k (v param) (v base) (v out) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp only [appendBody,Appends,Source.Formula.Realize,KuratowskiZF.source_code,ih,Fin.lastCases_castSucc,Fin.lastCases_last]
    rfl

theorem Appends.total (zf : FirstOrder.Theory.Models N nativeZF) {k} {ps : Fin k → N.Carrier .set} {param} (packed : Packed N ps param) (base : N.Carrier .set) :
    ∃ out, Appends N k param base out := by
  induction k generalizing param with
  | zero => exact ⟨base,rfl⟩
  | succ k ih =>
    obtain ⟨tail,head,left⟩ := packed
    obtain ⟨prior,rec⟩ := ih left
    obtain ⟨out,code⟩ := KuratowskiZF.exists_code zf (ps (Fin.last k)) prior
    exact ⟨out,ps (Fin.last k),tail,prior,head,code,rec⟩

theorem Appends.packed {n k} {v : Fin n → N.Carrier .set} {ps : Fin k → N.Carrier .set} {param base out}
    (left : Packed N v base) (right : Packed N ps param) (h : Appends N k param base out) : Packed N (extend v k ps) out := by
  induction k generalizing param out with
  | zero => exact h.symm ▸ left
  | succ k ih =>
    obtain ⟨tail,head,rest⟩ := right
    obtain ⟨x,t,prior,got,added,rec⟩ := h
    have eq := PureKuratowski.code_injective got head
    rw [eq.1] at added
    rw [eq.2] at rec
    exact (ih rest rec).push added

def flatten (k : Nat) : Source.Formula 2 := .ex (.ex
  ((PairSyntax.ordered (1 : Fin 4) (Fin.last 2).castSucc (Fin.last 3)).conj
    (appendBody k (Fin.last 2).castSucc (Fin.last 3) (0 : Fin 4))))

theorem flatten_at (k) (t y : N.Carrier .set) :
    Source.Formula.Realize (G).mem (y ::: t ::: Fin.elim0) (flatten k) ↔
      ∃ a b, PureKuratowski.Code N t a b ∧ Appends N k a b y := by
  simp only [flatten,Source.Formula.Realize,KuratowskiZF.source_code,append_at,Fin.lastCases_castSucc,Fin.lastCases_last]
  rfl

/-- Even off the ambient omega cut the table may have arbitrary entries.
Overwrite one coordinate without imposing any condition on the other entries. -/
theorem overwrite (zf : FirstOrder.Theory.Models N nativeZF) (f i x : N.Carrier .set) :
    ∃ next, SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zf) f i x next := by
  let J := KuratowskiZF.interpretation zf
  let inner := ModelTransfer.project_models_iff.mp zf
  let env : Env G 3 := ((⟨fun _ => f,fun _ => f⟩ : Env G 1).push i).push x
  let φ : Project.BinarySchema 3 := ⟨.disj (.conj (Project.Formula.extensionalEq (.bound 1) (.bound 3))
    (Project.Formula.extensionalEq .newest (.bound 2))) (.conj (.neg (Project.Formula.extensionalEq (.bound 1) (.bound 3)))
    (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound 4))),
    by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  have law (j y) : φ.denote env j y ↔ (j = i ∧ y = x) ∨ (j ≠ i ∧ (G).PairMember J j y f) := by
    simp only [φ,Project.BinarySchema.denote,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_extensionalEq_iff_eq inner.1,Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_orderedPairMem_iff J]
    rfl
  obtain ⟨p,atP⟩ := KuratowskiZF.exists_code zf i x
  obtain ⟨U,atU⟩ := KP.exists_insert (ZF.modelsKP inner) f p
  obtain ⟨D,cut⟩ := ZF.separation_exists_d inner (Project.UnarySchema.relationMember PureKuratowskiProject.convention φ) env U
  have read (t) := Project.Formula.satisfies_relationMember_iff J φ env t
  refine ⟨D,?_,?_⟩
  · intro t hit
    obtain ⟨j,y,pair,_⟩ := (read t).mp ((cut t).mp hit).2
    exact ⟨j,y,pair⟩
  intro j y
  constructor
  · rintro ⟨t,code,hit⟩
    obtain ⟨j',y',code',yes⟩ := (read t).mp ((cut t).mp hit).2
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective code code'
    exact (law _ _).mp yes
  · intro yes
    obtain ⟨t,code,inside⟩ : ∃ t, PureKuratowski.Code N t j y ∧ (G).mem t U := by
      rcases yes with ⟨rfl,rfl⟩ | ⟨_,q,c,old⟩
      · exact ⟨p,atP,(atU p).mpr (Or.inr rfl)⟩
      · exact ⟨q,c,(atU q).mpr (Or.inl old)⟩
    exact ⟨t,code,(cut t).mpr ⟨inside,(read t).mpr ⟨j,y,code,(law j y).mpr yes⟩⟩⟩

end PPAC.Migration.GroundRowLanguage
