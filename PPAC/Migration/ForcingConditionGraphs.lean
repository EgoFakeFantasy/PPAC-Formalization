/- Internal graphs for the actual permutations in pinned
ForcingNames.ConditionAction. Reuses the original functionOn formula and
YesMetaZFC's identity-schema, inverse and composition graph constructions. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ForcingClassEvaluation
import YesMetaZFC.SetTheory.FunctionConstruction

namespace PPAC.Migration.ForcingConditionGraphs
ppac_model M in_universe u qualified_project source_formulas
set_option maxRecDepth 4096

def FunctionOn (P r : M.Carrier .set) : Prop :=
  (∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z r →
    ∃ x y, (Definitional.Project.FirstOrderSemantics.reduct M).mem x P ∧ PureKuratowski.Code M z x y) ∧
  ∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x P →
    ∃ y, PureKuratowski.PairMember M x y r ∧ ∀ z, PureKuratowski.PairMember M x z r → z = y

theorem functionOn_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P r : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (Source.SetLanguage.functionOn r P) ↔
      FunctionOn (v P) (v r) := by
  rw [GraphSyntax.functionOn_original]
  simp only [GraphSyntax.functionOn, GraphSyntax.entriesOn, GraphSyntax.entryOn, GraphSyntax.totalOn,
    GraphSyntax.valueExists, GraphSyntax.valueAt, ← GraphSyntax.edge_original, Formula.Realize,
    KuratowskiZF.source_code, KuratowskiZF.source_edge, Fin.lastCases_last, Fin.lastCases_castSucc, FunctionOn]
  rfl

def endomap {m : Nat} (P r : Fin m) : Formula m :=
  (Source.SetLanguage.functionOn r P).conj (.all (.all
    ((Source.SetLanguage.edge r.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).imp
      (.mem (Fin.last (m+1)) P.castSucc.castSucc))))

def Endomap (P r : M.Carrier .set) : Prop :=
  FunctionOn P r ∧ ∀ x y, PureKuratowski.PairMember M x y r →
    (Definitional.Project.FirstOrderSemantics.reduct M).mem y P

theorem endomap_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P r : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (endomap P r) ↔ Endomap (v P) (v r) := by
  simp only [endomap, Formula.Realize, functionOn_semantics (M := M), KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc, Endomap]
  rfl

def permutation {m : Nat} (P r : Fin m) : Formula m :=
  (endomap P r).conj ((Formula.all (.all (.all
    ((Source.SetLanguage.edge r.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+2))).imp
      ((Source.SetLanguage.edge r.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))).imp
        (.equal (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc)))))).conj
    (.all ((Formula.mem (Fin.last m) P.castSucc).imp (.ex
      ((Formula.mem (Fin.last (m+1)) P.castSucc.castSucc).conj
        (Source.SetLanguage.edge r.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc))))))

def Permutation (P r : M.Carrier .set) : Prop :=
  Endomap P r ∧ (∀ x y z, PureKuratowski.PairMember M x z r → PureKuratowski.PairMember M y z r → x = y) ∧
    ∀ y, (Definitional.Project.FirstOrderSemantics.reduct M).mem y P →
      ∃ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x P ∧ PureKuratowski.PairMember M x y r

theorem permutation_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P r : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (permutation P r) ↔ Permutation (v P) (v r) := by
  simp only [permutation, Formula.Realize, endomap_semantics (M := M), KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc, Permutation]
  rfl

theorem function_input {P r x y : M.Carrier .set} (h : FunctionOn P r) (he : PureKuratowski.PairMember M x y r) :
    (Definitional.Project.FirstOrderSemantics.reduct M).mem x P := by
  obtain ⟨code, hCode, hMem⟩ := he
  obtain ⟨x', y', hx, hCode'⟩ := h.1 code hMem
  obtain ⟨hx', _⟩ := PureKuratowski.code_injective hCode hCode'
  exact hx'.symm ▸ hx

theorem function_domain_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D E f : M.Carrier .set} (hd : FunctionOn D f) (he : FunctionOn E f) : D = E := by
  apply (ModelTransfer.extensionality hM).eq_of_same_members
  intro i
  exact ⟨fun hi => (hd.2 i hi).elim fun _ h => function_input he h.1,
    fun hi => (he.2 i hi).elim fun _ h => function_input hd h.1⟩

theorem function_unique {P r x y z : M.Carrier .set} (h : FunctionOn P r)
    (hy : PureKuratowski.PairMember M x y r) (hz : PureKuratowski.PairMember M x z r) : y = z := by
  obtain ⟨value, _, hu⟩ := h.2 x (function_input h hy)
  exact (hu y hy).trans (hu z hz).symm

/-- The same internal graph supplies functionality on the source and membership in the target. -/
theorem native_function_with_range (hM : FirstOrder.Theory.Models M nativeZF) (S T f : M.Carrier .set) :
    (FunctionOn S f ∧ ∀ x y, PureKuratowski.PairMember M x y f →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem y T) ↔ (Definitional.Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo
      (KuratowskiZF.interpretation hM) f S T := by
  constructor
  · intro h
    refine ⟨⟨?_,fun x y z hy hz => function_unique h.1 hy hz⟩,?_,?_⟩
    · intro z hz
      obtain ⟨x,y,_,hc⟩ := h.1.1 z hz
      exact ⟨x,y,hc⟩
    · intro x
      exact ⟨fun hx => by obtain ⟨y,hy,_⟩ := h.1.2 x hx; exact ⟨y,hy⟩,
        fun ⟨y,hy⟩ => function_input h.1 hy⟩
    · intro x hx
      obtain ⟨y,hy,_⟩ := h.1.2 x hx
      exact ⟨y,h.2 x y hy,hy⟩
  · intro h
    refine ⟨⟨?_,?_⟩,fun _ _ he => h.output_mem_of_pairMember he⟩
    · intro z hz
      obtain ⟨x,y,hc⟩ := h.1.1 z hz
      exact ⟨x,y,h.input_mem_of_pairMember ⟨z,hc,hz⟩,hc⟩
    · intro x hx
      obtain ⟨y,_,hy⟩ := h.2.2 x hx
      exact ⟨y,hy,fun z hz => h.1.2 x z y hz hy⟩

theorem native_endomap (hM : FirstOrder.Theory.Models M nativeZF) (P r : M.Carrier .set) :
    Endomap P r ↔ (Definitional.Project.FirstOrderSemantics.reduct M).IsSetFunctionFromTo
      (KuratowskiZF.interpretation hM) r P P :=
  native_function_with_range hM P P r

theorem native_permutation (hM : FirstOrder.Theory.Models M nativeZF) (P r : M.Carrier .set) :
    Permutation P r ↔ (Definitional.Project.FirstOrderSemantics.reduct M).IsSetBijectionFromTo
      (KuratowskiZF.interpretation hM) r P P := by
  constructor
  · intro h
    exact ⟨⟨(native_endomap hM P r).mp h.1, h.2.1⟩, h.2.2⟩
  · intro h
    exact ⟨(native_endomap hM P r).mpr h.1.1, h.1.2, h.2⟩

def identityGraph {m : Nat} (P r : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge r.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    ((Formula.mem (Fin.last m).castSucc P.castSucc.castSucc).conj (.equal (Fin.last m).castSucc (Fin.last (m+1))))))

def IdentityGraph (P r : M.Carrier .set) : Prop :=
  ∀ x y, PureKuratowski.PairMember M x y r ↔ (Definitional.Project.FirstOrderSemantics.reduct M).mem x P ∧ x = y

theorem identityGraph_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P r : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (identityGraph P r) ↔ IdentityGraph (v P) (v r) := by
  simp only [identityGraph, Source.Formula.iff, Formula.Realize, KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc, IdentityGraph]
  exact forall_congr' (fun _ => forall_congr' (fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩))

def inverseGraph {m : Nat} (r s : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge r.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    (Source.SetLanguage.edge s.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc)))

def InverseGraph (r s : M.Carrier .set) : Prop :=
  ∀ x y, PureKuratowski.PairMember M x y r ↔ PureKuratowski.PairMember M y x s

theorem inverseGraph_semantics {m : Nat} (v : Fin m → M.Carrier .set) (r s : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (inverseGraph r s) ↔ InverseGraph (v r) (v s) := by
  simp only [inverseGraph, Source.Formula.iff, Formula.Realize, KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc, InverseGraph]
  exact forall_congr' (fun _ => forall_congr' (fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩))

def compositionGraph {m : Nat} (P r s t : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge t.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    ((Formula.mem (Fin.last m).castSucc P.castSucc.castSucc).conj (.ex
      ((Source.SetLanguage.edge s.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+2))).conj
        (Source.SetLanguage.edge r.castSucc.castSucc.castSucc (Fin.last (m+2)) (Fin.last (m+1)).castSucc))))))

def CompositionGraph (P r s t : M.Carrier .set) : Prop :=
  ∀ x z, PureKuratowski.PairMember M x z t ↔ (Definitional.Project.FirstOrderSemantics.reduct M).mem x P ∧
    ∃ y, PureKuratowski.PairMember M x y s ∧ PureKuratowski.PairMember M y z r

source_readback compositionGraph_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P r s t : Fin m)
    compositionGraph as_relation CompositionGraph in_model M at_env v on [P, r, s, t] := by
  simp only [compositionGraph, Source.Formula.iff, Formula.Realize, KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc, CompositionGraph]
  exact forall_congr' (fun _ => forall_congr' (fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩))

/-- The general donor function constructor retains exact pairs, unlike its
existence-only identity-bijection corollary. No new graph construction. -/
theorem exists_identity (hM : FirstOrder.Theory.Models M nativeZF) (P : M.Carrier .set) :
    ∃ r, Permutation P r ∧ IdentityGraph P r := by
  let env : SetTheory.Env (Definitional.Project.FirstOrderSemantics.reduct M) 0 := ⟨Fin.elim0, fun _ => P⟩
  have hv := Definitional.Project.Formula.denote_identityValue_iff (ModelTransfer.extensionality hM) env
  obtain ⟨r, hr, he⟩ := SetTheory.ZF.exists_setFunctionFromTo_of_denote
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM)
    Definitional.Project.BinarySchema.identityValue env (source := P) (target := P)
    (fun x _ => ⟨x, (hv x x).mpr rfl⟩)
    (fun x _ y z hy hz => ((hv x y).mp hy).symm.trans ((hv x z).mp hz))
    (fun x y hx hy => (hv x y).mp hy ▸ hx)
  have hi : IdentityGraph P r := by
    intro x y
    exact (he x y).trans (and_congr Iff.rfl (hv x y))
  refine ⟨r, ⟨(native_endomap hM P r).mpr hr, ?_, ?_⟩, hi⟩
  · intro x y z hx hy
    exact ((hi x z).mp hx).2.trans ((hi y z).mp hy).2.symm
  · intro y hy
    exact ⟨y, hy, (hi y y).mpr ⟨hy, rfl⟩⟩

theorem exists_inverse (hM : FirstOrder.Theory.Models M nativeZF) {P r : M.Carrier .set}
    (hr : Permutation P r) : ∃ s, Permutation P s ∧ InverseGraph r s := by
  obtain ⟨s, hs, he⟩ := SetTheory.ZF.exists_inverseBijectionWithPairs
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) ((native_permutation hM P r).mp hr)
  exact ⟨s, (native_permutation hM P s).mpr hs, fun x y => (he y x).symm⟩

theorem exists_composition (hM : FirstOrder.Theory.Models M nativeZF) {P r s : M.Carrier .set}
    (hr : Permutation P r) (hs : Permutation P s) : ∃ t, Permutation P t ∧ CompositionGraph P r s t := by
  obtain ⟨t, ht, he⟩ := SetTheory.ZF.exists_compositionFunction
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM)
    ((native_endomap hM P s).mp hs.1) ((native_endomap hM P r).mp hr.1)
  refine ⟨t, ⟨(native_endomap hM P t).mpr ht, ?_, ?_⟩, he⟩
  · intro x y z hx hy
    obtain ⟨_, mx, hxm, hmx⟩ := (he x z).mp hx
    obtain ⟨_, my, hym, hmy⟩ := (he y z).mp hy
    have hm := hr.2.1 mx my z hmx hmy
    subst my
    exact hs.2.1 x y mx hxm hym
  · intro z hz
    obtain ⟨y, hy, hyr⟩ := hr.2.2 z hz
    obtain ⟨x, hx, hxs⟩ := hs.2.2 y hy
    exact ⟨x, hx, (he x z).mpr ⟨hx, y, hxs, hyr⟩⟩

/-- If the product is s ∘ pi then its inverse followed on the right by s equals the inverse of pi. -/
theorem cancel_product_inverse {I s pi inv product productInv : M.Carrier .set}
    (hs : Permutation I s) (hp : Permutation I pi) (hi : Permutation I inv)
    (inverse : InverseGraph pi inv) (comp : CompositionGraph I s pi product)
    (productInverse : InverseGraph product productInv) : CompositionGraph I productInv s inv := by
  intro x z
  constructor
  · intro hxz
    have hx := function_input hi.1.1 hxz
    obtain ⟨y,hxy,_⟩ := hs.1.1.2 x hx
    have hzx := (inverse z x).mpr hxz
    exact ⟨hx,y,hxy,(productInverse z y).mp ((comp z y).mpr ⟨function_input hp.1.1 hzx,x,hzx,hxy⟩)⟩
  · rintro ⟨_,y,hxy,hyz⟩
    obtain ⟨_,t,hzt,hty⟩ := (comp z y).mp ((productInverse z y).mpr hyz)
    exact (inverse z x).mp ((hs.2.1 t x y hty hxy) ▸ hzt)

end PPAC.Migration.ForcingConditionGraphs
