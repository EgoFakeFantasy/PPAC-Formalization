/- Pinned ForcingNames.lean:283-348: the union name includes every common
strengthening. Native Cartesian product and Separation give the exact range;
no choice of a strengthening and no new recursion principle is used. -/
import PPAC.Migration.ForcingPairName

namespace PPAC.Migration.ForcingUnionName
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ReplacementPredicates (paramsUp)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def edgeEntry {n m : Nat} (R : Formula (n+2)) (rho : Fin n → Fin m) (P sigma child q : Fin m) : Formula m :=
  .ex (.ex (.ex ((Source.SetLanguage.edge sigma.castSucc.castSucc.castSucc
    (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc).conj
      ((Source.SetLanguage.edge (Fin.last m).castSucc.castSucc child.castSucc.castSucc.castSucc
        (Fin.last (m+2))).conj ((Formula.mem q.castSucc.castSucc.castSucc P.castSucc.castSucc.castSucc).conj
          ((ReplacementPredicates.rel R (fun i => (rho i).castSucc.castSucc.castSucc)
            q.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc).conj
            (ReplacementPredicates.rel R (fun i => (rho i).castSucc.castSucc.castSucc)
              q.castSucc.castSucc.castSucc (Fin.last (m+2)))))))))

def EdgeEntry {n : Nat} (R : Formula (n+2)) (params : Fin n → M.Carrier .set)
    (P sigma child q : M.Carrier .set) : Prop :=
  ∃ chi p r, PureKuratowski.PairMember M chi p sigma ∧ PureKuratowski.PairMember M child r chi ∧
    (Definitional.Project.FirstOrderSemantics.reduct M).mem q P ∧
      ForcingMapConditions.MapRel R params q p ∧ ForcingMapConditions.MapRel R params q r

theorem edgeEntry_semantics {n m : Nat} (v : Fin m → M.Carrier .set) (R : Formula (n+2))
    (rho : Fin n → Fin m) (P sigma child q : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (edgeEntry R rho P sigma child q) ↔
      EdgeEntry R (fun i => v (rho i)) (v P) (v sigma) (v child) (v q) := by
  simp only [edgeEntry, Formula.Realize, KuratowskiZF.source_edge,
    ForcingMapConditions.rel_semantics (M := M), Fin.lastCases_last, Fin.lastCases_castSucc, EdgeEntry]
  rfl

def entry {n m : Nat} (R : Formula (n+2)) (rho : Fin n → Fin m) (P sigma z : Fin m) : Formula m :=
  .ex (.ex ((PairSyntax.ordered z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
    (edgeEntry R (paramsUp (paramsUp rho)) P.castSucc.castSucc sigma.castSucc.castSucc
      (Fin.last m).castSucc (Fin.last (m+1)))))

def Entry {n : Nat} (R : Formula (n+2)) (params : Fin n → M.Carrier .set)
    (P sigma z : M.Carrier .set) : Prop :=
  ∃ child q, PureKuratowski.Code M z child q ∧ EdgeEntry R params P sigma child q

theorem entry_semantics {n m : Nat} (v : Fin m → M.Carrier .set) (R : Formula (n+2))
    (rho : Fin n → Fin m) (P sigma z : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (entry R rho P sigma z) ↔
      Entry R (fun i => v (rho i)) (v P) (v sigma) (v z) := by
  simp only [entry, Formula.Realize, KuratowskiZF.source_code, edgeEntry_semantics (M := M),
    paramsUp, Fin.lastCases_last, Fin.lastCases_castSucc, Entry]
  rfl

def UnionName {n : Nat} (R : Formula (n+2)) (params : Fin n → M.Carrier .set)
    (P sigma output : M.Carrier .set) : Prop :=
  ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z output ↔ Entry R params P sigma z

theorem exists_unionName (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    (R : Formula (n+2)) (params : Fin n → M.Carrier .set) (P sigma : M.Carrier .set) :
    ∃ output, UnionName R params P sigma output := by
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨b, hb⟩ := ForcingMapConditions.coordinate_bound hM sigma
  obtain ⟨U, hU⟩ := SetTheory.KP.exists_union (SetTheory.ZF.modelsKP hZF) b
  obtain ⟨c, hc⟩ := ForcingMapConditions.coordinate_bound hM U
  obtain ⟨product, hProduct⟩ := SetTheory.ZF.exists_cartesianProduct hZF (KuratowskiZF.interpretation hM) c P
  let inputs : Fin (n+2) → M.Carrier .set := Fin.lastCases sigma (Fin.lastCases P params)
  let query := entry R (fun i => i.castSucc.castSucc.castSucc)
    (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2))
  have hSep := (GodelDefOutput.separation_semantics E query).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation query).semantically_entails M hM))
  obtain ⟨output, hOutput⟩ := hSep inputs product
  have hQuery : ∀ z, Formula.Realize E (Fin.lastCases z inputs) query ↔ Entry R params P sigma z := by
    intro z
    simpa only [inputs, query, Fin.lastCases_last, Fin.lastCases_castSucc] using
      (entry_semantics (M := M) (Fin.lastCases z inputs) R (fun i => i.castSucc.castSucc.castSucc)
        (Fin.last n).castSucc.castSucc (Fin.last (n+1)).castSucc (Fin.last (n+2)))
  refine ⟨output, fun z => ?_⟩
  constructor
  · intro hz
    exact (hQuery z).mp ((hOutput z).mp hz).2
  · intro hz
    refine (hOutput z).mpr ⟨?_, (hQuery z).mpr hz⟩
    obtain ⟨child, q, hCode, chi, p, r, hp, hr, hq, _, _⟩ := hz
    have he : PureKuratowski.PairMember M child r U := by
      obtain ⟨code, hCode, hMem⟩ := hr
      exact ⟨code, hCode, (hU code).mpr ⟨chi, (hb chi p hp).1, hMem⟩⟩
    exact (hProduct z).mpr ⟨child, (hc child r he).1, q, hq, hCode⟩

theorem unique (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {R : Formula (n+2)} {params : Fin n → M.Carrier .set} {P sigma x y : M.Carrier .set}
    (hx : UnionName R params P sigma x) (hy : UnionName R params P sigma y) : x = y :=
  (ModelTransfer.extensionality hM).eq_of_same_members x y (fun z => (hx z).trans (hy z).symm)

theorem edge_unionName (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {R : Formula (n+2)} {params : Fin n → M.Carrier .set} {P sigma output : M.Carrier .set}
    (h : UnionName R params P sigma output) (child q : M.Carrier .set) :
    PureKuratowski.PairMember M child q output ↔ EdgeEntry R params P sigma child q := by
  constructor
  · rintro ⟨z, hCode, hz⟩
    obtain ⟨child', q', hCode', he⟩ := (h z).mp hz
    obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective hCode hCode'
    exact he
  · intro he
    obtain ⟨z, hCode⟩ := KuratowskiZF.exists_code hM child q
    exact ⟨z, hCode, (h z).mpr ⟨child, q, hCode, he⟩⟩

theorem isName (hM : FirstOrder.Theory.Models M nativeZF) {n : Nat}
    {R : Formula (n+2)} {params : Fin n → M.Carrier .set} {P sigma output : M.Carrier .set}
    (h : UnionName R params P sigma output) (hs : ForcingNames.IsName P sigma) : ForcingNames.IsName P output := by
  apply ForcingNames.intro_name hM P output
  intro z hz
  obtain ⟨child, q, hCode, chi, p, r, hp, hr, hq, _, _⟩ := (h z).mp hz
  exact ⟨child, q, hCode, hq, (ForcingNames.child_condition (ForcingNames.child_condition hs hp).2 hr).2⟩

end PPAC.Migration.ForcingUnionName
