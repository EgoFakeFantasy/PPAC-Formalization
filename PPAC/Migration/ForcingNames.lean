/- Object adaptation of the pinned OpenAI Forcing/ForcingNames.lean,
IsName, isName_iff, IsName.intro/edges/child/condition and isName_empty.
The recursive predicate is represented by an internal closed-set witness.
Collection and Separation assemble witnesses without choosing a family.
All conclusions are returned to the original nativeZF derivation kernel.
This does not implement evaluate, mapConditions or atomic forcing. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ForcingNameInduction
import PPAC.Migration.CollectionSyntax

namespace PPAC.Migration.ForcingNames
ppac_model M in_universe u qualified_project source_formulas
set_option maxRecDepth 4096

/-- Every entry has the original ordered-pair shape, with a child in S. -/
def entry {m : Nat} (P z S : Fin m) : Formula m :=
  .ex (.ex ((PairSyntax.ordered z.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).conj
    ((Formula.mem (Fin.last (m+1)) P.castSucc.castSucc).conj
      (.mem (Fin.last m).castSucc S.castSucc.castSucc))))

def closed {m : Nat} (P S : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) S.castSucc).imp
    (.all ((Formula.mem (Fin.last (m+1)) (Fin.last m).castSucc).imp
      (entry P.castSucc.castSucc (Fin.last (m+1)) S.castSucc.castSucc))))

def isName {m : Nat} (P sigma : Fin m) : Formula m :=
  .ex ((Formula.mem sigma.castSucc (Fin.last m)).conj (closed P.castSucc (Fin.last m)))

def witness : Formula 3 := (closed 0 2).conj (entry 0 1 2)

def Closed (P S : M.Carrier .set) : Prop :=
  ∀ rho, (Definitional.Project.FirstOrderSemantics.reduct M).mem rho S →
    ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z rho →
      ∃ tau condition, PureKuratowski.Code M z tau condition ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem condition P ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem tau S

def IsName (P sigma : M.Carrier .set) : Prop :=
  ∃ S, (Definitional.Project.FirstOrderSemantics.reduct M).mem sigma S ∧ Closed P S

theorem entry_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P z S : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (entry P z S) ↔
      ∃ tau condition, PureKuratowski.Code M (v z) tau condition ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem condition (v P) ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem tau (v S) := by
  simp only [entry, Formula.Realize, KuratowskiZF.source_code,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

source_readback closed_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P S : Fin m)
    closed as_relation Closed in_model M at_env v on [P, S] := by
  simp only [closed, Formula.Realize, entry_semantics (M := M),
    Fin.lastCases_last, Fin.lastCases_castSucc, Closed]

source_readback isName_semantics {m : Nat} (v : Fin m → M.Carrier .set) (P sigma : Fin m)
    isName as_relation IsName in_model M at_env v on [P, sigma] := by
  simp only [isName, Formula.Realize, closed_semantics (M := M),
    Fin.lastCases_last, Fin.lastCases_castSucc, IsName]

theorem edges {P sigma : M.Carrier .set} (h : IsName P sigma) :
    ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z sigma →
      ∃ tau condition, PureKuratowski.Code M z tau condition ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem condition P ∧ IsName P tau := by
  obtain ⟨S, hSigma, hClosed⟩ := h
  intro z hz
  obtain ⟨tau, condition, hCode, hCondition, hTau⟩ := hClosed sigma hSigma z hz
  exact ⟨tau, condition, hCode, hCondition, S, hTau, hClosed⟩

/-- Equality of the child/condition edge relations determines actual equality
of two names. Every member of a name is a Kuratowski code for such an edge. -/
theorem eq_of_edges (hM : FirstOrder.Theory.Models M nativeZF) {P a b : M.Carrier .set}
    (ha : IsName P a) (hb : IsName P b)
    (agree : ∀ child p, PureKuratowski.PairMember M child p a ↔ PureKuratowski.PairMember M child p b) : a = b := by
  have includeMembers {x y : M.Carrier .set} (hx : IsName P x)
      (carry : ∀ child p, PureKuratowski.PairMember M child p x → PureKuratowski.PairMember M child p y)
      (z : M.Carrier .set) (hz : (Definitional.Project.FirstOrderSemantics.reduct M).mem z x) :
      (Definitional.Project.FirstOrderSemantics.reduct M).mem z y := by
    obtain ⟨child,p,code,_,_⟩ := edges hx z hz
    obtain ⟨z',code',member⟩ := carry child p ⟨z,code,hz⟩
    exact (KuratowskiZF.code_unique hM code code').symm ▸ member
  exact (ModelTransfer.extensionality hM).eq_of_same_members a b (fun z =>
    ⟨includeMembers ha (fun child p => (agree child p).mp) z,
     includeMembers hb (fun child p => (agree child p).mpr) z⟩)

theorem child_condition {P sigma tau condition : M.Carrier .set} (h : IsName P sigma)
    (he : PureKuratowski.PairMember M tau condition sigma) :
    (Definitional.Project.FirstOrderSemantics.reduct M).mem condition P ∧ IsName P tau := by
  obtain ⟨z, hCode, hz⟩ := he
  obtain ⟨tau', condition', hCode', hCondition, hTau⟩ := edges h z hz
  obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective hCode hCode'
  exact ⟨hCondition, hTau⟩

/-- Full native Collection at the one exact witness matrix required by IsName.intro. -/
theorem collect_witnesses (hM : FirstOrder.Theory.Models M nativeZF)
    (P sigma : M.Carrier .set)
    (h : ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z sigma →
      ∃ S, Closed P S ∧ ∃ tau condition, PureKuratowski.Code M z tau condition ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem condition P ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem tau S) :
    ∃ family, ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z sigma →
      ∃ S, (Definitional.Project.FirstOrderSemantics.reduct M).mem S family ∧
        Closed P S ∧ ∃ tau condition, PureKuratowski.Code M z tau condition ∧
          (Definitional.Project.FirstOrderSemantics.reduct M).mem condition P ∧
          (Definitional.Project.FirstOrderSemantics.reduct M).mem tau S := by
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  have hc := (GodelDefOutput.close_semantics E (CollectionSyntax.core witness)).mp
    ((Translation.realizes_sentence M _).mp
      ((CollectionSyntax.source_collection witness).semantically_entails M hM)) (fun _ => P)
  simp only [E, CollectionSyntax.core, Formula.Realize, DefinableMinimaChoice.realize_rename,
    witness, closed_semantics (M := M), entry_semantics (M := M), CollectionSyntax.firstIndex,
    CollectionSyntax.secondIndex, Fin.lastCases_last, Fin.lastCases_castSucc] at hc
  exact hc sigma h

/-- Collection may contain junk; separate closed witnesses before taking their union. -/
theorem intro_name (hM : FirstOrder.Theory.Models M nativeZF) (P sigma : M.Carrier .set)
    (h : ∀ z, (Definitional.Project.FirstOrderSemantics.reduct M).mem z sigma →
      ∃ tau condition, PureKuratowski.Code M z tau condition ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem condition P ∧ IsName P tau) :
    IsName P sigma := by
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  have hKP := SetTheory.ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)
  obtain ⟨family, hFamily⟩ := collect_witnesses hM P sigma (by
    intro z hz
    obtain ⟨tau, condition, hCode, hCondition, S, hTau, hClosed⟩ := h z hz
    exact ⟨S, hClosed, tau, condition, hCode, hCondition, hTau⟩)
  have hSep := (GodelDefOutput.separation_semantics E (closed (0 : Fin 2) 1)).mp
    ((Translation.realizes_sentence M _).mp
      ((SeparationSyntax.source_separation (closed (0 : Fin 2) 1)).semantically_entails M hM))
  obtain ⟨good, hGood⟩ := hSep (fun _ => P) family
  have hGood' : ∀ S, E S good ↔ E S family ∧ Closed P S := by
    intro S
    apply (hGood S).trans
    apply and_congr Iff.rfl
    have hc := closed_semantics (M := M) (Fin.lastCases S (fun _ : Fin 1 => P))
      (0 : Fin 2) (1 : Fin 2)
    change Formula.Realize E (Fin.lastCases S (fun _ : Fin 1 => P)) (closed 0 1) ↔ _ at hc
    have h0 : Fin.lastCases S (fun _ : Fin 1 => P) (0 : Fin 2) = P := by
      exact Fin.lastCases_castSucc (0 : Fin 1)
    have h1 : Fin.lastCases S (fun _ : Fin 1 => P) (1 : Fin 2) = S := by
      exact Fin.lastCases_last
    rw [h0, h1] at hc
    exact hc
  obtain ⟨U, hU⟩ := SetTheory.KP.exists_union hKP good
  obtain ⟨S, hS⟩ := SetTheory.KP.exists_insert hKP U sigma
  refine ⟨S, (hS sigma).mpr (Or.inr rfl), ?_⟩
  intro rho hRho z hz
  rcases (hS rho).mp hRho with hInU | rfl
  · obtain ⟨part, hPart, hRhoPart⟩ := (hU rho).mp hInU
    obtain ⟨tau, condition, hCode, hCondition, hTau⟩ :=
      ((hGood' part).mp hPart).2 rho hRhoPart z hz
    exact ⟨tau, condition, hCode, hCondition,
      (hS tau).mpr (Or.inl ((hU tau).mpr ⟨part, hPart, hTau⟩))⟩
  · obtain ⟨part, hPart, hClosed, tau, condition, hCode, hCondition, hTau⟩ := hFamily z hz
    exact ⟨tau, condition, hCode, hCondition,
      (hS tau).mpr (Or.inl ((hU tau).mpr ⟨part, (hGood' part).mpr ⟨hPart, hClosed⟩, hTau⟩))⟩

theorem empty_name (hM : FirstOrder.Theory.Models M nativeZF) (P empty : M.Carrier .set)
    (hEmpty : ∀ x, ¬ (Definitional.Project.FirstOrderSemantics.reduct M).mem x empty) :
    IsName P empty :=
  intro_name hM P empty (fun z hz => False.elim (hEmpty z hz))

end PPAC.Migration.ForcingNames
