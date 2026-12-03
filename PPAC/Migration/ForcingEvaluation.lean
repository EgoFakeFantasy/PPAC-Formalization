/- Object adaptation of pinned OpenAI Forcing/ForcingNames.lean:
evaluate, evaluate_eq, mem_evaluate_iff and evaluate_empty.
Internal graph witnesses implement the same range of active child values.
The graph is a set, not a host function; Child induction is the existing
nativeZF formula schema. No external WellFounded or standard omega is used. -/
import PPAC.Migration.ForcingNames

namespace PPAC.Migration.ForcingEvaluation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 4096
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

def childrenCovered {m : Nat} (g sigma : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge sigma.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).imp
    (.ex (Source.SetLanguage.edge g.castSucc.castSucc.castSucc
      (Fin.last m).castSucc.castSucc (Fin.last (m+2))))))

def comparison {m : Nat} (g h sigma : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge g.castSucc.castSucc sigma.castSucc.castSucc (Fin.last m).castSucc).imp
    ((Source.SetLanguage.edge h.castSucc.castSucc sigma.castSucc.castSucc (Fin.last (m+1))).imp
      (.equal (Fin.last m).castSucc (Fin.last (m+1))))))

def Covered (g sigma : M.Carrier .set) : Prop :=
  ∀ tau condition, PureKuratowski.PairMember M tau condition sigma →
    ∃ value, PureKuratowski.PairMember M tau value g

theorem covered_semantics {m : Nat} (v : Fin m → M.Carrier .set) (g sigma : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (childrenCovered g sigma) ↔
      Covered (v g) (v sigma) := by
  simp only [childrenCovered, Formula.Realize, KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc, Covered]
  rfl

theorem comparison_semantics {m : Nat} (v : Fin m → M.Carrier .set) (g h sigma : Fin m) :
    Formula.Realize (Definitional.Project.FirstOrderSemantics.reduct M).mem v (comparison g h sigma) ↔
      ∀ x y, PureKuratowski.PairMember M (v sigma) x (v g) →
        PureKuratowski.PairMember M (v sigma) y (v h) → x = y := by
  simp only [comparison, Formula.Realize, KuratowskiZF.source_edge,
    Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

theorem union_edge {family U : M.Carrier .set}
    (hU : ∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x U ↔
      ∃ part, (Definitional.Project.FirstOrderSemantics.reduct M).mem part family ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem x part)
    (sigma value : M.Carrier .set) :
    PureKuratowski.PairMember M sigma value U ↔
      ∃ part, (Definitional.Project.FirstOrderSemantics.reduct M).mem part family ∧
        PureKuratowski.PairMember M sigma value part := by
  constructor
  · rintro ⟨code, hCode, hMem⟩
    obtain ⟨part, hPart, hIn⟩ := (hU code).mp hMem
    exact ⟨part, hPart, code, hCode, hIn⟩
  · rintro ⟨part, hPart, code, hCode, hIn⟩
    exact ⟨code, hCode, (hU code).mpr ⟨part, hPart, hIn⟩⟩

theorem insert_edge {g code extended sigma value : M.Carrier .set}
    (hCode : PureKuratowski.Code M code sigma value)
    (hInsert : ∀ x, (Definitional.Project.FirstOrderSemantics.reduct M).mem x extended ↔
      (Definitional.Project.FirstOrderSemantics.reduct M).mem x g ∨ x = code)
    (tau output : M.Carrier .set) :
    PureKuratowski.PairMember M tau output extended ↔
      PureKuratowski.PairMember M tau output g ∨ (tau = sigma ∧ output = value) := by
  constructor
  · rintro ⟨pair, hPair, hMem⟩
    rcases (hInsert pair).mp hMem with hOld | rfl
    · exact Or.inl ⟨pair, hPair, hOld⟩
    · exact Or.inr (PureKuratowski.code_injective hPair hCode)
  · intro he
    rcases he with ⟨pair, hPair, hMem⟩ | ⟨rfl, rfl⟩
    · exact ⟨pair, hPair, (hInsert pair).mpr (Or.inl hMem)⟩
    · exact ⟨code, hCode, (hInsert code).mpr (Or.inr rfl)⟩

end PPAC.Migration.ForcingEvaluation
