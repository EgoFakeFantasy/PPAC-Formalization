import PPAC.Migration.Internal.NaturalRecursionDeterminism

/-! 实际消去自然递推算子的总单值义务，再实例化已证全对象超限递归。 -/
namespace PPAC.Migration.Internal.NaturalRecursion
open Source SourceAlgebra SourceLogic ReplacementPredicates NaturalRecursionSyntax

def params2 {n} : Fin n → Fin (n+2) := fun i => i.castSucc.castSucc

def uniquenessSentence {n} (p : Formula (n+2)) : Source.Sentence :=
  ((OmegaSyntax.omega (Fin.last n).castSucc).imp ((relationTotal p params2).imp ((relationFunctional p params2).imp
    (OrdinalRecursionExistenceSyntax.allUnique (matrix p)
      (extend params2 (Fin.last n).castSucc (Fin.last (n+1))))))).close

theorem source_uniqueness {n} (p : Formula (n+2)) : Derives (Source.SetLanguage.ZF.at 0) (uniquenessSentence p) := by
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  let Δ := Context.add (relationFunctional p params2) (Context.add (relationTotal p params2)
    (Context.add (OmegaSyntax.omega (Fin.last n).castSucc) (Source.SetLanguage.ZF.at (n+2))))
  have hs : Derives Δ ((Source.SetLanguage.separation OmegaStructureSyntax.transitiveMatrix).rename Fin.elim0) :=
    add (add (add (.hyp ⟨_, Source.SetLanguage.IsZFAxiom.separation OmegaStructureSyntax.transitiveMatrix, rfl⟩) _) _) _
  have hw : Derives Δ (OmegaSyntax.omega (Fin.last n).castSucc) := .hyp (Or.inr (Or.inr (Or.inl rfl)))
  have ht : Derives Δ (relationTotal p params2) := .hyp (Or.inr (Or.inl rfl))
  have hf : Derives Δ (relationFunctional p params2) := .hyp (Or.inl rfl)
  have hA : SequenceContext.Evidence Δ := SequenceContext.add (SequenceContext.add (SequenceContext.add (SequenceContext.source_ZF (n+2)) _) _) _
  have hopT := NaturalRecursionTotal.operator_total p params2 (Fin.last n).castSucc (Fin.last (n+1)) ht
  have hopF := NaturalRecursionDeterminism.operator_deterministic hA p params2 (Fin.last n).castSucc (Fin.last (n+1)) hs hw hf
  have hclosed : Derives Δ ((ObjectTransfiniteRecursion.uniquenessSentence (matrix p)).rename Fin.elim0) :=
    add (add (add (ObjectTransitiveCover.closed_at (ObjectTransfiniteRecursion.source_uniqueness (matrix p)) (n+2)) _) _) _
  have hi := specialize_close
    ((OrdinalRecursionTotal.total (matrix p) id).imp ((OrdinalRecursionDeterminism.deterministic (matrix p) id).imp
      (OrdinalRecursionExistenceSyntax.allUnique (matrix p) id)))
    (extend params2 (Fin.last n).castSucc (Fin.last (n+1))) hclosed
  have hi' : Derives Δ ((OrdinalRecursionTotal.total (matrix p) (extend params2 (Fin.last n).castSucc (Fin.last (n+1)))).imp
      ((OrdinalRecursionDeterminism.deterministic (matrix p) (extend params2 (Fin.last n).castSucc (Fin.last (n+1)))).imp
        (OrdinalRecursionExistenceSyntax.allUnique (matrix p) (extend params2 (Fin.last n).castSucc (Fin.last (n+1)))))) := by
    simpa only [Formula.rename, OrdinalRecursionTotal.total_rename, OrdinalRecursionDeterminism.deterministic_rename,
      OrdinalRecursionExistenceSyntax.allUnique_rename, id_eq] using hi
  exact .impE (.impE hi' hopT) hopF
end PPAC.Migration.Internal.NaturalRecursion
