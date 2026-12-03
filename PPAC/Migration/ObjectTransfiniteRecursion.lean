import PPAC.Migration.OrdinalRecursionUnique

/-! 任意参数递推公式在全部内部原序数上的实际递归图存在唯一；原ZF中的完整对象模式。 -/
namespace PPAC.Migration.ObjectTransfiniteRecursion
open Source SourceAlgebra SourceLogic OrdinalSyntax OrdinalRecursionSyntax
open OrdinalRecursionTotal OrdinalRecursionDeterminism OrdinalRecursionFamilySyntax OrdinalRecursionExistenceSyntax

def existenceSentence {n} (p : Formula (n+3)) : Source.Sentence :=
  ((total p id).imp ((deterministic p id).imp (holds p id))).close

def uniquenessSentence {n} (p : Formula (n+3)) : Source.Sentence :=
  ((total p id).imp ((deterministic p id).imp (allUnique p id))).close

theorem source_existence {n} (p : Formula (n+3)) : Derives (Source.SetLanguage.ZF.at 0) (existenceSentence p) := by
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  have hr : Derives (Source.SetLanguage.ZF.at n)
      ((Source.SetLanguage.replacement (OrdinalRecursionSuccessorUnique.successorMatrix p)).rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.replacement (OrdinalRecursionSuccessorUnique.successorMatrix p), rfl⟩
  have hs : Derives (Source.SetLanguage.ZF.at n)
      ((Source.SetLanguage.separation (existenceMatrix p).neg).rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.separation (existenceMatrix p).neg, rfl⟩
  have hc := ObjectTransitiveCover.closed_at ObjectTransitiveCover.source_cover n
  let Δ := Context.add (deterministic p (id : Fin n → Fin n))
    (Context.add (total p (id : Fin n → Fin n)) (Source.SetLanguage.ZF.at n))
  have hA : OrdinalRecursionContext.Evidence Δ :=
    OrdinalRecursionContext.add (OrdinalRecursionContext.add (OrdinalRecursionContext.source_ZF n) _) _
  have ht : Derives Δ (total p id) := .hyp (Or.inr (Or.inl rfl))
  have hdet : Derives Δ (deterministic p id) := .hyp (Or.inl rfl)
  exact OrdinalRecursionExistence.all_exists hA p id (add (add hr _) _) (add (add hs _) _) (add (add hc _) _) ht hdet

theorem source_uniqueness {n} (p : Formula (n+3)) : Derives (Source.SetLanguage.ZF.at 0) (uniquenessSentence p) := by
  apply close_derives
  apply Derives.impI
  apply Derives.impI
  have hr : Derives (Source.SetLanguage.ZF.at n)
      ((Source.SetLanguage.replacement (OrdinalRecursionSuccessorUnique.successorMatrix p)).rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.replacement (OrdinalRecursionSuccessorUnique.successorMatrix p), rfl⟩
  have hs : Derives (Source.SetLanguage.ZF.at n)
      ((Source.SetLanguage.separation (existenceMatrix p).neg).rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.separation (existenceMatrix p).neg, rfl⟩
  have hc := ObjectTransitiveCover.closed_at ObjectTransitiveCover.source_cover n
  let Δ := Context.add (deterministic p (id : Fin n → Fin n))
    (Context.add (total p (id : Fin n → Fin n)) (Source.SetLanguage.ZF.at n))
  have hA : OrdinalRecursionContext.Evidence Δ :=
    OrdinalRecursionContext.add (OrdinalRecursionContext.add (OrdinalRecursionContext.source_ZF n) _) _
  have ht : Derives Δ (total p id) := .hyp (Or.inr (Or.inl rfl))
  have hdet : Derives Δ (deterministic p id) := .hyp (Or.inl rfl)
  have hAll := OrdinalRecursionExistence.all_exists hA p id (add (add hr _) _) (add (add hs _) _) (add (add hc _) _) ht hdet
  exact OrdinalRecursionUnique.all_unique hA p id hdet hAll
end PPAC.Migration.ObjectTransfiniteRecursion
