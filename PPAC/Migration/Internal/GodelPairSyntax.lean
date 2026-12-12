import PPAC.Migration.Internal.NaturalArithmeticBounds

/-! 固定原Gödel配数：a∈b时b²+a，否则(a²+a)+b；数值全为对象变量。 -/
namespace PPAC.Migration.Internal.GodelPairSyntax
open Source SourceAlgebra SourceLogic
open NaturalAdditionSyntax (sum sum_rename)
open NaturalMultiplicationSyntax (product product_rename)

def lowerWitness {m} (w a b p : Fin m) : Formula (m+1) :=
  (product w.castSucc b.castSucc b.castSucc (Fin.last m)).conj (sum w.castSucc (Fin.last m) a.castSucc p.castSucc)
source_relation lower {m k} (w a b p : Fin m) via r := .ex (lowerWitness w a b p)
  naturality_by simp only [lower, lowerWitness, Formula.rename, sum_rename, product_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
def upperWitness {m} (w a b p : Fin m) : Formula (m+2) :=
  (product w.castSucc.castSucc a.castSucc.castSucc a.castSucc.castSucc (Fin.last m).castSucc).conj
    ((sum w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc (Fin.last (m+1))).conj
      (sum w.castSucc.castSucc (Fin.last (m+1)) b.castSucc.castSucc p.castSucc.castSucc))
source_relation upper {m k} (w a b p : Fin m) via r := .ex (.ex (upperWitness w a b p))
  naturality_by simp only [upper, upperWitness, Formula.rename, sum_rename, product_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]
source_relation code {m k} (w a b p : Fin m) via r :=
  ((Formula.mem a b).conj (lower w a b p)).disj ((Formula.mem a b).neg.conj (upper w a b p))
  naturality_by simp only [code, Formula.rename, Formula.neg, lower_rename, upper_rename]
source_relation existsLower {m k} (w a b : Fin m) via r := ⟪∃ x, (x ∈ w ∧ lower(w, a, b, x))⟫
source_relation existsUpper {m k} (w a b : Fin m) via r := ⟪∃ x, (x ∈ w ∧ upper(w, a, b, x))⟫
source_relation existsCode {m k} (w a b : Fin m) via r := ⟪∃ x, (x ∈ w ∧ code(w, a, b, x))⟫

theorem intro_lower {m} {Γ : Context m} (w a b p q : Fin m) (hq : Derives Γ (product w b b q))
    (hp : Derives Γ (sum w q a p)) : Derives Γ (lower w a b p) := by
  apply Derives.exI q
  simp only [Formula.instantiate, lowerWitness, Formula.rename, product_rename, sum_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hq hp

theorem intro_upper {m} {Γ : Context m} (w a b p q t : Fin m) (hq : Derives Γ (product w a a q))
    (ht : Derives Γ (sum w q a t)) (hp : Derives Γ (sum w t b p)) : Derives Γ (upper w a b p) := by
  supply_objects [q, t]
  simp only [Formula.instantiate, upperWitness, Formula.rename, product_rename, sum_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hq (.conjI ht hp)

theorem eliminate_lower {m} {Γ : Context m} (w a b p : Fin m) (r : Formula m) (hp : Derives Γ (lower w a b p))
    (hc : Derives (Context.add (lowerWitness w a b p) (Context.image Formula.raise Γ)) r.raise) : Derives Γ r := .exE hp hc

theorem eliminate_upper {m} {Γ : Context m} (w a b p : Fin m) (r : Formula m) (hp : Derives Γ (upper w a b p))
    (hc : Derives (Context.add (upperWitness w a b p) (Context.image Formula.raise (Context.image Formula.raise Γ))) r.raise.raise) : Derives Γ r := by
  change Derives Γ (.ex (.ex (upperWitness w a b p))) at hp
  apply Derives.exE hp
  apply Derives.exE (p := upperWitness w a b p) (.hyp (Or.inl rfl))
  weaken_witnesses 1 using hc

theorem intro_existsLower {m} {Γ : Context m} (w a b p : Fin m) (hp : Derives Γ (.mem p w))
    (hc : Derives Γ (lower w a b p)) : Derives Γ (existsLower w a b) := by
  apply Derives.exI p
  simp only [Formula.instantiate, Formula.rename, lower_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hp hc

theorem intro_existsUpper {m} {Γ : Context m} (w a b p : Fin m) (hp : Derives Γ (.mem p w))
    (hc : Derives Γ (upper w a b p)) : Derives Γ (existsUpper w a b) := by
  apply Derives.exI p
  simp only [Formula.instantiate, Formula.rename, upper_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hp hc

theorem intro_existsCode {m} {Γ : Context m} (w a b p : Fin m) (hp : Derives Γ (.mem p w))
    (hc : Derives Γ (code w a b p)) : Derives Γ (existsCode w a b) := by
  apply Derives.exI p
  simp only [Formula.instantiate, Formula.rename, code_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hp hc
end PPAC.Migration.Internal.GodelPairSyntax
