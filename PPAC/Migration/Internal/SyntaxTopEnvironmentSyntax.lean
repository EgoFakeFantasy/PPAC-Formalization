import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxVariableTableFields
import PPAC.Migration.Internal.SyntaxMixedImageBinderAlign

/-! InstantiateTop/AbstractFreeTop的实际完整环境表合同；尚不等同原操作数值编码对应。 -/
namespace PPAC.Migration.Internal.SyntaxTopEnvironmentSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax
open SyntaxVariableTableSyntax (identity identity_rename shifted shifted_rename)
open SyntaxTermImagePrefixSyntax (prefixed prefixed_rename)

source_relation instantiateInput {m k} (w a b A t : Fin m) via ρ :=
  ⟪SyntaxTermSyntax.term(w, a, b, t) ∧ successor(A, a)⟫

source_relation abstractInput {m k} (w a b A B : Fin m) via ρ :=
  ⟪SyntaxTermSyntax.contexts(w, a, b) ∧ successor(A, a) ∧ successor(B, b)⟫

source_relation instantiateData {m k} (w a b A t f g u : Fin m) via ρ :=
  ⟪identity(true, w, a, b, u) ∧ prefixed(w, u, a, a, b, t, A, f) ∧ identity(false, w, a, b, g)⟫

def instantiateBody {m} (w a b A t f g : Fin m) : Formula (m+1) :=
  instantiateData w.castSucc a.castSucc b.castSucc A.castSucc t.castSucc f.castSucc g.castSucc (Fin.last m)

def instantiateEnv {m} (w a b A t f g : Fin m) : Formula m := .ex (instantiateBody w a b A t f g)

source_relation abstractData {m k} (w a b A B f g u z n : Fin m) via ρ :=
  ⟪shifted(true, w, a, A, b, f) ∧ identity(false, w, A, b, u) ∧ SyntaxMixedImageHead.head(w, A, b, z, n)
    ∧ prefixed(w, u, b, A, b, n, B, g)⟫

def abstractBody {m} (w a b A B f g : Fin m) : Formula (m+3) :=
  abstractData w.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc
    A.castSucc.castSucc.castSucc B.castSucc.castSucc.castSucc f.castSucc.castSucc.castSucc g.castSucc.castSucc.castSucc
    (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))

def abstractEnv {m} (w a b A B f g : Fin m) : Formula m := .ex (.ex (.ex (abstractBody w a b A B f g)))

theorem instantiateEnv_rename {m k} (w a b A t f g : Fin m) (ρ : Fin m → Fin k) :
    (instantiateEnv w a b A t f g).rename ρ = instantiateEnv (ρ w) (ρ a) (ρ b) (ρ A) (ρ t) (ρ f) (ρ g) := by
  simp only [instantiateEnv, instantiateBody, Formula.rename, instantiateData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename abstractEnv {m k} (w a b A B f g) with ρ using
  [abstractBody, Formula.rename, abstractData_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation existsInstantiate {m k} (w a b A t : Fin m) via ρ :=
  ⟪∃ x x1, instantiateEnv(w, a, b, A, t, x, x1)⟫

source_relation existsAbstract {m k} (w a b A B : Fin m) via ρ := ⟪∃ x x1, abstractEnv(w, a, b, A, B, x, x1)⟫

theorem intro_instantiate {m} {Γ : Context m} (w a b A t f g u : Fin m)
    (hh : Derives Γ (instantiateData w a b A t f g u)) : Derives Γ (instantiateEnv w a b A t f g) := by
  apply Derives.exI u
  exact of_eq (by simp only [instantiateBody, Formula.instantiate, instantiateData_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

theorem intro_abstract {m} {Γ : Context m} (w a b A B f g u z n : Fin m)
    (hh : Derives Γ (abstractData w a b A B f g u z n)) : Derives Γ (abstractEnv w a b A B f g) := by
  apply Derives.exI u
  apply Derives.exI z
  apply Derives.exI n
  exact of_eq (by simp only [abstractBody, Formula.instantiate, abstractData_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

theorem intro_instantiate_pair {m} {Γ : Context m} (w a b A t f g : Fin m)
    (hh : Derives Γ (instantiateEnv w a b A t f g)) : Derives Γ (existsInstantiate w a b A t) := by
  apply Derives.exI f
  apply Derives.exI g
  exact of_eq (by simp only [Formula.instantiate, instantiateEnv_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

theorem intro_abstract_pair {m} {Γ : Context m} (w a b A B f g : Fin m)
    (hh : Derives Γ (abstractEnv w a b A B f g)) : Derives Γ (existsAbstract w a b A B) := by
  apply Derives.exI f
  apply Derives.exI g
  exact of_eq (by simp only [Formula.instantiate, abstractEnv_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh

theorem eliminate_abstract {m} {Γ : Context m} (w a b A B f g : Fin m) (P : Formula m)
    (he : Derives Γ (abstractEnv w a b A B f g))
    (hc : Derives (Context.add (abstractBody w a b A B f g)
      (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ)))) P.raise.raise.raise) : Derives Γ P := by
  apply Derives.exE he
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  refine Derives.weaken ?_ hc
  rintro p (hp | ⟨s1, ⟨s2, hs, h2⟩, h1⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨s1, Or.inr ⟨s2, Or.inr hs, h2⟩, h1⟩

end PPAC.Migration.Internal.SyntaxTopEnvironmentSyntax
