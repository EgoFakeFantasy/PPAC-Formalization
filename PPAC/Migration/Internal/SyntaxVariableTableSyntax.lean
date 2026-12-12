import PPAC.Migration.Internal.SyntaxVariableImageFields

/-! 实际恒等/后移变量项码表；隐藏索引图见证属于对象量词。 -/
namespace PPAC.Migration.Internal.SyntaxVariableTableSyntax
open Source SourceAlgebra SourceLogic SyntaxRenameQuerySyntax SyntaxTermSyntax
open SyntaxVariableImageSyntax (mapped mapped_rename)
open SyntaxIdentityMapSyntax (identityMap identityMap_rename)
open SyntaxFreeShiftSyntax (shiftMap shiftMap_rename)

def identityBody {m} (bound : Bool) (w c d f : Fin m) : Formula (m+1) :=
  (identityMap w.castSucc (limit bound c.castSucc d.castSucc) (Fin.last m)).conj
    (mapped bound w.castSucc (Fin.last m) (limit bound c.castSucc d.castSucc) c.castSucc d.castSucc f.castSucc)

source_relation identity {m k} (bound : Bool) (w c d f : Fin m) via ρ := .ex (identityBody bound w c d f)
  naturality_by simp only [identity, identityBody, Formula.rename, identityMap_rename, mapped_rename, limit_map, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

def shiftedBody {m} (bound : Bool) (w a c d f : Fin m) : Formula (m+1) :=
  (shiftMap w.castSucc a.castSucc (limit bound c.castSucc d.castSucc) (Fin.last m)).conj
    (mapped bound w.castSucc (Fin.last m) a.castSucc c.castSucc d.castSucc f.castSucc)

source_relation shifted {m k} (bound : Bool) (w a c d f : Fin m) via ρ := .ex (shiftedBody bound w a c d f)
  naturality_by simp only [shifted, shiftedBody, Formula.rename, shiftMap_rename, mapped_rename, limit_map, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation existsIdentity {m k} (bound : Bool) (w c d : Fin m) via ρ :=
  ⟪∃ x, identity(bound, w, c, d, x)⟫

source_relation existsShifted {m k} (bound : Bool) (w a c d : Fin m) via ρ :=
  ⟪∃ x, shifted(bound, w, a, c, d, x)⟫

theorem intro_identity {m} {Γ : Context m} (bound : Bool) (w c d f r : Fin m)
    (hr : Derives Γ (identityMap w (limit bound c d) r))
    (hf : Derives Γ (mapped bound w r (limit bound c d) c d f)) : Derives Γ (identity bound w c d f) := by
  apply Derives.exI r
  exact of_eq (by simp only [identityBody, Formula.instantiate, Formula.rename, identityMap_rename, mapped_rename,
    limit_map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hr hf)

theorem intro_shifted {m} {Γ : Context m} (bound : Bool) (w a c d f r : Fin m)
    (hr : Derives Γ (shiftMap w a (limit bound c d) r))
    (hf : Derives Γ (mapped bound w r a c d f)) : Derives Γ (shifted bound w a c d f) := by
  apply Derives.exI r
  exact of_eq (by simp only [shiftedBody, Formula.instantiate, Formula.rename, shiftMap_rename, mapped_rename,
    limit_map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hr hf)
end PPAC.Migration.Internal.SyntaxVariableTableSyntax
