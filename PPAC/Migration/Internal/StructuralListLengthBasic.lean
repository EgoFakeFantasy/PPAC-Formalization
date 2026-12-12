import PPAC.Migration.Internal.StructuralListLengthSyntax

/-! 实际长度关系的自然范围、有效性、参数替换及真实长度存在。 -/
namespace PPAC.Migration.Internal.StructuralListLengthBasic
open Source SourceAlgebra SourceLogic StructuralListTraceSyntax StructuralListLengthSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem valid_of_length {m} {Γ : Context m} (w n l : Fin m) (hl : Derives Γ (hasLength w n l)) : Derives Γ (valid w n) := by
  obtain_objects 4, L := lengthBody w n l in Δ : Γ
    via (eliminate_length w n l _ hl) recording hL
  close_raised [valid_rename] from intro_valid _ _ _ _ _ _ _ hL

theorem length_member {m} {Γ : Context m} (w n l : Fin m) (hl : Derives Γ (hasLength w n l)) : Derives Γ (.mem l w) := by
  obtain_objects 4, L := lengthBody w n l in Δ : Γ
    via (eliminate_length w n l _ hl) recording hL
  exact StructuralListTraceProperties.length_at _ _ _ _ _ _ _ hL

theorem code_member {m} {Γ : Context m} (w n l : Fin m) (hl : Derives Γ (hasLength w n l)) : Derives Γ (.mem n w) :=
  StructuralListValidity.range w n (valid_of_length w n l hl)

theorem from_existsTrace {m} {Γ : Context m} (w z e l d n : Fin m) (hf : Derives Γ (existsTrace w z e l d n)) : Derives Γ (hasLength w n l) := by
  obtain_object [change] hF : F := trace w.castSucc z.castSucc e.castSucc l.castSucc d.castSucc (Fin.last m) n.castSucc
    from hf in Δ : Γ
  close_raised [hasLength_rename] from intro_length _ _ _ _ _ _ _ hF

theorem intro_existsLength {m} {Γ : Context m} (w n l : Fin m) (hl : Derives Γ (.mem l w)) (hL : Derives Γ (hasLength w n l)) : Derives Γ (existsLength w n) := by
  apply Derives.exI l
  simp only [Formula.instantiate, Formula.rename, hasLength_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hl hL

theorem exists_length {m} {Γ : Context m} (w n : Fin m) (hv : Derives Γ (valid w n)) : Derives Γ (existsLength w n) := by
  obtain_objects 5, V := validBody w n in Δ : Γ
    via (eliminate_valid w n _ hv) recording hV
  have hlW := StructuralListTraceProperties.length_at _ _ _ _ _ _ _ hV
  have hLen := intro_length _ _ _ _ _ _ _ hV
  close_raised [existsLength_rename] from intro_existsLength _ _ _ hlW hLen
end PPAC.Migration.Internal.StructuralListLengthBasic
