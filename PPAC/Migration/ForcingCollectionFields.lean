import PPAC.Migration.ForcingSchemaSeparation
import PPAC.Migration.Internal.StructuralListCodeInduction

/-! Restrict a Collection assignment along either schema index map. Lifting
the map twice preserves the witness and the element. The one- and two-slot
shifts remove the enclosing names from the parameter assignment. -/
namespace PPAC.Migration.ForcingCollectionFields
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax GraphSyntax
open StructuralListSyntax (consCode consCode_rename)
open StructuralListFieldSyntax (field field_rename)
set_option autoImplicit false
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

def reads {m} (w g small wide : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3 ((edge (old 3 g) (slot 3 0) (slot 3 1)).imp
    ((field (old 3 w) (old 3 small) (slot 3 0) (slot 3 2)).iff (field (old 3 w) (old 3 wide) (slot 3 1) (slot 3 2))))

/-- Two real cons cells above either parameter tail. -/
structure Pair {m} (Γ : Context m) (w x y tail head full : Fin m) : Prop where
  tailNat : Derives Γ (.mem tail w)
  headNat : Derives Γ (.mem head w)
  first : Derives Γ (consCode w x tail head)
  second : Derives Γ (consCode w y head full)


end PPAC.Migration.ForcingCollectionFields
