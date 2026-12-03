import Lean
import YesMetaZFC.Model.ZFC.Pure.PureKuratowskiProject

/-! The model used throughout the symmetric construction is an arbitrary
first-order structure for the pure set language, with carrier universe `u`.
This command supplies its usual names and local reduction settings. -/
namespace PPAC.Migration.ModelContext
open Lean Elab Command

syntax "ppac_model " ident " in_universe " ident (" qualified_project")? : command

elab_rules : command
  | `(ppac_model $M:ident in_universe $u:ident $[qualified_project%$qualified]?) => do
    let spaces := [`YesMetaZFC, `YesMetaZFC.Logic, `YesMetaZFC.Logic.FirstOrder,
      `YesMetaZFC.SetTheory, `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC]
    let spaces := if qualified.isSome then spaces else spaces ++ [`YesMetaZFC.SetTheory.Definitional]
    for space in spaces do
      let name := mkIdent space
      elabCommand (← `(open $name:ident))
    elabCommand (← `(attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
      YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct))
    elabCommand (← `(set_option autoImplicit false))
    elabCommand (← `(universe $u:ident))
    elabCommand (← `(variable {$M:ident : YesMetaZFC.Logic.FirstOrder.Structure.{0,0,0,$u:ident}
      YesMetaZFC.SetTheory.PureSetLanguage}))

end PPAC.Migration.ModelContext
