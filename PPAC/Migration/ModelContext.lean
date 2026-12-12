import Lean
import YesMetaZFC.Model.ZFC.Pure.PureKuratowskiProject

/-! The model used throughout the symmetric construction is an arbitrary
first-order structure for the pure set language, with carrier universe `u`.
This command supplies its usual names and local reduction settings. -/
namespace PPAC.Migration.ModelContext
open Lean Elab Command

syntax "ppac_model " ident " in_universe " ident (" qualified_project")? (" source_formulas")? : command

elab_rules : command
  | `(ppac_model $M:ident in_universe $u:ident $[qualified_project%$qualified]? $[source_formulas%$source]?) => do
    let spaces := [`YesMetaZFC, `YesMetaZFC.Logic, `YesMetaZFC.Logic.FirstOrder,
      `YesMetaZFC.SetTheory, `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC]
    let spaces := if qualified.isSome then spaces else spaces ++ [`YesMetaZFC.SetTheory.Definitional]
    for space in spaces do
      if source.isSome && space == `YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC then
        let src := mkIdent `PPAC.Migration.Source
        let formula := mkIdent `Formula
        elabCommand (← `(open $src:ident ($formula:ident)))
      let name := mkIdent space
      elabCommand (← `(open $name:ident))
    elabCommand (← `(attribute [local implicit_reducible] YesMetaZFC.SetTheory.signature
      YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct))
    elabCommand (← `(set_option autoImplicit false))
    elabCommand (← `(universe $u:ident))
    elabCommand (← `(variable {$M:ident : YesMetaZFC.Logic.FirstOrder.Structure.{0,0,0,$u:ident}
      YesMetaZFC.SetTheory.PureSetLanguage}))

/-! Compact sequences of Kuratowski pairing introductions and projections. Each row
names both the intermediate object and its original coding hypothesis. -/
declare_syntax_cat kuratowskiPairRow
syntax ident ident ":=" term:max+ : kuratowskiPairRow
macro "obtain_pair_codes " nine?:("nine_slots")? hm:term:max " [" rows:kuratowskiPairRow,* "]" : tactic => do
  let ts ← rows.getElems.mapM fun row => do
    let `(kuratowskiPairRow| $x:ident $h:ident := $fields:term*) := row | Lean.Macro.throwUnsupported
    let build := Lean.mkIdent (if nine?.isSome then `PPAC.Migration.ConstructionRoundSelection.pack_exists else `KuratowskiZF.exists_code)
    `(tactic| obtain ⟨$x, $h⟩ := $build $hm $fields*)
  `(tactic| ($[$ts:tactic]*))

declare_syntax_cat kuratowskiEqualRow
syntax ident ident : kuratowskiEqualRow
macro "identify_pair_codes " "[" rows:kuratowskiEqualRow,* "]" : tactic => do
  let ts ← rows.getElems.mapM fun row => do
    let `(kuratowskiEqualRow| $h:ident $k:ident) := row | Lean.Macro.throwUnsupported
    let inj := Lean.mkIdent `PureKuratowski.code_injective
    let refl := Lean.mkIdent `rfl
    `(tactic| obtain ⟨$refl:ident, $refl:ident⟩ := $inj $h $k)
  `(tactic| ($[$ts:tactic]*))

end PPAC.Migration.ModelContext
