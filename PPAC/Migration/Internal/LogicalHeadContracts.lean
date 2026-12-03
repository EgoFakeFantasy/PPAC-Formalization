import Lean
import PPAC.Migration.Internal.LogicalHeadNormalization

/-! Specialize the shared normalization proof to a logical rule's original head.
The code count fixes the order of witnesses in the existential block. -/
namespace PPAC.Migration.Internal.LogicalHeadContracts
open Lean Elab Command
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax

elab "derive_logical_head " prog:ident " for " rhs:ident &"arity" arity:num &"witnesses" codes:num : command => do
  let atValues := mkIdentFrom prog `atValues
  let atValues_rename := mkIdentFrom prog `atValues_rename
  let body := mkIdentFrom prog `body
  let normalized := mkIdentFrom prog `normalized
  let body_lift := mkIdentFrom prog `body_lift
  let normalized_rename := mkIdentFrom prog `normalized_rename
  let intro_normalized := mkIdentFrom prog `intro_normalized
  let head_iff := mkIdentFrom prog `head_iff
  elabCommand (← `(command|
    def $atValues {m} (w row : Fin m) (env : Fin $arity → Fin m) (ys : Fin $codes → Fin m) : PPAC.Migration.Source.Formula m :=
      ($prog).matrix w row env ys))
  elabCommand (← `(command|
    theorem $atValues_rename {m l} (w row : Fin m) (env : Fin $arity → Fin m) (ys : Fin $codes → Fin m) (ρ : Fin m → Fin l) :
        ($atValues w row env ys).rename ρ = $atValues (ρ w) (ρ row) (fun i => ρ (env i)) (fun i => ρ (ys i)) :=
      ($prog).matrix_rename w row env ys ρ))
  elabCommand (← `(command|
    def $body {m} (w row : Fin m) (env : Fin $arity → Fin m) : PPAC.Migration.Source.Formula (m+$codes) :=
      $atValues (old $codes w) (old $codes row) (fun i => old $codes (env i)) (slot $codes)))
  elabCommand (← `(command|
    def $normalized {m} (w row : Fin m) (env : Fin $arity → Fin m) : PPAC.Migration.Source.Formula m := existsMany $codes ($body w row env)))
  elabCommand (← `(command|
    theorem $body_lift {m l} (w row : Fin m) (env : Fin $arity → Fin m) (ρ : Fin m → Fin l) :
        ($body w row env).rename (lift $codes ρ) = $body (ρ w) (ρ row) (fun i => ρ (env i)) :=
      ($prog).body_lift w row env ρ))
  elabCommand (← `(command|
    theorem $normalized_rename {m l} (w row : Fin m) (env : Fin $arity → Fin m) (ρ : Fin m → Fin l) :
        ($normalized w row env).rename ρ = $normalized (ρ w) (ρ row) (fun i => ρ (env i)) :=
      ($prog).normalized_rename w row env ρ))
  elabCommand (← `(command|
    theorem $intro_normalized {m} {Γ : PPAC.Migration.Source.Context m} (w row : Fin m) (env : Fin $arity → Fin m) (ys : Fin $codes → Fin m)
        (hc : PPAC.Migration.Source.Derives Γ ($atValues w row env ys)) : PPAC.Migration.Source.Derives Γ ($normalized w row env) :=
      ($prog).intro_normalized w row env ys hc))
  elabCommand (← `(command|
    theorem $head_iff {m} {Γ : PPAC.Migration.Source.Context m} (hZ : ZFContext.Evidence Γ) (w row : Fin m) (env : Fin $arity → Fin m)
        (hw : PPAC.Migration.Source.Derives Γ (omega w)) (hn : PPAC.Migration.Source.Derives Γ (environmentNat $arity w env)) :
        PPAC.Migration.Source.Derives Γ ((graph $rhs w env row).iff ($normalized w row env)) :=
      ($prog).head_iff hZ w row env hw hn))

end PPAC.Migration.Internal.LogicalHeadContracts
