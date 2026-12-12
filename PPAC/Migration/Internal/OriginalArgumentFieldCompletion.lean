import PPAC.Migration.Internal.OriginalArgumentFieldUnique
import PPAC.Migration.Internal.SmallModeArgumentFieldCompletion

/-! 原Run₂与全部内部字段像的完整双条件：反向由实际输出及字段码单射性取得。 -/
namespace PPAC.Migration.Internal.OriginalArgumentFieldCompletion
open Source SourceAlgebra SourceLogic OmegaSyntax
open OriginalArgumentFieldSyntax (fields fields_rename)
open SyntaxRenameQuerySyntax (of_eq)

def mapped {m} (w mode depth parameter k c d n q : Fin m) : Formula m :=
  (SyntaxMixedImageCodeSyntax.termList w k c d q).conj (fields w mode depth parameter k n q)

model_theorem run_from_fiber {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool) (w mode depth parameter a b c d n k q : Fin m)
    ⟪originalModeNumeral⟫
    (hd : Derives Γ (Formula.mem depth w))
    (hparam : Derives Γ (Formula.mem parameter w))
    (hpr : Derives Γ (OriginalNumericTermValueSyntax.promise w mode depth parameter a b c d))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    (hf : Derives Γ (OriginalArgumentValueSyntax.fiber w mode depth parameter k c d n))
    (hQ : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k c d q))
    (hF : Derives Γ (fields w mode depth parameter k n q))
    : Derives Γ (OriginalTransformRowSyntax.run 2 w mode depth parameter n q) :=
  SmallModeArgumentFieldCompletion.run_from_fiber hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter a b c d n k q hw hm hd hparam hpr hL hf hQ hF

model_theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool) (w mode depth parameter a b c d n k q : Fin m)
    ⟪originalModeNumeral⟫
    (hd : Derives Γ (Formula.mem depth w))
    (hparam : Derives Γ (Formula.mem parameter w))
    ⟪typedArgumentPromise⟫
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n))
    : Derives Γ ((OriginalTransformRowSyntax.run 2 w mode depth parameter n q).iff (mapped w mode depth parameter k c d n q)) :=
  SmallModeArgumentFieldCompletion.run_iff hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter a b c d n k q hw hm hd hparam hc hpr hL

end PPAC.Migration.Internal.OriginalArgumentFieldCompletion
