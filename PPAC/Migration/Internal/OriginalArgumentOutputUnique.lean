import PPAC.Migration.Internal.ObtainObjects
import PPAC.Migration.Internal.OriginalArgumentValueSyntax
import PPAC.Migration.Internal.SmallModeArgumentOutputUnique

/-! 对原Run₂全部内部候选的Nil／Cons输出唯一性；真实子运行提供组件自然性。 -/
namespace PPAC.Migration.Internal.OriginalArgumentOutputUnique
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem cons_case_against_nil {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w mode depth parameter n q : Fin m) (hw : Derives Γ (omega w))
    (hn : Derives Γ (StructuralListSyntax.nilCode w n))
    (hc : Derives Γ (OriginalArgumentCaseSyntax.consCase w mode depth parameter n q)) : Derives Γ .bot :=
  SmallModeArgumentOutputUnique.cons_case_against_nil hZ w mode depth parameter n q hw hn hc

model_theorem nil_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter n q v : Fin m) ⟪originalModeNumeral⟫
    (hd : Derives Γ (.mem depth w)) (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (StructuralListSyntax.nilCode w n)) (hq : Derives Γ (StructuralListSyntax.nilCode w q))
    (hr : Derives Γ (OriginalTransformRowSyntax.run 2 w mode depth parameter n v)) : Derives Γ (.equal v q) :=
  SmallModeArgumentOutputUnique.nil_unique hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter n q v hw hm hd hp hn hq hr

model_theorem cons_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (three : Bool)
    (w mode depth parameter ell c d n q h t H T v : Fin m) ⟪originalModeNumeral⟫
    (hd : Derives Γ (.mem depth w)) (hp : Derives Γ (.mem parameter w))
    ⟪consInputAndOutputValues⟫
    (hr : Derives Γ (OriginalTransformRowSyntax.run 2 w mode depth parameter n v)) : Derives Γ (.equal v q) :=
  SmallModeArgumentOutputUnique.cons_unique hZ (OriginalScalarClasses.mode three) (OriginalScalarClasses.mode_lt_four three)
    w mode depth parameter ell c d n q h t H T v hw hm hd hp hci hco hh ht hr

end PPAC.Migration.Internal.OriginalArgumentOutputUnique
