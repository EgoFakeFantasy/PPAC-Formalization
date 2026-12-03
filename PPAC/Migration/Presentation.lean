import PPAC.Migration.ReverseSyntax
import PPAC.Migration.TheoryTransport

/-! 纯句法规范化的理论呈现等价。两个方向均使用原Hilbert核；源自然演绎反向编译另行处理。 -/
namespace PPAC.Migration.Presentation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
attribute [local implicit_reducible] SetTheory.signature

/-- 将任意原生理论的全部闭公理（含任意模式）回译成源8构造器语法。 -/
def source (T : FirstOrder.Theory ℒ) : Source.Theory :=
  fun q => ∃ p, T p ∧ q = Reverse.sentence p
end PPAC.Migration.Presentation
