import PPAC.Migration.DerivationTransport
import PPAC.Migration.Contract

/-! 任意源闭句理论的实际原核传输；尚不声称两个ZF呈现等价或内部Con主句。 -/
namespace PPAC.Migration.TheoryTransport
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open YesMetaZFC.SetTheory Syntax
attribute [local implicit_reducible] SetTheory.signature

def theory (T : Source.Theory) : FirstOrder.Theory ℒ :=
  fun p => ∃ q, T q ∧ p = Translation.sentence q

theorem derives_at {T : Source.Theory} {n} {p : Source.Formula n}
    (d : Source.Derives (T.at n) p) {free : Ctx} (ρ : Fin n → Tm [] free) :
    FirstOrder.Derives (theory T) [] (formula ρ p) := by
  apply Compile.derives d ρ []
  rintro q ⟨s, hs, rfl⟩
  rw [Syntax.rename, closed_fromSentence]
  exact FirstOrder.Derives.theory_axiom ⟨s, hs, rfl⟩

/-- 输入源闭句的证明，输出同一闭句原生像的原Hilbert核证书。 -/
theorem sentence {T : Source.Theory} {p : Source.Sentence}
    (d : Source.Derives (T.at 0) p) :
    FirstOrder.Derives (theory T) [] (Translation.sentence p) := by
  simpa only [empty_formula] using derives_at d (Fin.elim0 : Fin 0 → Tm [] [])
end PPAC.Migration.TheoryTransport
