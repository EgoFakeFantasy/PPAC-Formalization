import PPAC.Migration.SourceAlgebra

/-! Composition of transports between source proof contexts. -/
namespace PPAC.Migration.ProofTransport
open Source

abbrev Along {m n} (Γ : Context m) (Δ : Context n) (r : Fin m → Fin n) :=
  ∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)

theorem compose {m n l} {Γ : Context m} {Δ : Context n} {Θ : Context l}
    (r : Fin m → Fin n) (s : Fin n → Fin l) (first : Along Γ Δ r) (second : Along Δ Θ s) :
    Along Γ Θ (s ∘ r) :=
  fun {p} hp => SourceAlgebra.rename_comp p r s ▸ second (first hp)

end PPAC.Migration.ProofTransport
