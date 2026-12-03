/- Pinned ProbePresentations.Word.head_transport/head_transport_eq_some.
Exact head relations for the existing literal internal transport, not a fresh
word map. Source and target Raw cases include every internal finite length. -/
import PPAC.Migration.ConstructionProbeGatesSyntax
import PPAC.Migration.ConstructionProbeWordTransport

namespace PPAC.Migration.ConstructionProbeHeadTransport
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeRawTransport ConstructionProbeGates
open ForcingSupportSize (MapsTo Injection)
set_option maxRecDepth 8192

theorem head_transport_some (hM : FirstOrder.Theory.Models M nativeZF)
    {w D N S SN zero f g q Q s gs : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hf : MapsTo D N f) (hg : Injection S SN g)
    (htr : Value w D S SN f g q Q) (hgs : PureKuratowski.PairMember M s gs g) :
    HeadSome w N SN Q gs ↔ HeadSome w D S q s := by
  constructor
  · intro hhead
    rcases cases_raw hM hw hz hzw (value_raw hf htr).1 with ⟨x,hx⟩ | ⟨t,v,ht⟩
    · obtain ⟨fx,hfx,_⟩ := hf.1.2 x hx.1
      exact (old_no_head hz (transport_old hM hz hf hx hfx htr) hhead).elim
    · obtain ⟨gt,hgt,_⟩ := hg.1.1.2 t (ConstructionProbeRawAction.cons_letter ht)
      obtain ⟨V,hV⟩ := value_total hM hf hg.1 (cons_raw ht).1
      have hmapped := transport_cons hM hw hf hg.1 ht hgt hV htr
      have he := head_unique hM hw ⟨V,hmapped⟩ hhead
      subst gt
      have he := hg.2 t s gs hgt hgs
      subst t
      exact ⟨v,ht⟩
  · rintro ⟨t,ht⟩
    obtain ⟨T,hT⟩ := value_total hM hf hg.1 (cons_raw ht).1
    exact ⟨T,transport_cons hM hw hf hg.1 ht hgs hT htr⟩

end PPAC.Migration.ConstructionProbeHeadTransport
