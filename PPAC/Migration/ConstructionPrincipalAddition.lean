/- Rational principal-cut addition used by the source Base.margin arithmetic.
The operation is independent of fraction codes. This is not yet addition of
arbitrary cuts, nor a complete ordered real field. -/
import PPAC.Migration.ConstructionFractionAddition
import PPAC.Migration.ConstructionCutWeights

namespace PPAC.Migration.ConstructionPrincipalAddition
ppac_model M in_universe u
open ConstructionFractionOrder ConstructionFractionAddition ConstructionRealCuts
set_option maxRecDepth 8192

def Represented (hM : FirstOrder.Theory.Models M nativeZF) (w Q c : M.Carrier .set) : Prop :=
  ∃ q, (Project.FirstOrderSemantics.reduct M).mem q Q ∧ Principal hM w Q q c

def PrincipalAdd (hM : FirstOrder.Theory.Models M nativeZF) (w Q c d e : M.Carrier .set) : Prop :=
  ∃ q r s, (Project.FirstOrderSemantics.reduct M).mem q Q ∧ (Project.FirstOrderSemantics.reduct M).mem r Q ∧
    Principal hM w Q q c ∧ Principal hM w Q r d ∧ Sum hM w q r s ∧ Principal hM w Q s e

theorem add_comm (hM : FirstOrder.Theory.Models M nativeZF) {w Q c d e : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (he : PrincipalAdd hM w Q c d e) : PrincipalAdd hM w Q d c e := by
  obtain ⟨q,r,s,hq,hr,hc,hd,hs,he⟩ := he
  exact ⟨r,q,s,hr,hq,hd,hc,sum_comm hM hw hs,he⟩

/-- Cancellation holds for the actual cut objects, not merely chosen codes. -/
theorem add_le_iff (hM : FirstOrder.Theory.Models M nativeZF) {w Q c c' d e e' : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hQ : Carrier w Q)
    (he : PrincipalAdd hM w Q c d e) (he' : PrincipalAdd hM w Q c' d e') : Subset e e' ↔ Subset c c' := by
  obtain ⟨q,r,s,hq,hr,hc,hd,hs,he⟩ := he
  obtain ⟨q',r',s',hq',hr',hc',hd',hs',he'⟩ := he'
  have hrr := (principal_eq_iff hM hw hQ hr hr' hd hd').mp rfl
  obtain ⟨mid,hm⟩ := sum_exists hM hw ((hQ q').mp hq') ((hQ r).mp hr)
  obtain ⟨t,ht⟩ := exists_principal hM w Q mid
  have hrefl := le_refl hM hw ((hQ q').mp hq')
  have het : t = e' := principal_sum_independent hM hw hQ hm hs' ⟨hrefl,hrefl⟩ hrr ht he'
  have hmCopy := hm
  have hsCopy := hs
  obtain ⟨a,b,c0,d0,n,den,_,_,hsc,_⟩ := hsCopy
  obtain ⟨a',b',c0',d0',n',den',_,_,hmc,_⟩ := hmCopy
  rw [← het]
  exact (principal_subset_iff hM hw hQ ((hQ s).mpr ⟨n,den,hsc⟩) ((hQ mid).mpr ⟨n',den',hmc⟩) he ht).trans
    ((sum_right_le_iff hM hw hs hm).trans (principal_subset_iff hM hw hQ hq hq' hc hc').symm)

end PPAC.Migration.ConstructionPrincipalAddition
