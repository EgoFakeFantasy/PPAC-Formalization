/- Pinned LocalQuotients.LocalQuotient.restrict:485, restrict_ofName:494,
restrict_refl:498 and restrict_restrict:503. Descend by the exact same
representative through the native function constructor, without choosing one. -/
import PPAC.Migration.ForcingLocalQuotient

namespace PPAC.Migration.ForcingLocalRestriction
ppac_model M in_universe u
open Source (Formula)
open Source.SetLanguage (args2)
open ForcingSupportSize (MapsTo)
open ForcingPowerName (Subset)
open ForcingLocalQuotient (Classes Projection EqualityLaw)
open ForcingLocalAtomic (EqG)
open ForcingProductFamily (Presentation)
open ForcingProductSymmetry (orderFormula)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def ImageClass (pr ps c d : M.Carrier .set) : Prop :=
  ∃ sigma, PureKuratowski.PairMember M sigma c pr ∧ PureKuratowski.PairMember M sigma d ps

def imageClass {k : Nat} (pr ps c d : Fin k) : Formula k :=
  .ex ((Source.SetLanguage.edge pr.castSucc (Fin.last k) c.castSucc).conj
    (Source.SetLanguage.edge ps.castSucc (Fin.last k) d.castSucc))

theorem imageClass_semantics {k : Nat} (env : Fin k → M.Carrier .set) (pr ps c d : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (imageClass pr ps c d) ↔
      ImageClass (env pr) (env ps) (env c) (env d) := by
  simp only [imageClass,ImageClass,Formula.Realize,KuratowskiZF.source_edge,
    Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

def Restriction (pr ps f : M.Carrier .set) : Prop :=
  ∀ c d, PureKuratowski.PairMember M c d f ↔ ImageClass pr ps c d

def restriction {k : Nat} (pr ps f : Fin k) : Formula k :=
  .all (.all ((Source.SetLanguage.edge f.castSucc.castSucc (Fin.last k).castSucc (Fin.last (k+1))).iff
    (imageClass pr.castSucc.castSucc ps.castSucc.castSucc (Fin.last k).castSucc (Fin.last (k+1)))))

theorem restriction_semantics {k : Nat} (env : Fin k → M.Carrier .set) (pr ps f : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (restriction pr ps f) ↔
      Restriction (env pr) (env ps) (env f) := by
  simp only [restriction,Restriction,Source.Formula.iff,Formula.Realize,KuratowskiZF.source_edge,
    imageClass_semantics (M := M),Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h c d => ⟨(h c d).1,(h c d).2⟩,fun h c d => ⟨(h c d).mp,(h c d).mpr⟩⟩

theorem exists_restriction (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {R : Formula (k+2)} {env : Fin k → M.Carrier .set} {W g r s X Y Q T pr ps : M.Carrier .set}
    (hXY : Subset X Y) (hpr : MapsTo X Q pr) (hps : MapsTo Y T ps)
    (hQ : Classes R env W g r X Q) (hPr : Projection R env W g r X pr)
    (hEr : EqualityLaw R env W g r pr) (hEs : EqualityLaw R env W g s ps)
    (hpreserve : ∀ sigma tau, EqG R env W g r sigma tau → EqG R env W g s sigma tau) :
    ∃ f, MapsTo Q T f ∧ Restriction pr ps f := by
  let params : Fin 2 → M.Carrier .set := args2 pr ps
  let query := imageClass (0 : Fin 4) 1 2 3
  let penv : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 :=
    { bound := fun i => params i.rev, free := fun _ => Q }
  have hRel : ∀ c d, (ProjectSyntax.binary query).denote penv c d ↔ ImageClass pr ps c d := by
    intro c d
    rw [ForcingMapConditions.binary_semantics hM query params Q c d]
    simp only [ForcingMapConditions.MapRel,query,imageClass_semantics (M := M),params]
    rfl
  have ht : ∀ c, (Project.FirstOrderSemantics.reduct M).mem c Q →
      ∃ d, (ProjectSyntax.binary query).denote penv c d := by
    intro c hc
    obtain ⟨sigma,hs,hsc⟩ := ForcingLocalQuotient.projection_onto hQ hPr hc
    obtain ⟨d,hsd,_⟩ := hps.1.2 sigma (hXY sigma hs)
    exact ⟨d,(hRel c d).mpr ⟨sigma,hsc,hsd⟩⟩
  have hu : ∀ c d e, (ProjectSyntax.binary query).denote penv c d →
      (ProjectSyntax.binary query).denote penv c e → d = e := by
    intro c d e hd he
    obtain ⟨sigma,hsc,hsd⟩ := (hRel c d).mp hd
    obtain ⟨tau,htc,hte⟩ := (hRel c e).mp he
    exact (hEs sigma tau d e hsd hte).mpr (hpreserve sigma tau ((hEr sigma tau c c hsc htc).mp rfl))
  obtain ⟨f,hf,he⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) (ProjectSyntax.binary query) penv (source := Q) (target := T)
    ht (fun c _ d e hd he => hu c d e hd he) (by
      intro c d _ hd
      obtain ⟨sigma,_,hsd⟩ := (hRel c d).mp hd
      exact hps.2 sigma d hsd)
  refine ⟨f,(ForcingSupportSize.native_mapsTo hM Q T f).mpr hf,?_⟩
  intro c d
  exact (he c d).trans ⟨fun h => (hRel c d).mp h.2,fun h => by
    obtain ⟨sigma,hsc,hsd⟩ := h
    exact ⟨hpr.2 sigma c hsc,(hRel c d).mpr ⟨sigma,hsc,hsd⟩⟩⟩

theorem restrict_ofName {pr ps f sigma c d : M.Carrier .set}
    (hf : Restriction pr ps f) (hc : PureKuratowski.PairMember M sigma c pr)
    (hd : PureKuratowski.PairMember M sigma d ps) : PureKuratowski.PairMember M c d f :=
  (hf c d).mpr ⟨sigma,hc,hd⟩

theorem restrict_refl {k : Nat} {R : Formula (k+2)} {env : Fin k → M.Carrier .set}
    {W g r X Q pr f : M.Carrier .set}
    (hpr : MapsTo X Q pr) (hQ : Classes R env W g r X Q) (hPr : Projection R env W g r X pr)
    (hf : Restriction pr pr f) : ForcingConditionGraphs.IdentityGraph Q f := by
  intro c d
  constructor
  · intro hcd
    obtain ⟨sigma,hsc,hsd⟩ := (hf c d).mp hcd
    exact ⟨hpr.2 sigma c hsc,ForcingConditionGraphs.function_unique hpr.1 hsc hsd⟩
  · rintro ⟨hc,rfl⟩
    obtain ⟨sigma,_,hsc⟩ := ForcingLocalQuotient.projection_onto hQ hPr hc
    exact (hf c c).mpr ⟨sigma,hsc,hsc⟩

/-- Compose the actual descended function graphs; the same representative
witness gives the direct restriction. No quotient representative is chosen. -/
theorem restrict_restrict {X Y Z Q T U pr ps pt f g h : M.Carrier .set}
    (hXY : Subset X Y) (hYZ : Subset Y Z)
    (hpr : MapsTo X Q pr) (hps : MapsTo Y T ps) (hpt : MapsTo Z U pt)
    (hg : MapsTo T U g) (hf : Restriction pr ps f) (hG : Restriction ps pt g)
    (hh : Restriction pr pt h) : ForcingConditionGraphs.CompositionGraph Q g f h := by
  intro c e
  constructor
  · intro hce
    obtain ⟨sigma,hsc,hse⟩ := (hh c e).mp hce
    have hsX := ForcingConditionGraphs.function_input hpr.1 hsc
    obtain ⟨d,hsd,_⟩ := hps.1.2 sigma (hXY sigma hsX)
    exact ⟨hpr.2 sigma c hsc,d,(hf c d).mpr ⟨sigma,hsc,hsd⟩,(hG d e).mpr ⟨sigma,hsd,hse⟩⟩
  · rintro ⟨_,d,hcd,hde⟩
    obtain ⟨sigma,hsc,hsd⟩ := (hf c d).mp hcd
    have hsX := ForcingConditionGraphs.function_input hpr.1 hsc
    obtain ⟨e',hse',_⟩ := hpt.1.2 sigma (hYZ sigma (hXY sigma hsX))
    have hde' := (hG d e').mpr ⟨sigma,hsd,hse'⟩
    have he := ForcingConditionGraphs.function_unique hg.1 hde' hde
    exact (hh c e).mpr ⟨sigma,hsc,he ▸ hse'⟩

/-- Actual source roots: range monotonicity gives LocalName inclusion, and
local atomic monotonicity gives well-definedness on the constructed classes. -/
theorem actual_restriction (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (mul : Fin k)
    {I K B w e g r s G F nameBound J L HJ HL X Y Q T pr ps : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid (env (rho 0)) (env mul) e)
    (hp : Presentation (env (rho 0)) I K B w (env (rho 1)) (env (rho 2))
      (env (rho 3)) (env (rho 4)) (env (rho 5)) (env (rho 6)))
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hr : ForcingSupportSize.Injection (env (rho 0)) I r)
    (hs : ForcingSupportSize.Injection (env (rho 0)) I s)
    (hsr : ForcingDiagramOrder.Le (env (rho 0)) (env mul) s r)
    (hJ : ForcingSupportedNames.Range (env (rho 0)) r J)
    (hL : ForcingSupportedNames.Range (env (rho 0)) s L)
    (hHJ : ForcingLabelPermutations.Fixing G J HJ) (hHL : ForcingLabelPermutations.Fixing G L HL)
    (hX : ForcingLocalNames.Carrier (fun i => env (rho i)) G F nameBound HJ X)
    (hY : ForcingLocalNames.Carrier (fun i => env (rho i)) G F nameBound HL Y)
    (hpr : MapsTo X Q pr) (hps : MapsTo Y T ps)
    (hQ : Classes (orderFormula (rho 0) mul) env (env (rho 6)) g r X Q)
    (hPr : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g r X pr)
    (hPs : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g s Y ps) :
    ∃ f, MapsTo Q T f ∧ Restriction pr ps f := by
  have hJL : Subset J L := fun x hx => (hL x).mpr
    (ConstructionDescentPlacement.range_antitone hsr ((hJ x).mp hx))
  have hXY := ForcingLocalNames.restrict_name hHJ hHL hJL hX hY
  exact exists_restriction hM hXY hpr hps hQ hPr
    (ForcingLocalQuotient.equality_law hM env rho mul hm hp hg hr hPr)
    (ForcingLocalQuotient.equality_law hM env rho mul hm hp hg hs hPs)
    (fun _ _ he => ForcingLocalAtomic.eqG_restrict hM env rho mul hm hp hg hs hsr he)

end PPAC.Migration.ForcingLocalRestriction
