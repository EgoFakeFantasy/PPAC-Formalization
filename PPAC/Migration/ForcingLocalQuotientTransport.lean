/- Pinned QuotientTransport.LocalQuotient.transportEquiv and transport_restrict.
Descend the actual name action through the existing native class projections.
The target uses the moved Cohen filter and moved supporting diagram. -/
import PPAC.Migration.ForcingLocalNameTransport
import PPAC.Migration.ForcingLocalRestriction

namespace PPAC.Migration.ForcingLocalQuotientTransport
ppac_model M in_universe u
open Source (Formula)
open ForcingSupportSize (MapsTo Injection)
open ForcingStabilizer (Action)
open ForcingLocalQuotient (Classes Projection EqualityLaw)
open ForcingLocalAtomic (EqG)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def ImageClass (W a pr ps c d : M.Carrier .set) : Prop :=
  ∃ sigma tau, PureKuratowski.PairMember M sigma c pr ∧ Action W a sigma tau ∧ PureKuratowski.PairMember M tau d ps

def imageClass {k : Nat} (W a pr ps c d : Fin k) : Formula k :=
  .ex (.ex ((Source.SetLanguage.edge pr.castSucc.castSucc (Fin.last k).castSucc c.castSucc.castSucc).conj
    ((ForcingStabilizer.action W.castSucc.castSucc a.castSucc.castSucc (Fin.last k).castSucc (Fin.last (k+1))).conj
      (Source.SetLanguage.edge ps.castSucc.castSucc (Fin.last (k+1)) d.castSucc.castSucc))))

theorem imageClass_semantics {k : Nat} (env : Fin k → M.Carrier .set) (W a pr ps c d : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (imageClass W a pr ps c d) ↔
      ImageClass (env W) (env a) (env pr) (env ps) (env c) (env d) := by
  simp only [imageClass,ImageClass,Formula.Realize,KuratowskiZF.source_edge,ForcingStabilizer.action_semantics (M := M),
    Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

def Graph (W a pr ps f : M.Carrier .set) : Prop :=
  ∀ c d, PureKuratowski.PairMember M c d f ↔ ImageClass W a pr ps c d

def graph {k : Nat} (W a pr ps f : Fin k) : Formula k :=
  .all (.all ((Source.SetLanguage.edge f.castSucc.castSucc (Fin.last k).castSucc (Fin.last (k+1))).iff
    (imageClass W.castSucc.castSucc a.castSucc.castSucc pr.castSucc.castSucc ps.castSucc.castSucc (Fin.last k).castSucc (Fin.last (k+1)))))

theorem graph_semantics {k : Nat} (env : Fin k → M.Carrier .set) (W a pr ps f : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (graph W a pr ps f) ↔
      Graph (env W) (env a) (env pr) (env ps) (env f) := by
  simp only [graph,Graph,Source.Formula.iff,Formula.Realize,KuratowskiZF.source_edge,imageClass_semantics (M := M),
    Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h c d => ⟨(h c d).1,(h c d).2⟩,fun h c d => ⟨(h c d).mp,(h c d).mpr⟩⟩

/-- Reuse the native function constructor and existing exact projections.
The relation quantifies over all representatives and never selects one. -/
theorem exists_transport (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {R : Formula (k+2)} {env : Fin k → M.Carrier .set} {W a g gT r s X Y Q T pr ps nf : M.Carrier .set}
    (hnf : MapsTo X Y nf) (hnGraph : ForcingLocalNameTransport.Graph W a X nf)
    (hnOnto : ∀ y, (Project.FirstOrderSemantics.reduct M).mem y Y →
      ∃ x, (Project.FirstOrderSemantics.reduct M).mem x X ∧ PureKuratowski.PairMember M x y nf)
    (hpr : MapsTo X Q pr) (hps : MapsTo Y T ps)
    (hQ : Classes R env W g r X Q) (hT : Classes R env W gT s Y T)
    (hPr : Projection R env W g r X pr) (hPs : Projection R env W gT s Y ps)
    (hEr : EqualityLaw R env W g r pr) (hEs : EqualityLaw R env W gT s ps)
    (hEq : ∀ sigma tau sigmaT tauT, Action W a sigma sigmaT → Action W a tau tauT →
      (EqG R env W gT s sigmaT tauT ↔ EqG R env W g r sigma tau)) :
    ∃ f, Injection Q T f ∧ Graph W a pr ps f ∧
      ∀ d, (Project.FirstOrderSemantics.reduct M).mem d T →
        ∃ c, (Project.FirstOrderSemantics.reduct M).mem c Q ∧ PureKuratowski.PairMember M c d f := by
  let params : Fin 4 → M.Carrier .set := Fin.cases W (Fin.cases a (Source.SetLanguage.args2 pr ps))
  let query := imageClass (0 : Fin 6) 1 2 3 4 5
  let penv : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 4 :=
    { bound := fun i => params i.rev, free := fun _ => Q }
  have hRel : ∀ c d, (ProjectSyntax.binary query).denote penv c d ↔ ImageClass W a pr ps c d := by
    intro c d
    rw [ForcingMapConditions.binary_semantics hM query params Q c d]
    simp only [ForcingMapConditions.MapRel,query,imageClass_semantics (M := M),params]
    rfl
  have ht : ∀ c, (Project.FirstOrderSemantics.reduct M).mem c Q →
      ∃ d, (ProjectSyntax.binary query).denote penv c d := by
    intro c hc
    obtain ⟨sigma,hs,hsc⟩ := ForcingLocalQuotient.projection_onto hQ hPr hc
    obtain ⟨tau,hst,_⟩ := hnf.1.2 sigma hs
    obtain ⟨d,htd,_⟩ := hps.1.2 tau (hnf.2 sigma tau hst)
    exact ⟨d,(hRel c d).mpr ⟨sigma,tau,hsc,((hnGraph sigma tau).mp hst).2,htd⟩⟩
  have hu : ∀ c d e, (ProjectSyntax.binary query).denote penv c d →
      (ProjectSyntax.binary query).denote penv c e → d = e := by
    intro c d e hd he
    obtain ⟨sigma,sigmaT,hsc,hs,hsd⟩ := (hRel c d).mp hd
    obtain ⟨tau,tauT,htc,ht,hte⟩ := (hRel c e).mp he
    exact (hEs sigmaT tauT d e hsd hte).mpr
      ((hEq sigma tau sigmaT tauT hs ht).mpr ((hEr sigma tau c c hsc htc).mp rfl))
  obtain ⟨f,hf,he⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) (ProjectSyntax.binary query) penv (source := Q) (target := T)
    ht (fun c _ d e hd he => hu c d e hd he) (by
      intro c d _ hd
      obtain ⟨_,tau,_,_,htd⟩ := (hRel c d).mp hd
      exact hps.2 tau d htd)
  have hGraph : Graph W a pr ps f := by
    intro c d
    exact (he c d).trans ⟨fun h => (hRel c d).mp h.2,fun h => by
      obtain ⟨sigma,tau,hsc,hs,htd⟩ := h
      exact ⟨hpr.2 sigma c hsc,(hRel c d).mpr ⟨sigma,tau,hsc,hs,htd⟩⟩⟩
  refine ⟨f,⟨(ForcingSupportSize.native_mapsTo hM Q T f).mpr hf,?_⟩,hGraph,?_⟩
  · intro c d e hce hde
    obtain ⟨sigma,sigmaT,hsc,hs,hse⟩ := (hGraph c e).mp hce
    obtain ⟨tau,tauT,htd,ht,hte⟩ := (hGraph d e).mp hde
    exact (hEr sigma tau c d hsc htd).mpr
      ((hEq sigma tau sigmaT tauT hs ht).mp ((hEs sigmaT tauT e e hse hte).mp rfl))
  · intro d hd
    obtain ⟨tau,ht,htd⟩ := ForcingLocalQuotient.projection_onto hT hPs hd
    obtain ⟨sigma,hs,hst⟩ := hnOnto tau ht
    obtain ⟨c,hsc,_⟩ := hpr.1.2 sigma hs
    exact ⟨c,hpr.2 sigma c hsc,(hGraph c d).mpr ⟨sigma,tau,hsc,((hnGraph sigma tau).mp hst).2,htd⟩⟩

end PPAC.Migration.ForcingLocalQuotientTransport
