/- Pinned ProbeWords.Path.exit, dvd_target_of_inCone, head_separation and alphabet.
The action and quotient are the already constructed source objects. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeTarget
import PPAC.Migration.ConstructionBaseMonoid

namespace PPAC.Migration.ConstructionProbeAlphabet
ppac_model M in_universe u
open ForcingDiagramOrder (Product product product_semantics)
open ForcingDiagramPoset (LeftCancelMonoid Conical)
open ForcingSupportSize (MapsTo)
open ConstructionProbePath
open ConstructionProbeLetters
open ConstructionProbeAction (ActionLaws projected_indices)
open ConstructionProbeTarget (TargetLaws)
open ConstructionBaseMonoid (Divides)
set_option maxRecDepth 8192

def ExitValue (mul K d c z : M.Carrier .set) : Prop :=
  ∃ t, PureKuratowski.PairMember M c t K ∧ Product mul t d z

def exitValue {m : Nat} (mul K d c z : Fin m) : Project.Formula 1 m :=
  .existsE (.conj (ProjectSyntax.encode id (Source.SetLanguage.edge K.succ c.succ 0))
    (ProjectSyntax.encode id (product mul.succ 0 d.succ z.succ)))

interpret_project_formula exitValue {m} (mul K d c z) ↔ ExitValue
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    product_semantics (M := M)]

def ExitGraph (mul K d E : M.Carrier .set) : Prop :=
  ∀ c z, PureKuratowski.PairMember M c z E ↔ ExitValue mul K d c z

theorem exists_exit (hM : FirstOrder.Theory.Models M nativeZF) {D mul e L K d : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hK : MapsTo L D K)
    (hd : (Project.FirstOrderSemantics.reduct M).mem d D) :
    ∃ E, MapsTo L D E ∧ ExitGraph mul K d E := by
  let schema : Project.BinarySchema 3 :=
    { body := exitValue 2 3 4 1 0, freeClosed := exitValue_freeClosed _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 3 :=
    { bound := Fin.cases mul (Fin.cases K (fun _ => d)), free := fun _ => D }
  have he : ∀ c z, schema.denote env c z ↔ ExitValue mul K d c z :=
    fun c z => exitValue_semantics hM ((env.push c).push z) 2 3 4 1 0
  obtain ⟨E,hE,hgraph⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env (source := L) (target := D) (by
      intro c hc
      obtain ⟨t,ht,_⟩ := hK.1.2 c hc
      obtain ⟨z,_,hz⟩ := (hm.2.1 t (hK.2 c t ht)).1 d hd
      exact ⟨z,(he c z).mpr ⟨t,ht,hz⟩⟩) (by
      intro c _ z v hz hv
      obtain ⟨t,ht,hz⟩ := (he c z).mp hz
      obtain ⟨r,hr,hv⟩ := (he c v).mp hv
      have htr := ForcingConditionGraphs.function_unique hK.1 hr ht
      subst r
      exact (hm.2.1 t (hK.2 c t ht)).2.1 d z v hd hz hv) (by
      intro c z _ hz
      obtain ⟨t,ht,hz⟩ := (he c z).mp hz
      exact ConstructionProbeTransitions.product_closed hm (hK.2 c t ht) hd hz)
  refine ⟨E,(ForcingSupportSize.native_mapsTo hM L D E).mpr hE,fun c z => ?_⟩
  refine (hgraph c z).trans ⟨fun h => (he c z).mp h.2,fun h => ?_⟩
  have hcopy := h
  obtain ⟨t,ht,_⟩ := hcopy
  exact ⟨ForcingConditionGraphs.function_input hK.1 ht,(he c z).mpr h⟩

def InCone (L A b c : M.Carrier .set) : Prop :=
  ∃ t, (Project.FirstOrderSemantics.reduct M).mem t L ∧ Product A b t c

theorem dvd_target_of_inCone {D mul e L I A K projection T b c z : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hI : Representatives D L I) (hA : MapsTo I L A)
    (hK : MapsTo L D K) (hLaws : TargetLaws mul projection T A K)
    (hcone : InCone L A b c) (hz : PureKuratowski.PairMember M c z K) : Divides D mul b z := by
  obtain ⟨t,ht,hact⟩ := hcone
  obtain ⟨v,hv,_⟩ := hK.1.2 t ht
  have hb := (projected_indices hI hA hact).1
  obtain ⟨bv,_,hbv⟩ := (hm.2.1 b hb).1 v (hK.2 t v hv)
  have hcz := hLaws.2 b t c v bv hact hv hbv
  have he := ForcingConditionGraphs.function_unique hK.1 hcz hz
  exact ⟨v,hK.2 t v hv,he ▸ hbv⟩

theorem exit_act {D mul e L I A K projection T d E b c s z bz : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hI : Representatives D L I) (hA : MapsTo I L A)
    (hK : MapsTo L D K) (hLaws : TargetLaws mul projection T A K)
    (hd : (Project.FirstOrderSemantics.reduct M).mem d D) (hE : ExitGraph mul K d E)
    (hact : Product A b c s) (hz : PureKuratowski.PairMember M c z E)
    (hbz : Product mul b z bz) : PureKuratowski.PairMember M s bz E := by
  obtain ⟨t,ht,htd⟩ := (hE c z).mp hz
  have hb := (projected_indices hI hA hact).1
  have htD := hK.2 c t ht
  obtain ⟨bt,_,hbt⟩ := (hm.2.1 b hb).1 t htD
  exact (hE s bz).mpr ⟨bt,hLaws.2 b c s t bt hact ht hbt,
    (hm.2.2 b t d bt z bz hb htD hd hbt htd).mpr hbz⟩

theorem head_separation {D mul e L I A K projection T d E c q : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hc : Conical D mul e)
    (hI : Representatives D L I) (hA : MapsTo I L A) (hK : MapsTo L D K)
    (hLaws : TargetLaws mul projection T A K)
    (hd : (Project.FirstOrderSemantics.reduct M).mem d D) (hne : d ≠ e)
    (hE : ExitGraph mul K d E) (hq : PureKuratowski.PairMember M c q E) : ¬ InCone L A q c := by
  intro hcone
  obtain ⟨t,ht,htd⟩ := (hE c q).mp hq
  obtain ⟨v,hv,hqv⟩ := dvd_target_of_inCone hm hI hA hK hLaws hcone ht
  have htD := hK.2 c t ht
  obtain ⟨dv,hdvD,hdv⟩ := (hm.2.1 d hd).1 v hv
  have htdv := (hm.2.2 t d v q dv t htD hd hv htd hdv).mp hqv
  have hte : Product mul t e t := (hm.1.2 t htD t).2.mpr rfl
  have heq := (hm.2.1 t htD).2.2 dv e t hdvD hm.1.1 htdv hte
  exact hne (hc d v hd hv (heq ▸ hdv)).1

def ExitLaws (mul L A E : M.Carrier .set) : Prop :=
  (∀ b c s z bz, Product A b c s → PureKuratowski.PairMember M c z E →
    Product mul b z bz → PureKuratowski.PairMember M s bz E) ∧
  (∀ c q, (Project.FirstOrderSemantics.reduct M).mem c L →
    PureKuratowski.PairMember M c q E → ¬ InCone L A q c)

def Alphabet (D mul e L I A E : M.Carrier .set) : Prop :=
  Representatives D L I ∧ MapsTo I L A ∧ ActionLaws mul e L A ∧ MapsTo L D E ∧ ExitLaws mul L A E

theorem alphabet_laws {D mul e L I A K projection T d E : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hc : Conical D mul e)
    (hI : Representatives D L I) (hA : MapsTo I L A) (ha : ActionLaws mul e L A)
    (hK : MapsTo L D K) (hLaws : TargetLaws mul projection T A K)
    (hd : (Project.FirstOrderSemantics.reduct M).mem d D) (hne : d ≠ e)
    (hEm : MapsTo L D E) (hE : ExitGraph mul K d E) : Alphabet D mul e L I A E := by
  exact ⟨hI,hA,ha,hEm,
    fun _ _ _ _ _ hact hz hbz => exit_act hm hI hA hK hLaws hd hE hact hz hbz,
    fun _ _ _ hq => head_separation hm hc hI hA hK hLaws hd hne hE hq⟩

def exitGraph {m : Nat} (mul K d E : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge E.succ.succ 1 0)) (exitValue
    mul.succ.succ K.succ.succ d.succ.succ 1 0))))

interpret_project_formula exitGraph {m} (mul K d E) ↔ ExitGraph
  closed_with [ProjectSyntax.freeClosed, exitValue_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    exitValue_semantics hM]

def inCone {m : Nat} (L A b c : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (.mem (.bound 0) (.bound L.succ)) (ProjectSyntax.encode id (product A.succ b.succ 0
    c.succ))))

interpret_project_formula inCone {m} (L A b c) ↔ InCone
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), product_semantics (M := M)]

def exitLaws {m : Nat} (mul L A E : Fin m) : Project.Formula 1 m :=
  (.conj (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ProjectSyntax.encode id (product
    A.succ.succ.succ.succ.succ 4 3 2)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge
    E.succ.succ.succ.succ.succ 3 1)) (.imp (ProjectSyntax.encode id (product mul.succ.succ.succ.succ.succ 4 1
    0)) (ProjectSyntax.encode id (Source.SetLanguage.edge E.succ.succ.succ.succ.succ 2 0)))))))))) (.forallE
    (.forallE (.imp (.mem (.bound 1) (.bound L.succ.succ)) (.imp (ProjectSyntax.encode id
    (Source.SetLanguage.edge E.succ.succ 1 0)) (.neg (inCone L.succ.succ A.succ.succ 0 1)))))))

interpret_project_formula exitLaws {m} (mul L A E) ↔ ExitLaws
  closed_with [ProjectSyntax.freeClosed, inCone_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    product_semantics (M := M), inCone_semantics hM]

def alphabet {m : Nat} (D mul e L I A E : Fin m) : Project.Formula 1 m :=
  (.conj (representatives D L I) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo A I L)) (.conj
    (ConstructionProbeAction.actionLaws mul e L A) (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo E
    L D)) (exitLaws mul L A E)))))

interpret_project_formula alphabet {m} (D mul e L I A E) ↔ Alphabet
  closed_with [ProjectSyntax.freeClosed, exitLaws_freeClosed, representatives_freeClosed,
    ConstructionProbeAction.actionLaws_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), representatives_semantics hM,
    ForcingSupportSize.mapsTo_semantics (M := M), ConstructionProbeAction.actionLaws_semantics hM,
    exitLaws_semantics hM]

end PPAC.Migration.ConstructionProbeAlphabet
