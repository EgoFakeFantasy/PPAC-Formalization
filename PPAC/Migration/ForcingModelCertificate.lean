import PPAC.Migration.HenkinForcingModel

namespace PPAC.Migration.ForcingModelCertificate
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional SymmetricQuotient
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384

private def onQuotient : List Source.Sentence → Project.Formula 1 3
  | [] => SetTheory.Internal.smdl_m (𝒞 := PureKuratowskiProject.convention) (.bound 0) (.bound 2) (.bound 1)
  | p :: ps => .conj (readGround 2 1 Fin.elim0 p) (onQuotient ps)

private theorem closed (ps : List Source.Sentence) : (onQuotient ps).FreeClosed := by
  induction ps with
  | nil => apply SetTheory.Internal.smdl_m_freeClosed <;> rfl
  | cons p ps ih => simpa only [onQuotient,Definitional.Formula.FreeClosed] using And.intro (readGround_closed (2 : Fin 3) 1 Fin.elim0 p) ih

/-- A set-coded structure with the displayed axioms interpreted over its own
carrier and membership relation. The three existential witnesses are shared. -/
def modelSentence (ps : List Source.Sentence) : Project.Sentence where
  formula := .existsE (.existsE (.existsE (onQuotient ps)))
  freeClosed := by simpa only [Definitional.Formula.FreeClosed] using closed ps

theorem kernel (ps : List Source.Sentence) (axioms : ∀ p ∈ ps, Source.SetLanguage.targetTheory p) :
    FirstOrder.Derives nativeZF [] (.imp (InternalConsistency.nativeCon false) (Project.fo_sentence (modelSentence ps))) := by
  apply ModelTransfer.derives
  intro M hM
  intro consistent
  let V := Project.FirstOrderSemantics.reduct M
  obtain ⟨w,ow⟩ := ConstructibleParameters.omega_exists hM
  obtain ⟨z,_,ez⟩ := ConstructibleParameters.numeral_exists hM 0 ow
  let v : Fin 2 → V.Domain := Fin.cases w (fun _ => z)
  have input : Source.Formula.Realize V.mem v (InternalConsistency.con false) := by
    rw [← InternalConsistency.con_rename (m := 0) false (Fin.elim0 : Fin 0 → Fin 2), DefinableMinimaChoice.realize_rename]
    have hs := (Translation.realizes_sentence M _).mp consistent
    change Source.Formula.Realize V.mem (fun i : Fin 0 => v i.elim0) _
    rw [show (fun i : Fin 0 => v i.elim0) = Fin.elim0 from funext (fun i => i.elim0)]
    exact hs
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,Q,B,c,_,_,_,_,_,_,_,_,model,_,_,_,_,_,_,sat,_⟩ :=
    HenkinForcingModel.from_con hM v input ow ez
  apply (Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hM) _).mpr
  intro free
  let env : SetTheory.Env V 0 := ⟨Fin.elim0,free⟩
  let env₃ := ((env.push Q).push B).push c
  change Project.Formula.satisfies env (.existsE (.existsE (.existsE (onQuotient ps))))
  simp only [Project.Formula.satisfies_exists_iff]
  refine ⟨Q,B,c,?_⟩
  change Project.Formula.satisfies env₃ (onQuotient ps)
  induction ps with
  | nil => exact (SetTheory.Internal.smdl_sat_l (KuratowskiZF.interpretation hM) ..).mpr model
  | cons p ps ih =>
    rw [onQuotient,Project.Formula.satisfies_conj_iff]
    refine ⟨(readGround_correct hM env₃ 2 1 Fin.elim0 p).mpr ?_,ih (fun a ha => axioms a (List.mem_cons_of_mem _ ha))⟩
    have hv : (fun i : Fin 0 => env₃.bound (Fin.elim0 i)) = Fin.elim0 := funext (fun i => i.elim0)
    rw [hv]
    exact sat p (axioms p List.mem_cons_self)

end PPAC.Migration.ForcingModelCertificate
