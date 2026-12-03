/- Pinned Models/LocalQuotients.lean:287-323, LocalName and its literal
restriction maps. Reuse PowerName.Candidates, native Separation, and the
existing exact identity graph; no new rank bound or replacement name type. -/
import PPAC.Migration.ForcingLabelBound

namespace PPAC.Migration.ForcingLocalNames
ppac_model M in_universe u
open Source (Formula)
open ForcingSupportedNames (Supported)
open ForcingLabelPermutations (Fixing)
open ReplacementPredicates (paramsUp)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- Exact source PowerCandidate subtype predicate, at the supplied actual bound
and pointwise stabilizer. Every internal name is quantified. -/
def LocalName (v : Fin 7 → M.Carrier .set) (G F B H nu : M.Carrier .set) : Prop :=
  (ForcingHS.HS ForcingProductFamily.actionFormula v G (v 6) F nu ∧
    ForcingPowerName.Subset nu B) ∧ Supported v H nu

def localName {k : Nat} (rho : Fin 7 → Fin k) (G F B H nu : Fin k) : Formula k :=
  (ForcingPowerName.candidate rho G F B nu).conj (ForcingEquivariantMix.fixedAll rho H nu)

theorem localName_semantics {k : Nat} (env : Fin k → M.Carrier .set)
    (rho : Fin 7 → Fin k) (G F B H nu : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (localName rho G F B H nu) ↔
      LocalName (fun j => env (rho j)) (env G) (env F) (env B) (env H) (env nu) := by
  simp only [localName,LocalName,Formula.Realize,ForcingPowerName.candidate_semantics (M := M),
    ForcingSupportedNames.supported_semantics (M := M)]

def Carrier (v : Fin 7 → M.Carrier .set) (G F B H X : M.Carrier .set) : Prop :=
  ∀ nu, (Project.FirstOrderSemantics.reduct M).mem nu X ↔ LocalName v G F B H nu

def carrier {k : Nat} (rho : Fin 7 → Fin k) (G F B H X : Fin k) : Formula k :=
  .all ((Formula.mem (Fin.last k) X.castSucc).iff
    (localName (paramsUp rho) G.castSucc F.castSucc B.castSucc H.castSucc (Fin.last k)))

theorem carrier_semantics {k : Nat} (env : Fin k → M.Carrier .set)
    (rho : Fin 7 → Fin k) (G F B H X : Fin k) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (carrier rho G F B H X) ↔
      Carrier (fun j => env (rho j)) (env G) (env F) (env B) (env H) (env X) := by
  simp only [carrier,Carrier,Source.Formula.iff,Formula.Realize,localName_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h x => ⟨(h x).1,(h x).2⟩,fun h x => ⟨(h x).mp,(h x).mpr⟩⟩

theorem exists_carrier (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin 7 → M.Carrier .set) (G F B H : M.Carrier .set) :
    ∃ X, Carrier v G F B H X := by
  obtain ⟨C,hC⟩ := ForcingPowerName.exists_candidates hM v G F B
  let env : Fin 8 → M.Carrier .set := Fin.lastCases H v
  let rho : Fin 7 → Fin 8 := Fin.castSucc
  let query := ForcingEquivariantMix.fixedAll (paramsUp rho) (Fin.last 7).castSucc (Fin.last 8)
  have hq : ∀ nu, Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
      (Fin.lastCases nu env) query ↔ Supported v H nu := by
    intro nu
    simpa only [query,env,rho,paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc] using
      ForcingSupportedNames.supported_semantics (M := M) (Fin.lastCases nu env)
        (paramsUp rho) (Fin.last 7).castSucc (Fin.last 8)
  have hsep := (GodelDefOutput.separation_semantics (Project.FirstOrderSemantics.reduct M).mem query).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation query).semantically_entails M hM))
  obtain ⟨X,hX⟩ := hsep env C
  exact ⟨X,fun nu => (hX nu).trans (and_congr (hC nu) (hq nu))⟩

theorem unique (hM : FirstOrder.Theory.Models M nativeZF)
    {v : Fin 7 → M.Carrier .set} {G F B H X Y : M.Carrier .set}
    (hX : Carrier v G F B H X) (hY : Carrier v G F B H Y) : X = Y :=
  (ModelTransfer.extensionality hM).eq_of_same_members X Y (fun nu => (hX nu).trans (hY nu).symm)

/-- Source restrict_name: the same raw name belongs to the target carrier. -/
theorem restrict_name {v : Fin 7 → M.Carrier .set} {G F B J K HJ HK X Y : M.Carrier .set}
    (hJ : Fixing G J HJ) (hK : Fixing G K HK) (hJK : ForcingPowerName.Subset J K)
    (hX : Carrier v G F B HJ X) (hY : Carrier v G F B HK Y) :
    ForcingPowerName.Subset X Y := by
  intro nu hn
  obtain ⟨hc,hs⟩ := (hX nu).mp hn
  exact (hY nu).mpr ⟨hc,ForcingSupportedNames.supported_mono hJ hK hJK hs⟩

end PPAC.Migration.ForcingLocalNames
