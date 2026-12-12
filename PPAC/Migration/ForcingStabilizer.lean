/- Literal stabilizers for pinned ForcingNames.ConditionAction.Name.Symmetric.
A represents the source action family g -> a condition permutation graph.
No symmetric-name or forcing conclusion is supplied as an input predicate. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ForcingConditionAction

namespace PPAC.Migration.ForcingStabilizer
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open Source.SetLanguage (args2)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingMapConditions (MapRel Mapped)
open ReplacementPredicates (paramsUp)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

/-- Reuse the actual name action of the condition graph, with two local parameters. -/
def action {m : Nat} (P r sigma out : Fin m) : Formula m :=
  ForcingMapConditions.mapping (ForcingConditionAction.actFormula (0 : Fin 2) 1) (args2 P r) sigma out

def Action (P r sigma out : M.Carrier .set) : Prop :=
  Mapped (ForcingConditionAction.actFormula (0 : Fin 2) 1) (args2 P r) sigma out

source_readback action_semantics {m : Nat} (env : Fin m → M.Carrier .set) (P r sigma out : Fin m)
    action as_relation Action in_model M at_env env on [P, r, sigma, out] := by
  have he : (fun i => env (args2 P r i)) = args2 (env P) (env r) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun z => Fin.elim0 z) j
      rfl
  simpa only [action,Action,he] using
    ForcingMapConditions.mapping_semantics (M := M) env (ForcingConditionAction.actFormula (0 : Fin 2) 1)
      (args2 P r) sigma out

def fixed {k m : Nat} (A : Formula (k+2)) (rho : Fin k → Fin m) (P sigma g : Fin m) : Formula m :=
  .ex ((ReplacementPredicates.rel A (paramsUp rho) g.castSucc (Fin.last m)).conj
    (action P.castSucc (Fin.last m) sigma.castSucc sigma.castSucc))

def Fixed {k : Nat} (A : Formula (k+2)) (params : Fin k → M.Carrier .set)
    (P sigma g : M.Carrier .set) : Prop :=
  ∃ r, MapRel A params g r ∧ Action P r sigma sigma

source_readback fixed_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (A : Formula (k+2)) (rho : Fin k → Fin m) (P sigma g : Fin m)
    fixed as_relation Fixed in_model M at_env env on [A, rho, P, sigma, g] := by
  simp only [fixed,Fixed,Formula.Realize,ForcingMapConditions.rel_semantics (M := M),
    action_semantics (M := M),paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

/-- A stabilizer contains exactly the group codes whose literal name action fixes sigma. -/
def stabilizer {k m : Nat} (A : Formula (k+2)) (rho : Fin k → Fin m)
    (G P sigma S : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) S.castSucc).iff ((Formula.mem (Fin.last m) G.castSucc).conj
    (fixed A (paramsUp rho) P.castSucc sigma.castSucc (Fin.last m))))

def Stabilizer {k : Nat} (A : Formula (k+2)) (params : Fin k → M.Carrier .set)
    (G P sigma S : M.Carrier .set) : Prop :=
  ∀ g, (Definitional.Project.FirstOrderSemantics.reduct M).mem g S ↔
    (Definitional.Project.FirstOrderSemantics.reduct M).mem g G ∧ Fixed A params P sigma g

source_readback stabilizer_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (A : Formula (k+2)) (rho : Fin k → Fin m) (G P sigma S : Fin m)
    stabilizer as_relation Stabilizer in_model M at_env env on [A, rho, G, P, sigma, S] := by
  simp only [stabilizer,Stabilizer,Source.Formula.iff,Formula.Realize,fixed_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h g => ⟨(h g).1,(h g).2⟩,fun h g => ⟨(h g).mp,(h g).mpr⟩⟩

family_theorem exists_stabilizer ⟪binaryRelationModelAssignment [n => k, R => A]⟫ (G P sigma : M.Carrier .set) :
    ∃ S, Stabilizer A params G P sigma S := by
  let E := (Definitional.Project.FirstOrderSemantics.reduct M).mem
  let inputs : Fin (k+2) → M.Carrier .set := Fin.lastCases sigma (Fin.lastCases P params)
  let query := fixed A (fun i => i.castSucc.castSucc.castSucc)
    (Fin.last k).castSucc.castSucc (Fin.last (k+1)).castSucc (Fin.last (k+2))
  have sep := (GodelDefOutput.separation_semantics E query).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation query).semantically_entails M hM))
  obtain ⟨S,hS⟩ := sep inputs G
  refine ⟨S,fun g => (hS g).trans (and_congr Iff.rfl ?_)⟩
  simpa only [query,inputs,E,Fin.lastCases_last,Fin.lastCases_castSucc] using
    fixed_semantics (M := M) (Fin.lastCases g inputs) A (fun i => i.castSucc.castSucc.castSucc)
      (Fin.last k).castSucc.castSucc (Fin.last (k+1)).castSucc (Fin.last (k+2))

family_theorem unique ⟪binaryMapModelAssignment [n => k, f => A]⟫ {G P sigma S T : M.Carrier .set}
    (hS : Stabilizer A params G P sigma S) (hT : Stabilizer A params G P sigma T) : S = T := by
  apply (ModelTransfer.extensionality hM).eq_of_same_members
  exact fun g => (hS g).trans (hT g).symm

def symmetric {k m : Nat} (A : Formula (k+2)) (rho : Fin k → Fin m)
    (G P F sigma : Fin m) : Formula m :=
  .ex ((stabilizer A (paramsUp rho) G.castSucc P.castSucc sigma.castSucc (Fin.last m)).conj
    (.mem (Fin.last m) F.castSucc))

def Symmetric {k : Nat} (A : Formula (k+2)) (params : Fin k → M.Carrier .set)
    (G P F sigma : M.Carrier .set) : Prop :=
  ∃ S, Stabilizer A params G P sigma S ∧ (Definitional.Project.FirstOrderSemantics.reduct M).mem S F

source_readback symmetric_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (A : Formula (k+2)) (rho : Fin k → Fin m) (G P F sigma : Fin m)
    symmetric as_relation Symmetric in_model M at_env env on [A, rho, G, P, F, sigma] := by
  simp only [symmetric,Symmetric,Formula.Realize,stabilizer_semantics (M := M),paramsUp,
    Fin.lastCases_last,Fin.lastCases_castSucc]
  rfl

family_theorem empty_symmetric ⟪binaryRelationModelAssignment [n => k, R => A]⟫ (G P F empty : M.Carrier .set)
    (hAction : ∀ g, (Definitional.Project.FirstOrderSemantics.reduct M).mem g G →
      ∃ r, MapRel A params g r ∧ ForcingConditionGraphs.Endomap P r)
    (htop : (Definitional.Project.FirstOrderSemantics.reduct M).mem G F)
    (hEmpty : ∀ z, ¬ (Definitional.Project.FirstOrderSemantics.reduct M).mem z empty) :
    Symmetric A params G P F empty := by
  refine ⟨G,?_,htop⟩
  intro g
  constructor
  · intro hg
    obtain ⟨r,hgr,hr⟩ := hAction g hg
    exact ⟨hg,r,hgr,ForcingMapConditions.empty_mapping hM
      (ForcingConditionAction.act_function (args2 P r) (0 : Fin 2) 1 hr) empty hEmpty⟩
  · exact fun h => h.1

end PPAC.Migration.ForcingStabilizer
