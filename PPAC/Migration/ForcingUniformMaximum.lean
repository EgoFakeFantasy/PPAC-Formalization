/- Pinned UniformImages.uniform_maximum_dense:291-335. Reuse the existing
common-root preparation, localized_maximum, native Collection and donor
uniformization. Actual internal family, not an external choice function. -/
import PPAC.Migration.SmallCardinalBounds
import PPAC.Migration.ForcingActualOrdinalChoice

namespace PPAC.Migration.ForcingUniformMaximum
ppac_model M in_universe u
open Source (Formula)
open ForcingFormula (Force)
open ForcingMapConditions (MapRel)
open ForcingProductFamily (Presentation actionFormula mapRel_action)
open ForcingProductSymmetry (orderFormula orderFormula_semantics)
open ForcingPairUnion (domain domain_semantics)
open ForcingSupportSize (Injection Small)
open ForcingSupportedNames (Supported Range)
open ForcingSupportingRoot (Code)
open ForcingCohenConditions (Condition)
open ForcingConditionGraphs (FunctionOn)
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

/-- Only the finite SOURCE parameter context is extended. Family indices
will still range over an arbitrary INTERNAL set, never Fin n. -/
private def extend {α : Type u} {k : Nat} (env : Fin k → α) :
    (n : Nat) → (Fin n → α) → Fin (k+n) → α
  | 0, _ => env
  | n+1, v => Fin.lastCases (v (Fin.last n)) (extend env n (fun j => v j.castSucc))

private theorem extend_base {α : Type u} {k n : Nat} (env : Fin k → α) (v : Fin n → α) (j : Fin k) :
    extend env n v (Fin.castAdd n j) = env j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fin.lastCases (v (Fin.last n)) (extend env n (fun j => v j.castSucc)) (Fin.castAdd n j).castSucc = env j
    rw [Fin.lastCases_castSucc]
    exact ih _

private theorem extend_variable {α : Type u} {k n : Nat} (env : Fin k → α) (v : Fin n → α) (j : Fin n) :
    extend env n v (Fin.natAdd k j) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ (fun a => ?_) j
    · change Fin.lastCases (v (Fin.last n)) (extend env n (fun j => v j.castSucc)) (Fin.last (k+n)) = v (Fin.last n)
      rw [Fin.lastCases_last]
    · change Fin.lastCases (v (Fin.last n)) (extend env n (fun j => v j.castSucc)) (Fin.natAdd k a).castSucc = v a.castSucc
      rw [Fin.lastCases_castSucc]
      exact ih _ a

private def allParams {k : Nat} : (n : Nat) → Formula (k+n) → Formula k
  | 0, phi => phi
  | n+1, phi => allParams n (.all phi)

private theorem allParams_semantics {k n : Nat} (env : Fin k → M.Carrier .set) (phi : Formula (k+n)) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (allParams n phi) ↔
      ∀ v : Fin n → M.Carrier .set, Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (extend env n v) phi := by
  induction n with
  | zero => exact ⟨fun h _ => h,fun h => h Fin.elim0⟩
  | succ n ih =>
    rw [allParams,ih]
    change (∀ v x, Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
      (Fin.lastCases x (extend env n v)) phi) ↔ _
    constructor
    · intro h v
      exact h (fun j => v j.castSucc) (v (Fin.last n))
    · intro h v x
      simpa only [extend,Fin.lastCases_last,Fin.lastCases_castSucc] using h (Fin.lastCases x v)

private model_theorem pointwise ⟪modelWithDirectedChoice⟫ {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa unit mark H C incoming base I K B G F mul index : Fin k)
    (phi : Formula (n+1)) (v : Fin n → M.Carrier .set)
    (S start d p q Jp Hp Jq Hq zp zq : M.Carrier .set)
    ⟪omegaAndHartogsCardinal⟫
    ⟪markedOrdinalChoiceDiagram⟫
    (hPrepared : Prepared env rho I G F mul w mark S start d p q Jp Hp Jq Hq zp zq)
    (hv : ∀ j, Supported (fun i => env (rho i)) Hp (v j))
    (hf : Force (orderFormula (rho 0) mul) (domain rho G F) env v (env (rho 6)) zp (.ex phi)) :
    ∃ nu, ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) nu ∧
      Supported (fun j => env (rho j)) Hq nu ∧
      Force (orderFormula (rho 0) mul) (domain rho G F) env (Fin.lastCases nu v) (env (rho 6)) zq phi := by
  obtain ⟨hd,hp,hq,hSub,hJp,hHp,hJq,hHq,_hIncluded,hdq,hzp,hzq,_hzpW,_hzqW,_hzpStart,_hzqStart,_hGroup,_hHqF⟩ := hPrepared
  let roots : Fin (k+9) → M.Carrier .set := Fin.cases zq (Fin.cases zp (Fin.cases Hq (Fin.cases Jq
    (Fin.cases Hp (Fin.cases Jp (Fin.cases q (Fin.cases p (Fin.cases d env))))))))
  let other := extend roots n v
  let rootSlot (j : Fin 9) : Fin (k+9+n) := Fin.castAdd n (⟨j.val,by omega⟩ : Fin (k+9))
  let up (j : Fin k) : Fin (k+9+n) := Fin.castAdd n j.succ.succ.succ.succ.succ.succ.succ.succ.succ
  let ra : Fin 7 → Fin (k+9+n) := fun j => up (rho j)
  let slots : Fin n → Fin (k+9+n) := Fin.natAdd (k+9)
  have hb (j : Fin 9) : other (rootSlot j) = roots (⟨j.val,by omega⟩ : Fin (k+9)) := extend_base roots v _
  have he (j : Fin k) : other (up j) = env j := by
    change extend roots n v (Fin.castAdd n j.succ.succ.succ.succ.succ.succ.succ.succ.succ) = env j
    rw [extend_base]
    rfl
  have hr0 : other (rootSlot 0) = zq := by rw [hb]; rfl
  have hr1 : other (rootSlot 1) = zp := by rw [hb]; rfl
  have hr2 : other (rootSlot 2) = Hq := by rw [hb]; rfl
  have hr3 : other (rootSlot 3) = Jq := by rw [hb]; rfl
  have hr4 : other (rootSlot 4) = Hp := by rw [hb]; rfl
  have hr5 : other (rootSlot 5) = Jp := by rw [hb]; rfl
  have hr6 : other (rootSlot 6) = q := by rw [hb]; rfl
  have hr7 : other (rootSlot 7) = p := by rw [hb]; rfl
  have hr8 : other (rootSlot 8) = d := by rw [hb]; rfl
  have hvv (j : Fin n) : other (slots j) = v j := extend_variable roots v j
  have hR (a b : M.Carrier .set) : MapRel (orderFormula (rho 0) mul) env a b ↔
      MapRel (orderFormula (ra 0) (up mul)) other a b := by
    simp only [orderFormula_semantics,ra,he]
  have hH (a : M.Carrier .set) : ForcingClassEvaluation.Predicate (domain rho G F) env a ↔
      ForcingClassEvaluation.Predicate (domain ra (up G) (up F)) other a := by
    simp only [domain_semantics,ra,he]
  have hf' := (ForcingSeparation.force_congr hR hH (.ex phi) v (env (rho 6)) zp).mp hf
  obtain ⟨nu,out,hNuHS,hNuFix,hOut,hForce⟩ := ForcingLocalizedMaximum.localized_maximum hM hChoice other ra
    (up w) (up mu) (up history) (up kappa) (up unit) (up mark) (up H) (up C) (up incoming) (up base)
    (up I) (up K) (up B) (up G) (up F) (up mul) (up index) (rootSlot 7) (rootSlot 6) (rootSlot 8) (rootSlot 5) (rootSlot 4) (rootSlot 3) (rootSlot 2) (rootSlot 1)
    phi slots
    (by simpa only [he] using hw)
    (by simpa only [he] using hMu)
    (by simpa only [he] using hI)
    (by simpa only [ra,he] using hD)
    (by simpa only [ra,he] using hCard)
    (by simpa only [he] using hMergers)
    (by simpa only [ra,he] using hRow)
    (by simpa only [ra,he] using hm)
    (by simpa only [ra,he] using hPres)
    (by simpa only [he] using hG)
    (by simpa only [he] using hFilter)
    (by simpa only [ra,he] using hMark)
    (by simpa only [ra,he] using hProbes)
    (by simpa only [he] using hIndex)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hp)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hq)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hSub)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hJp)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hHp)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hJq)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hHq)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8,hvv] using hv)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hd)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hdq)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hzp)
    (by simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8,hvv] using hf')
  have hOut' : Code out d q := by
    simpa only [hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hOut
  obtain ⟨c,hc,hs⟩ := hOut'
  obtain ⟨c',hc',hs'⟩ := hzq
  have hcc := KuratowskiZF.code_unique hM hc' hc
  subst c'
  have heq : out = zq := ForcingWithTopCarrier.single_unique hM hs hs'
  rw [heq] at hForce
  refine ⟨nu,?_,?_,?_⟩
  · simpa only [ra,he] using hNuHS
  · simpa only [ra,he,hr0,hr1,hr2,hr3,hr4,hr5,hr6,hr7,hr8] using hNuFix
  · apply (ForcingSeparation.force_congr hR hH phi (Fin.lastCases nu v) (env (rho 6)) zq).mpr
    simpa only [ra,he,hvv] using hForce


/-- An internally definable parameter family. n is SOURCE formula arity;
i ranges over an arbitrary internal set in the actual family theorem. -/
def ParameterSpec {k n : Nat} (env : Fin k → M.Carrier .set) (Q : Formula (k+1+n))
    (i : M.Carrier .set) (v : Fin n → M.Carrier .set) : Prop :=
  Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (extend (Fin.lastCases i env) n v) Q

def Selected {k n : Nat} (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (G F mul : Fin k) (Hq zq : M.Carrier .set) (Q : Formula (k+1+n)) (phi : Formula (n+1)) (i nu : M.Carrier .set) : Prop :=
  ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) nu ∧
    Supported (fun j => env (rho j)) Hq nu ∧
      ∀ v, ParameterSpec env Q i v → Force (orderFormula (rho 0) mul) (domain rho G F) env
        (Fin.lastCases nu v) (env (rho 6)) zq phi

/-- The extra base context holds actual, newly constructed Hq/zq witnesses.
It changes no ground parameter, source formula or internal index family. -/
def selected {k m n : Nat} (base : Fin k → Fin m) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    (Hq zq : Fin m) (Q : Formula (k+1+n)) (phi : Formula (n+1)) : Formula (m+2) :=
  let b : Fin k → Fin (m+2+n) := fun j => Fin.castAdd n (base j).castSucc.castSucc
  let liftQ : Fin (k+1+n) → Fin (m+2+n) :=
    Fin.addCases (Fin.lastCases (Fin.castAdd n (Fin.last m).castSucc) b) (Fin.natAdd (m+2))
  let rr : Fin 7 → Fin (m+2) := fun j => (base (rho j)).castSucc.castSucc
  let nu := Fin.last (m+1)
  (ForcingHS.hs actionFormula rr (base G).castSucc.castSucc (base (rho 6)).castSucc.castSucc (base F).castSucc.castSucc nu).conj
    ((ForcingEquivariantMix.fixedAll rr Hq.castSucc.castSucc nu).conj
      (allParams n ((Q.rename liftQ).imp
        (ForcingFormula.formula (orderFormula (rho 0) mul) (domain rho G F) b
          (Fin.lastCases (Fin.castAdd n nu) (Fin.natAdd (m+2))) (b (rho 6)) (Fin.castAdd n zq.castSucc.castSucc) phi))))

theorem selected_semantics {k m n : Nat} (env : Fin m → M.Carrier .set) (base : Fin k → Fin m)
    (rho : Fin 7 → Fin k) (G F mul : Fin k) (Hq zq : Fin m) (Q : Formula (k+1+n))
    (phi : Formula (n+1)) (i nu : M.Carrier .set) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem (Fin.lastCases nu (Fin.lastCases i env))
      (selected base rho G F mul Hq zq Q phi) ↔
        Selected (fun j => env (base j)) rho G F mul (env Hq) (env zq) Q phi i nu := by
  have hQ (v : Fin n → M.Carrier .set) :
      (fun j => extend (Fin.lastCases nu (Fin.lastCases i env)) n v
        (Fin.addCases (Fin.lastCases (Fin.castAdd n (Fin.last m).castSucc)
          (fun j => Fin.castAdd n (base j).castSucc.castSucc)) (Fin.natAdd (m+2)) j)) =
        extend (Fin.lastCases i (fun j => env (base j))) n v := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · refine Fin.lastCases ?_ (fun b => ?_) a
      · simp only [Fin.addCases_left,Fin.lastCases_last,extend_base,Fin.lastCases_castSucc,Fin.lastCases_last]
      · simp only [Fin.addCases_left,Fin.lastCases_castSucc,extend_base]
    · simp only [Fin.addCases_right,extend_variable]
  have hTuple (v : Fin n → M.Carrier .set) :
      (fun j => extend (Fin.lastCases nu (Fin.lastCases i env)) n v
        (Fin.lastCases (Fin.castAdd n (Fin.last (m+1))) (Fin.natAdd (m+2)) j)) = Fin.lastCases nu v := by
    funext j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · simp only [Fin.lastCases_last,extend_base,Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc,extend_variable]
  simp only [selected,Selected,ParameterSpec,Formula.Realize,ForcingHS.hs_semantics (M := M),
    ForcingEquivariantMix.fixedAll_semantics,allParams_semantics,DefinableMinimaChoice.realize_rename,
    ForcingFormula.formula_semantics,Fin.lastCases_last,Fin.lastCases_castSucc]
  simp only [hQ,hTuple,extend_base,Fin.lastCases_castSucc]
  rfl

/-- Collection bounds the exact selected-name predicate; the ALREADY REUSED
bounded uniformization constructs one INTERNAL function graph on all of X. -/
model_theorem choose_family ⟪modelWithDirectedChoice⟫ {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) (G F mul : Fin k)
    (Hq zq X : M.Carrier .set) (Q : Formula (k+1+n)) (phi : Formula (n+1))
    (hEach : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i X → ∃ nu,
      Selected env rho G F mul Hq zq Q phi i nu) :
    ∃ f, FunctionOn X f ∧ ∀ i nu, PureKuratowski.PairMember M i nu f →
      Selected env rho G F mul Hq zq Q phi i nu := by
  let other : Fin (k+3) → M.Carrier .set := Fin.cases X (Fin.cases zq (Fin.cases Hq env))
  let base : Fin k → Fin (k+3) := fun j => j.succ.succ.succ
  let hqIndex : Fin (k+3) := (0 : Fin (k+1)).succ.succ
  let zqIndex : Fin (k+3) := (0 : Fin (k+2)).succ
  let reorder : Fin (k+3+2) → Fin (k+3+2) :=
    Fin.lastCases 0 (Fin.lastCases (Fin.succ (0 : Fin (k+3+1))) (fun j => j.succ.succ))
  let schema : Project.BinarySchema (k+3) := {
    body := ProjectSyntax.encode reorder (selected base rho G F mul hqIndex zqIndex Q phi)
    freeClosed := ProjectSyntax.freeClosed .. }
  let penv : Env (Project.FirstOrderSemantics.reduct M) (k+3) := ⟨other,fun _ => X⟩
  have he i nu : schema.denote penv i nu ↔ Selected env rho G F mul Hq zq Q phi i nu := by
    change Project.Formula.satisfies ((penv.push i).push nu)
      (ProjectSyntax.encode reorder (selected base rho G F mul hqIndex zqIndex Q phi)) ↔ _
    rw [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM)]
    have hEnv : (fun j => ((penv.push i).push nu).bound (reorder j)) = Fin.lastCases nu (Fin.lastCases i other) := by
      funext j
      refine Fin.lastCases ?_ (fun a => ?_) j
      · simp only [reorder,Fin.lastCases_last,SetTheory.Env.push,Fin.cases_zero]
      · refine Fin.lastCases ?_ (fun a => ?_) a
        · simp only [reorder,Fin.lastCases_castSucc,Fin.lastCases_last,SetTheory.Env.push,Fin.cases_succ,Fin.cases_zero]
        · simp only [reorder,Fin.lastCases_castSucc,SetTheory.Env.push,Fin.cases_succ,penv]
    rw [hEnv,selected_semantics]
    rfl
  obtain ⟨names,hNames⟩ := ZF.collection_exists_d (ModelTransfer.project_models_iff.mp hM) schema penv X
    (fun i hi => by obtain ⟨nu,hnu⟩ := hEach i hi; exact ⟨nu,(he i nu).mpr hnu⟩)
  obtain ⟨f,hf,hSelect⟩ := ExistingSmallUnion.uniformize_formula_l (KuratowskiZF.interpretation hM)
    (ConstructionDirectedCardinality.models_zfc hM hChoice) schema penv (X := X) (Y := names) hNames
  exact ⟨f,((ForcingSupportSize.native_mapsTo hM _ _ _).mpr hf).1,fun i nu h => (he i nu).mp (hSelect i nu h)⟩

/-- Exact source parameter-family inputs. Functionality is on the INTERNAL
index set; there is no host-selected parameter family or external wellorder. -/
def Inputs {k n : Nat} (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (G F mul : Fin k) (S start X : M.Carrier .set) (Q : Formula (k+1+n)) (phi : Formula (n+1)) : Prop :=
  (∀ i, (Project.FirstOrderSemantics.reduct M).mem i X → ∃ v, ParameterSpec env Q i v) ∧
  (∀ i, (Project.FirstOrderSemantics.reduct M).mem i X → ∀ v v', ParameterSpec env Q i v → ParameterSpec env Q i v' → v = v') ∧
  (∀ i, (Project.FirstOrderSemantics.reduct M).mem i X → ∀ v, ParameterSpec env Q i v →
    ∀ j, Supported (fun a => env (rho a)) S (v j)) ∧
  (∀ i, (Project.FirstOrderSemantics.reduct M).mem i X → ∀ v, ParameterSpec env Q i v →
    Force (orderFormula (rho 0) mul) (domain rho G F) env v (env (rho 6)) start (.ex phi))

def Result {k n : Nat} (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (I G F mul : Fin k) (start X : M.Carrier .set) (Q : Formula (k+1+n)) (phi : Formula (n+1)) : Prop :=
  ∃ out Hq f, (Project.FirstOrderSemantics.reduct M).mem out (env (rho 6)) ∧
    MapRel (orderFormula (rho 0) mul) env out start ∧ ForcingConjugationGraph.Subgroup (env I) (env G) Hq ∧
    (Project.FirstOrderSemantics.reduct M).mem Hq (env F) ∧ FunctionOn X f ∧
    ∀ i nu, PureKuratowski.PairMember M i nu f → Selected env rho G F mul Hq out Q phi i nu

model_theorem uniform_maximum_dense ⟪modelWithDirectedChoice⟫ {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k)
    (w mu history kappa unit mark H C incoming base I K B G F mul index : Fin k)
    (Q : Formula (k+1+n)) (phi : Formula (n+1)) (S start X : M.Carrier .set)
    ⟪omegaAndHartogsCardinal⟫
    ⟪markedOrdinalChoiceDiagram⟫
    (hSF : (Project.FirstOrderSemantics.reduct M).mem S (env F))
    (hStart : (Project.FirstOrderSemantics.reduct M).mem start (env (rho 6)))
    (hInputs : Inputs env rho G F mul S start X Q phi) : Result env rho I G F mul start X Q phi := by
  obtain ⟨d,p,q,Jp,Hp,Jq,Hq,zp,zq,hPrepared⟩ := prepare hM hChoice env rho w mu unit mark I K B G F mul
    hw hMu hI hD hCard hm hPres hG hFilter hMark hSF hStart
  have hPreparedCopy := hPrepared
  obtain ⟨_hd,_hp,_hq,_hSub,_hJp,_hHp,_hJq,_hHq,hIncluded,_hdq,_hzp,_hzq,hzpW,hzqW,hzpStart,hzqStart,hGroup,hHqF⟩ := hPrepared
  obtain ⟨hTotal,hUnique,hFixed,hForce⟩ := hInputs
  have hpre := ForcingProductPoset.preorder env (rho 0) mul (rho 6) hm
    hPres.2.2.2.2.1 hPres.2.2.2.1 hPres.2.2.2.2.2
  have hEach : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i X → ∃ nu,
      Selected env rho G F mul Hq zq Q phi i nu := by
    intro i hi
    obtain ⟨v,hSpec⟩ := hTotal i hi
    have hv : ∀ j, Supported (fun a => env (rho a)) Hp (v j) := by
      intro j pi hpi act hAct
      exact hFixed i hi v hSpec j pi (hIncluded pi hpi) act hAct
    have hInput := ForcingFormula.mono hM hpre (.ex phi) v hStart hzpW hzpStart (hForce i hi v hSpec)
    obtain ⟨nu,hHS,hSupport,hForced⟩ := pointwise hM hChoice env rho
      w mu history kappa unit mark H C incoming base I K B G F mul index phi v
      S start d p q Jp Hp Jq Hq zp zq hw hMu hI hD hCard hMergers hRow hm hPres hG hFilter hMark hProbes hIndex
      hPreparedCopy hv hInput
    refine ⟨nu,hHS,hSupport,?_⟩
    intro v' hSpec'
    have heq := hUnique i hi v v' hSpec hSpec'
    cases heq
    exact hForced
  obtain ⟨f,hf,hSelected⟩ := choose_family hM hChoice env rho G F mul Hq zq X Q phi hEach
  exact ⟨zq,Hq,f,hzqW,hzqStart,hGroup,hHqF,hf,hSelected⟩

end PPAC.Migration.ForcingUniformMaximum
