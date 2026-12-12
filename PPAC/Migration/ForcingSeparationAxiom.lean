/- Pinned SymmetricNames.mem_separate/forces_separation.
Reuse the literal collected HS name and source regular-forcing arguments. -/
import PPAC.Migration.ForcingSeparation

namespace PPAC.Migration.ForcingSeparationAxiom
ppac_model M in_universe u qualified_project source_formulas
open ForcingMapConditions (MapRel)
open ForcingAtomicRelations (Forces)
open ForcingAtomicBasic (PreorderOn)
open ForcingFormula (Force)
open ForcingSeparation (Separated)
open ForcingProductFamily (Presentation actionFormula)
open ForcingProductSymmetry (orderFormula)
open ForcingPairUnion (domain domain_semantics)
open ForcingClassEvaluation (Predicate)
set_option maxRecDepth 8192

theorem snoc_congr (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {R : Formula (k+2)} {H : Formula (k+1)} {env : Fin k → M.Carrier .set}
    {P p x y : M.Carrier .set} (hpre : PreorderOn R env P)
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P)
    (he : Forces true R env P x y p) (v : Fin n → M.Carrier .set) (phi : Formula (n+1)) :
    Force R H env (Fin.lastCases x v) P p phi ↔ Force R H env (Fin.lastCases y v) P p phi := by
  apply ForcingFormula.tuple_congr hM hpre phi _ _ p hp
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [Fin.lastCases_last] using he
  · simpa only [Fin.lastCases_castSucc] using ForcingAtomicBasic.eq_refl hM hpre (v i) p hp

/-- Membership in a name filtered by a local test. The test may be specified
only on the names reachable by an edge of the original name. -/
theorem mem_filtered (hM : FirstOrder.Theory.Models M nativeZF) {k : Nat}
    {R : Formula (k+2)} {env : Fin k → M.Carrier .set} {P X name nu p : M.Carrier .set}
    {test : M.Carrier .set → M.Carrier .set → Prop} {admissible : M.Carrier .set → Prop}
    (hpre : PreorderOn R env P) (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P)
    (hName : ∀ x a, PureKuratowski.PairMember M x a name ↔ (∃ d, PureKuratowski.PairMember M x d X) ∧
      (Definitional.Project.FirstOrderSemantics.reduct M).mem a P ∧ Forces false R env P x X a ∧ test a x)
    (hChild : ∀ x d, PureKuratowski.PairMember M x d X → admissible x) (hNu : admissible nu)
    (hMono : ∀ a b x, (Definitional.Project.FirstOrderSemantics.reduct M).mem a P →
      (Definitional.Project.FirstOrderSemantics.reduct M).mem b P → MapRel R env b a → admissible x → test a x → test b x)
    (hCongr : ∀ a x y, admissible x → admissible y → Forces true R env P x y a → (test a x ↔ test a y))
    (hRegular : ForcingAtomicBasic.DenseBelow R env P p (fun r => test r nu) → test p nu) :
    Forces false R env P nu name p ↔ Forces false R env P nu X p ∧ test p nu := by
  constructor
  · intro h
    have hd : ∀ q, (Definitional.Project.FirstOrderSemantics.reduct M).mem q P → MapRel R env q p →
        ∃ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r P ∧ MapRel R env r q ∧
          Forces false R env P nu X r ∧ test r nu := by
      intro q hq hqp
      obtain ⟨r,child,c,hr,hrq,hc,he,hrc,heq⟩ := ((ForcingAtomicRelations.mem_iff hM R env P nu name p).mp h).2 q hq hqp
      obtain ⟨⟨d,heX⟩,_,hm,hRel⟩ := (hName child c).mp he
      exact ⟨r,hr,hrq,(ForcingAtomicLaws.mem_congr_left hM hpre heq).mpr
        (ForcingAtomicBasic.mem_mono hM hpre hr hrc hm),
        (hCongr r nu child hNu (hChild child d heX) heq).mpr (hMono c r child hc hr hrc (hChild child d heX) hRel)⟩
    exact ⟨ForcingAtomicBasic.mem_of_dense hM hpre hp (ForcingAtomicBasic.DenseBelow.map hd (fun _ _ h => h.1)),
      hRegular (ForcingAtomicBasic.DenseBelow.map hd (fun _ _ h => h.2))⟩
  · rintro ⟨hm,hRel⟩
    apply (ForcingAtomicRelations.mem_iff hM R env P nu name p).mpr
    refine ⟨hp,?_⟩
    intro q hq hqp
    obtain ⟨r,child,c,hr,hrq,hc,he,hrc,heq⟩ := ((ForcingAtomicRelations.mem_iff hM R env P nu X p).mp hm).2 q hq hqp
    have hMem := ForcingAtomicBasic.mem_of_edge_eq hM hpre hc hrc he (ForcingAtomicBasic.eq_refl hM hpre child r hr)
    have hRel' := (hCongr r nu child hNu (hChild child c he) heq).mp
      (hMono p r nu hp hr (hpre.2 r q p hr hq hp hrq hqp) hNu hRel)
    exact ⟨r,child,r,hr,hrq,hr,(hName child r).mpr ⟨⟨c,he⟩,hr,hMem,hRel'⟩,hpre.1 r hr,heq⟩

theorem mem_separate (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    {R : Formula (k+2)} {H : Formula (k+1)} {env : Fin k → M.Carrier .set}
    {v : Fin n → M.Carrier .set} {P sigma name nu p : M.Carrier .set} {phi : Formula (n+1)}
    (hpre : PreorderOn R env P) (hn : Separated R H env v P sigma name phi)
    (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P) :
    Forces false R env P nu name p ↔
      Forces false R env P nu sigma p ∧ Force R H env (Fin.lastCases nu v) P p phi := by
  let assignment (x : M.Carrier .set) : Fin (n+1) → M.Carrier .set := Fin.lastCases x v
  refine mem_filtered (X := sigma) (name := name) (nu := nu) (p := p) (admissible := fun _ => True)
    (test := fun r x => Force R H env (assignment x) P r phi) hM hpre hp
    (fun x a => hn x a) (fun _ _ _ => trivial) trivial ?_ ?_ ?_
  · intro a b x ha hb hba _ h
    exact ForcingFormula.mono (H := H) hM hpre phi (assignment x) ha hb hba h
  · intro a x y _ _ he
    exact snoc_congr (H := H) hM hpre (ForcingAtomicBasic.condition hM he) he v phi
  · intro dense
    exact ForcingFormula.of_dense (H := H) hM hpre phi (assignment nu) hp dense

/-- Instantiate the constructed name at arbitrary internal parameter values;
Fin.addCases merely supplies slots for the existing pure object formula. -/
family_theorem exists_at_values (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) ⟪indexedGraphPresentation [f => G, d => F, e => mul, m => k, p => sigma, hpres => hp]⟫
    ⟪actionAndFilter⟫
    (hs : ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) sigma)
    (v : Fin n → M.Carrier .set)
    (hv : ∀ j, ForcingHS.HS actionFormula (fun l => env (rho l)) (env G) (env (rho 6)) (env F) (v j))
    (phi : Formula (n+1)) :
    ∃ name, ForcingHS.HS actionFormula (fun j => env (rho j)) (env G) (env (rho 6)) (env F) name ∧
      Separated (orderFormula (rho 0) mul) (domain rho G F) env v (env (rho 6)) sigma name phi := by
  let ext : Fin (k+(n+1)) → M.Carrier .set := Fin.addCases env (Fin.lastCases sigma v)
  let up : Fin k → Fin (k+(n+1)) := Fin.castAdd (n+1)
  let ra := fun j => up (rho j)
  let vv : Fin n → Fin (k+(n+1)) := fun j => Fin.natAdd k j.castSucc
  let ss := Fin.natAdd k (Fin.last n)
  let R := orderFormula (rho 0) mul
  let H := domain rho G F
  let S := orderFormula (up (rho 0)) (up mul)
  let J := domain ra (up G) (up F)
  have hp' : Presentation (ext (ra 0)) I K B w (ext (ra 1)) (ext (ra 2))
      (ext (ra 3)) (ext (ra 4)) (ext (ra 5)) (ext (ra 6)) := by
    simpa only [ext,ra,up,Fin.addCases_left] using hp
  have hG' : ForcingLabelPermutations.Carrier I (ext (up G)) := by
    simpa only [ext,up,Fin.addCases_left] using hG
  have hF' : ForcingNormalFilter.Normal I (ext (up G)) (ext (up F)) := by
    simpa only [ext,up,Fin.addCases_left] using hF
  have hs' : ForcingHS.HS actionFormula (fun j => ext (ra j)) (ext (up G)) (ext (ra 6)) (ext (up F)) (ext ss) := by
    simpa only [ext,ra,up,ss,Fin.addCases_left,Fin.addCases_right,Fin.lastCases_last] using hs
  have hv' : ∀ j, ForcingHS.HS actionFormula (fun l => ext (ra l)) (ext (up G)) (ext (ra 6)) (ext (up F)) (ext (vv j)) := by
    intro j
    simpa only [ext,ra,up,vv,Fin.addCases_left,Fin.addCases_right,Fin.lastCases_castSucc] using hv j
  obtain ⟨f,name,hf,hn,hname⟩ := ForcingSeparation.exists_separate hM ext ra (up G) (up F) (up mul) ss hp' hG' hF' hs' vv hv' phi
  have hR : ∀ x y, MapRel R env x y ↔ MapRel S ext x y := by
    intro x y
    simp only [R,S,ForcingProductSymmetry.orderFormula_semantics,ext,up,Fin.addCases_left]
  have hH : ∀ x, Predicate H env x ↔ Predicate J ext x := by
    intro x
    simp only [H,J,domain_semantics,ext,ra,up,Fin.addCases_left]
  refine ⟨name,?_,?_⟩
  · simpa only [ext,ra,up,Fin.addCases_left] using hname
  · intro child p
    have he : PureKuratowski.PairMember M child p name ↔
        (∃ c, PureKuratowski.PairMember M child c sigma) ∧
        (Definitional.Project.FirstOrderSemantics.reduct M).mem p (env (rho 6)) ∧
        Forces false S ext (env (rho 6)) child sigma p ∧
        Force S J ext (Fin.lastCases child v) (env (rho 6)) p phi := by
      simpa only [ext,ra,up,vv,ss,Fin.addCases_left,Fin.addCases_right,Fin.lastCases_last,Fin.lastCases_castSucc]
        using ForcingSeparation.edge_separate hM hf hn child p
    rw [← ForcingSeparation.atomic_congr hR false, ← ForcingSeparation.force_congr hR hH phi] at he
    exact he

/-- Source forceFormula_close, with all parameters ranging over the actual H. -/
family_theorem force_close ⟪basicForcePreorder [params => env]⟫ (hp : (Definitional.Project.FirstOrderSemantics.reduct M).mem p P)
    (phi : Formula n) : Force R H env Fin.elim0 P p phi.close ↔
      ∀ v, (∀ j, Predicate H env (v j)) → Force R H env v P p phi := by
  induction n with
  | zero =>
    constructor
    · intro h v _
      have he : (Fin.elim0 : Fin 0 → M.Carrier .set) = v := funext (fun i => Fin.elim0 i)
      exact he ▸ h
    · intro h
      exact h Fin.elim0 (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [Source.Formula.close, ih]
    constructor
    · intro h v hv
      have hf := (ForcingFormula.force_all hM hpre hp _ _).mp
        (h (fun j => v j.castSucc) (fun j => hv j.castSucc)) (v (Fin.last n)) (hv (Fin.last n))
      have he : (Fin.lastCases (v (Fin.last n)) (fun j => v j.castSucc)) = v := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp only [Fin.lastCases_last,Fin.lastCases_castSucc]
      exact he ▸ hf
    · intro h v hv
      apply (ForcingFormula.force_all hM hpre hp _ _).mpr
      intro x hx
      apply h (Fin.lastCases x v)
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [Fin.lastCases_last] using hx
      · simpa only [Fin.lastCases_castSucc] using hv i

family_theorem forces_separation (hM : FirstOrder.Theory.Models M nativeZF) {k n : Nat}
    (env : Fin k → M.Carrier .set) (rho : Fin 7 → Fin k) ⟪indexedGraphPresentation [f => G, d => F, e => mul, m => k, hpres => hp]⟫
    ⟪actionAndFilter⟫
    (hpre : PreorderOn (orderFormula (rho 0) mul) env (env (rho 6)))
    (hcond : (Definitional.Project.FirstOrderSemantics.reduct M).mem p (env (rho 6)))
    (phi : Formula (n+1)) :
    Force (orderFormula (rho 0) mul) (domain rho G F) env Fin.elim0 (env (rho 6)) p
      (Source.SetLanguage.separation phi) := by
  let R := orderFormula (rho 0) mul
  let H := domain rho G F
  let P := env (rho 6)
  unfold Source.SetLanguage.separation
  apply (force_close hM hpre hcond _).mpr
  intro v hv
  apply (ForcingFormula.force_all hM hpre hcond _ _).mpr
  intro sigma hs
  obtain ⟨name,hname,hn⟩ := exists_at_values hM env rho G F mul hp hG hF
    ((domain_semantics env rho G F sigma).mp hs) v
    (fun j => (domain_semantics env rho G F (v j)).mp (hv j)) phi
  apply (ForcingFormula.force_ex R H env _ P p _).mpr
  intro q hq _
  refine ⟨q,hq,hpre.1 q hq,name,(domain_semantics env rho G F name).mpr hname,?_⟩
  apply (ForcingFormula.force_all hM hpre hq _ _).mpr
  intro nu _
  let vv : Fin (n+3) → M.Carrier .set := Fin.lastCases nu (Fin.lastCases name (Fin.lastCases sigma v))
  let ren : Fin (n+1) → Fin (n+3) := Fin.lastCases (Fin.last (n+2)) (fun i => i.castSucc.castSucc.castSucc)
  have hvec : (fun i => vv (ren i)) = Fin.lastCases nu v := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [vv,ren,Fin.lastCases_last,Fin.lastCases_castSucc]
  have hrn : ∀ r, (Definitional.Project.FirstOrderSemantics.reduct M).mem r P →
      (Force R H env vv P r (phi.rename ren) ↔ Force R H env (Fin.lastCases nu v) P r phi) := by
    intro r hr
    rw [ForcingSound.rename hM hpre phi ren vv r hr,hvec]
  simp only [Source.Formula.iff,ForcingFormula.force_conj,ForcingFormula.force_imp hM hpre hq,
    ForcingFormula.force_mem,Fin.lastCases_last,Fin.lastCases_castSucc]
  constructor
  · intro r hr _ hm
    have hh := (mem_separate hM hpre hn hr).mp hm
    exact ⟨hh.1,(hrn r hr).mpr hh.2⟩
  · intro r hr _ hh
    exact (mem_separate hM hpre hn hr).mpr ⟨hh.1,(hrn r hr).mp hh.2⟩

end PPAC.Migration.ForcingSeparationAxiom
