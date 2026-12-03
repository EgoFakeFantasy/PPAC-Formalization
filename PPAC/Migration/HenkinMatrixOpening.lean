import PPAC.Migration.HenkinMixedHeads

namespace PPAC.Migration.HenkinMatrixOpening
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinFormulaShape HenkinOpeningFrame HenkinOpeningTerms
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

include hM
theorem opened {w F m depth param a b R S c k ctx σ p n q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (cw : (V).mem c w)
    (shape : Shape (M := M) w F (ctx := ctx) σ p a b n)
    (nt : NameTerm (M := M) w c b param) (nd : Num (M := M) k depth)
    (fr : Frame (M := M) w m depth param a b depth b R S) (mix : Mixed (M := M) w R S a b depth b n q) :
    Shape (M := M) w F (fun i => openSlot k c (σ i)) p depth b q := by
  induction shape generalizing depth k R S q with
  | falsum _ =>
    obtain rfl := HenkinMixedHeads.falsum hM ow qf mix
    exact .falsum (HenkinMixedHeads.typed mix)
  | atom member l r left right head _ =>
    obtain ⟨X,Y,hq,mx,my⟩ := HenkinMixedHeads.atom hM ow head mix
    obtain ⟨X',sx,hX⟩ := open_term hM ow fr nd cw nt left
    obtain ⟨Y',sy,hY⟩ := open_term hM ow fr nd cw nt right
    obtain rfl := HenkinMixedHeads.term_unique hM ow mx sx
    obtain rfl := HenkinMixedHeads.term_unique hM ow my sy
    apply Shape.atom member l r _ _ hq (HenkinMixedHeads.typed mix)
    · simpa only [slotOf_map] using hX
    · simpa only [slotOf_map] using hY
  | imp left right head _ ihl ihr =>
    obtain ⟨X,Y,hq,mx,my⟩ := HenkinMixedHeads.binary hM ow head mix
    exact .imp (ihl nt nd fr mx) (ihr nt nd fr my) hq (HenkinMixedHeads.typed mix)
  | ex sa _ body head _ ih =>
    let v : Fin 2 → (V).Domain := w ::: depth ::: Fin.elim0
    have dw := SourceInterpretation.read v (SyntaxNumerals.range (SourceInterpretation.zf hM v) k 0 1
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((num_at v k 1).mpr nd)))
    obtain ⟨D,su,Dw⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.2 depth dw
    let e : Fin 2 → (V).Domain := depth ::: D ::: Fin.elim0
    have ns := (num_at e (k+1) 1).mp (SourceInterpretation.read e (SyntaxNumeralSyntax.intro_succ
      (Γ := SourceInterpretation.valuation (V).mem e) k 1 0 (.hyp ((num_at e k 0).mpr nd)) (.hyp ((HenkinRebase.succ_at hM e 1 0).mpr su))))
    change Num (M := M) (k+1) D at ns
    obtain ⟨K,H,hl,cf⟩ := under_binder hM ow fr sa su
    obtain ⟨X,hX,mx⟩ := HenkinMixedHeads.existential hM ow head mix hl
    apply Shape.ex su Dw _ hX (HenkinMixedHeads.typed mix)
    simpa only [under_push] using ih nt ns cf mx

/-- Actual top instantiation of a rebased matrix assigns the chosen name to
the active slot under all nested quantifiers in the standard formula. -/
theorem at_name {w F z param a b c ctx σ p n q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (cw : (V).mem c w) (nt : NameTerm (M := M) w c b param)
    (shape : Shape (M := M) w F (ctx := ctx) σ p a b n) (inst : HenkinExistentialTruth.Inst (M := M) w z b a param n q) :
    Shape (M := M) w F (fun i => openSlot 0 c (σ i)) p z b q := by
  obtain ⟨m,R,S,frame,mix⟩ := root hM ow ez inst
  exact opened hM ow qf cw shape nt (show Num (M := M) 0 z from ez) frame mix

end PPAC.Migration.HenkinMatrixOpening
