import PPAC.Migration.HenkinGround

namespace PPAC.Migration.HenkinExistentialTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinTrajectory HenkinAtoms HenkinCongruence HenkinRelations HenkinAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Inst (w z B a t U W : (V).Domain) := Source.Formula.Realize (V).mem (w ::: z ::: B ::: a ::: t ::: U ::: W ::: Fin.elim0)
  (SyntaxTopFormulaSyntax.instantiated 0 1 2 3 4 5 6)

theorem inst_at {n} (v : Fin n → (V).Domain) (w z B a t U W : Fin n) :
    Source.Formula.Realize (V).mem v (SyntaxTopFormulaSyntax.instantiated w z B a t U W) ↔
      Inst (M := M) (v w) (v z) (v B) (v a) (v t) (v U) (v W) := by
  let r : Fin 7 → Fin n := w ::: z ::: B ::: a ::: t ::: U ::: W ::: Fin.elim0
  have e := SyntaxTopFormulaSyntax.instantiated_rename (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = SyntaxTopFormulaSyntax.instantiated w z B a t U W at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Inst,map_cons,map_nil]

include hM
theorem provable {w z F H P T X E R b n} (d : Data hM w z F H P T X E R) (reach : Reached hM H b)
    (tn : HenkinRebase.Typed (M := M) w z b n) (proof : Proven (M := M) w z b n) : (V).PairMember I b n T := by
  obtain ⟨i,s,tick,D,is,ls⟩ := reach
  obtain ⟨_,_,_,_,ls',st⟩ := (d.carrier s).mp (d.path.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  obtain ⟨bw,nw⟩ := HenkinRebase.natural_fields hM tn
  exact (d.theory b n).mpr ⟨bw,nw,i,s,is,tick,b,D,n,ls,HenkinRebase.rebase_start hM d.omega tn,
    HenkinEquality.lift_proof hM d.omega d.zero st.1 tn proof⟩

theorem introduce {w z F H P T X E R b a t U W n} (d : Data hM w z F H P T X E R) (reach : Reached hM H b)
    (head : HenkinExistential.Head (M := M) w U n) (tn : HenkinRebase.Typed (M := M) w z b n)
    (inst : Inst (M := M) w z b a t U W) (hit : (V).PairMember I b W T) : (V).PairMember I b n T := by
  let v : Fin 8 → (V).Domain := w ::: z ::: b ::: a ::: t ::: U ::: W ::: n ::: Fin.elim0
  have tw := (HenkinRebase.typed_at v 0 1 2 6).mp (SourceInterpretation.read v
    (SyntaxTopFormulaTyping.instantiate_target_type 0 1 2 3 4 5 6
      (Source.Derives.hyp (Γ := SourceInterpretation.valuation (V).mem v) ((inst_at v 0 1 2 3 4 5 6).mpr inst))))
  obtain ⟨i,hi,ti⟩ := HenkinEquality.arrow hM d.omega tw tn
  let e := i ::: v
  have zf := SourceInterpretation.zf hM e
  have law := InternalProofTemplates.existential_introduction_axiom zf (OriginalAxiomCodeTest.test false) 1 2 3 4 6 5 7 8 0
    (.hyp ((ConstructibleParameters.omega_at _ e 1).mpr d.omega)) (.hyp d.zero)
    (.hyp ((inst_at e 1 2 3 4 5 6 7).mpr inst)) (.hyp ((HenkinExistential.head_at e 1 6 8).mpr head))
    (.hyp ((HenkinBinary.head_at e 2 1 7 8 0).mpr hi))
  exact HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory tw tn ti hi hit
    (provable hM d reach ti ((proven_at e 1 2 3 0).mp (SourceInterpretation.read e law)))

/-- The limit theory accepts an arbitrary internal existential exactly when
one of its actual names realizes an opened matrix at a reached scope. -/
theorem iff_named {w z F H P T X E R b a x n} (d : Data hM w z F H P T X E R) (qf : QuotedFalse (M := M) w F)
    (reach : Reached hM H b) (su : (V).SuccessorOf a z) (tx : HenkinRebase.Typed (M := M) w a b x)
    (tn : HenkinRebase.Typed (M := M) w z b n) (head : HenkinExistential.Head (M := M) w x n) :
    (V).PairMember I b n T ↔ ∃ c B t U W, (V).mem c X ∧ Reached hM H B ∧ NameTerm (M := M) w c B t ∧
      HenkinRebase.Rebased hM w a b x B U ∧ Inst (M := M) w z B a t U W ∧ (V).PairMember I B W T := by
  constructor
  · intro hit
    obtain ⟨j,s,tick,D,js,ls⟩ := reach
    obtain ⟨c,B,Y,a',t,U,W,hc,sB,ry,op,hw⟩ := HenkinNames.named_witness hM d.omega d.zero su qf
      d.carrier d.path d.adjacent d.theory d.names js ls tx tn head hit
    let v : Fin 9 → (V).Domain := w ::: z ::: c ::: a' ::: B ::: t ::: Y ::: U ::: W ::: Fin.elim0
    have sa := (HenkinRebase.succ_at hM v 3 1).mp op.2.2.1
    have ea : a = a' := (ModelTransfer.extensionality hM).eq_of_same_members a a' (fun i => (su i).trans (sa i).symm)
    have cv := ((d.names c).mp hc).1
    obtain ⟨i,s',tick',B',D',is',ls',sB'⟩ := ((d.names c).mp hc).2
    obtain rfl := (ModelTransfer.extensionality hM).eq_of_same_members B B' (fun i => (sB i).trans (sB' i).symm)
    have nt : NameTerm (M := M) w c B t := ⟨z,HenkinIndex.at_birth hM d.omega d.zero cv sB,(var_at v 0 1 5).mp op.2.2.2.1⟩
    have shift := (HenkinRebase.shift_at v 0 3 2 6 4 7).mp op.2.2.2.2.1
    obtain ⟨V',rv,sv⟩ := HenkinRebase.rebase_next hM d.omega ry sB
    have shift' : HenkinRebase.Shift (M := M) w a c Y B U := ea.symm ▸ shift
    obtain rfl := HenkinRebase.shift_unique hM d.omega shift' sv
    exact ⟨c,B,t,U,W,hc,⟨i,s',tick',D',is',ls'⟩,nt,rv,ea.symm ▸ (inst_at v 0 1 4 3 5 7 8).mp op.2.2.2.2.2,hw⟩
  · rintro ⟨c,B,t,U,W,_,reachB,_,rU,ins,hit⟩
    have bw := (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM rU)).1
    obtain ⟨N,rN⟩ := HenkinRebase.rebase_exists hM d.omega tn bw (HenkinRebase.origin_le hM d.omega rU)
    obtain ⟨U',rU',hU⟩ := HenkinQuantifier.rebase_head hM d.omega su tx tn head rN
    obtain rfl := HenkinRebase.rebase_unique hM d.omega rU rU'
    exact (HenkinAtomicTruth.rebase_iff hM d qf reach reachB rN).mpr (introduce hM d reachB hU
      (HenkinRebase.rebased_typed hM rN) ins hit)

end PPAC.Migration.HenkinExistentialTruth
