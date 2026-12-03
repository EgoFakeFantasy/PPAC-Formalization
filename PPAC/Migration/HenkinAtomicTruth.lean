import PPAC.Migration.HenkinQuotient

namespace PPAC.Migration.HenkinAtomicTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinTrajectory HenkinTheory HenkinAtoms HenkinCongruence HenkinRelations
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM
theorem falsum_typed {w z b F} (ow : ConstructibleParameters.omegaValue (V).mem w) (zw : (V).mem z w)
    (bw : (V).mem b w) (qf : QuotedFalse (M := M) w F) : HenkinRebase.Typed (M := M) w z b F := by
  let v : Fin 4 → (V).Domain := w ::: z ::: b ::: F ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have hf := OriginalQuotationNodeFields.tree_to_constructor zf 0 [] 0 3 Fin.elim0 omega (.eqRefl _)
    (.hyp ((HenkinTrajectory.quote_at v 0 3).mpr qf))
  exact (HenkinRebase.typed_at v 0 1 2 3).mp (SourceInterpretation.read v
    (.impE (.conjR (FormulaCodeKnownAtomic.nullary_iff zf false 0 1 2 3 omega hf)) (.hyp ⟨zw,bw⟩)))

/-- When two codes agree at every common later scope, a positive decision
for one cannot be refuted at the other's reached scope. -/
theorem transfer {w z F H P T X E R b c p q} (d : Data hM w z F H P T X E R)
    (qf : QuotedFalse (M := M) w F) (reach : Reached hM H c) (tq : HenkinRebase.Typed (M := M) w z c q)
    (same : ∀ B u v, HenkinRebase.Rebased hM w z b p B u → HenkinRebase.Rebased hM w z c q B v → u = v)
    (hit : (V).PairMember I b p T) : (V).PairMember I c q T := by
  obtain ⟨j,s,tick,D,js,ls⟩ := reach
  have tf := falsum_typed hM d.omega d.zero_mem (HenkinRebase.natural_fields hM tq).1 qf
  obtain ⟨n,neg,tn⟩ := HenkinEquality.arrow hM d.omega tq tf
  apply Classical.byContradiction
  intro miss
  have hn := (HenkinDecision.refutation_iff hM d.omega d.zero qf d.carrier d.path d.adjacent d.theory js ls tq tf tn neg).mpr miss
  obtain ⟨i,v,iv,⟨tick₁,B,G,u,lv,ru,du⟩,tick₂,B₂,G₂,N,lv',rn,dn⟩ :=
    HenkinDeduction.together hM d.omega d.zero d.carrier d.path d.adjacent ((d.theory b p).mp hit).2.2 ((d.theory c n).mp hn).2.2
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lv lv'
  obtain ⟨_,_,_,_,lv',st⟩ := (d.carrier v).mp (d.path.output_mem_of_pairMember iv)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM lv lv'
  have tN := HenkinRebase.rebased_typed hM rn
  have bw := (HenkinRebase.natural_fields hM tN).1
  have le := HenkinRebase.origin_le hM d.omega rn
  obtain ⟨q',rq⟩ := HenkinRebase.rebase_exists hM d.omega tq bw le
  obtain ⟨f',rf⟩ := HenkinRebase.rebase_exists hM d.omega tf bw le
  obtain rfl := false_fixed hM d.omega qf rf
  obtain rfl := same B u q' ru rq
  have head := HenkinBinary.rebase_head hM 2 d.omega tq tf tn neg bw le rq rf rn
  exact st.2 (HenkinDeduction.mp_at hM d.omega d.zero st.1 tN head du dn)

theorem rebase_iff {w z F H P T X E R b c p q} (d : Data hM w z F H P T X E R)
    (qf : QuotedFalse (M := M) w F) (rb : Reached hM H b) (rc : Reached hM H c)
    (rebase : HenkinRebase.Rebased hM w z b p c q) : (V).PairMember I b p T ↔ (V).PairMember I c q T := by
  have matchCodes {B u v} (hu : HenkinRebase.Rebased hM w z b p B u) (hv : HenkinRebase.Rebased hM w z c q B v) : u = v :=
    HenkinRebase.rebase_unique hM d.omega hu (HenkinRebase.compose hM d.omega rebase hv)
  exact ⟨transfer hM d qf rc (HenkinRebase.rebased_typed hM rebase) (fun _ _ _ => matchCodes),
    transfer hM d qf rb (HenkinAtomicDiagram.initial_type hM d.zero rebase) (fun _ _ _ hv hu => (matchCodes hu hv).symm)⟩

private theorem atom_unique {member : Bool} {w x y p q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hp : Atom (M := M) member w x y p) (hq : Atom (M := M) member w x y q) : p = q := by
  let v : Fin 5 → (V).Domain := w ::: x ::: y ::: p ::: q ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  cases member with
  | false =>
    exact SourceInterpretation.read v (SyntaxConstructors.unique zf 2 3 0 (SyntaxAtomSyntax.two 1 2) 3 4 omega
      (.hyp ((equality_at v 0 1 2 3).mpr hp)) (.hyp ((equality_at v 0 1 2 4).mpr hq)))
  | true =>
    have read (i : Fin 5) (hi : Atom (M := M) true w x y (v i)) : Source.Derives Γ (ProjectAtomicSyntax.memberResult 0 1 2 i) := .hyp (by
      obtain ⟨s,hs,h⟩ := hi
      refine ⟨s,?_⟩
      let e := Fin.lastCases (motive := fun _ => (V).Domain) s v
      refine ⟨(symbol_at e (0 : Fin 5).castSucc (Fin.last 5)).mpr hs,(member_at e (0 : Fin 5).castSucc (Fin.last 5)
        (1 : Fin 5).castSucc (2 : Fin 5).castSucc i.castSucc).mpr ?_⟩
      simp only [e,Fin.lastCases_castSucc,Fin.lastCases_last]
      exact h)
    exact SourceInterpretation.read v (ProjectAtomicMember.unique zf 0 1 2 3 4 omega (read 3 hp) (read 4 hq))

/-- Atomic truth at the quotient is already determined at *any* reached
scope containing both names. This gives both directions, even for internal indices. -/
theorem holds_iff {member : Bool} {w z F H P T X E R b l r x y p} (d : Data hM w z F H P T X E R)
    (qf : QuotedFalse (M := M) w F) (reach : Reached hM H b)
    (lw : (V).mem l w) (rw' : (V).mem r w) (nx : NameTerm (M := M) w l b x) (ny : NameTerm (M := M) w r b y)
    (hp : Atom (M := M) member w x y p) (tp : HenkinRebase.Typed (M := M) w z b p) :
    Holds hM member w H T l r ↔ (V).PairMember I b p T := by
  refine ⟨?_,fun hit => ⟨b,x,y,p,reach,nx,ny,hp,hit⟩⟩
  rintro ⟨c,v,s,q,_,nv,ns,hq,hit⟩
  apply transfer hM d qf reach tp _ hit
  intro B u U ru rU
  have typed := HenkinAtomicDiagram.initial_type hM d.zero ru
  obtain ⟨x',y',hx,hy,hu⟩ := HenkinAtomicRebase.rebase_head hM d.omega d.zero_mem lw rw' nv ns hq typed ru
  obtain ⟨X',Y',hX,hY,hU⟩ := HenkinAtomicRebase.rebase_head hM d.omega d.zero_mem lw rw' nx ny hp tp rU
  obtain rfl := name_unique hM d.omega lw hx hX
  obtain rfl := name_unique hM d.omega rw' hy hY
  exact atom_unique hM d.omega hu hU

end PPAC.Migration.HenkinAtomicTruth
