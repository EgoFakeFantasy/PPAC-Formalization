import PPAC.Migration.HenkinEquality

namespace PPAC.Migration.HenkinCongruence
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinAtoms HenkinRelations HenkinTrajectory HenkinEquality
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 650000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

structure Data (w z F H P T X E R : (V).Domain) : Prop where
  omega : ConstructibleParameters.omegaValue (V).mem w
  zero : ∀ t, ¬ (V).mem t z
  zero_mem : (V).mem z w
  carrier : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s
  path : (V).IsSetFunctionFromTo I H w P
  adjacent : Adjacent hM w z F H
  theory : HenkinTheory.Diagram hM w z H T
  names : ∀ r, (V).mem r X ↔ (V).mem r w ∧ HenkinNames.Born hM H r
  equality : Represents hM false w H T X E
  membership : Represents hM true w H T X R


private theorem select_one {α : Type} (left : Bool) (P : α → Prop) {x y} (hx : P x) (hy : P y) : P (side left x y) := by
  cases left with
  | false => exact hy
  | true => exact hx

private theorem select_pair {α : Type} (left : Bool) (P : α → α → Prop) {x y u v} (hx : P x u) (hy : P y v) :
    P (side left x y) (side left u v) := by
  cases left with
  | false => exact hy
  | true => exact hx

theorem replace {w z F H P T X E R} {l r k} (d : Data hM w z F H P T X E R) (member left : Bool) (lw : (V).mem l w)
    (rw' : (V).mem r w) (kw : (V).mem k w) (eqn : Holds hM false w H T l r)
    (edge : Holds hM member w H T (side left l k) (side left k l)) :
    Holds hM member w H T (side left r k) (side left k r) := by
  have wl := select_one left (fun a => (V).mem a w) lw kw
  have wr := select_one left (fun a => (V).mem a w) kw lw
  obtain ⟨i,s,tick,b,D,is,ls,h₁,a⟩ := HenkinAtomicDiagram.together hM (m := false) (n := member)
    (L := side left l k) (R := side left k l) d.omega d.zero d.zero_mem lw rw' wl wr d.carrier d.path d.adjacent d.theory eqn edge
  obtain ⟨t,u,p,nt,nu,he,tp,dp⟩ := h₁
  obtain ⟨_,_,_,_,ls',st⟩ := (d.carrier s).mp (d.path.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  have bw := (HenkinRebase.natural_fields hM st.1).1
  obtain ⟨v,q,nv,hq,tq,dq⟩ : ∃ v q, NameTerm (M := M) w k b v ∧ Atom (M := M) member w (side left t v) (side left v t) q ∧
      HenkinRebase.Typed (M := M) w z b q ∧ Consequence (M := M) w z b D q := by
    obtain ⟨a,c,q,ha,hc,hq,tq,dq⟩ := a
    cases left with
    | false =>
      obtain rfl := name_unique hM d.omega lw nt hc
      exact ⟨a,q,ha,hq,tq,dq⟩
    | true =>
      obtain rfl := name_unique hM d.omega lw nt ha
      exact ⟨c,q,hc,hq,tq,dq⟩
  have tt := name_typed hM d.omega d.zero_mem bw lw nt
  have tu := name_typed hM d.omega d.zero_mem bw rw' nu
  have tv := name_typed hM d.omega d.zero_mem bw kw nv
  have firstTerm := select_one left (HenkinAtoms.Term (M := M) w z b) tu tv
  have secondTerm := select_one left (HenkinAtoms.Term (M := M) w z b) tv tu
  obtain ⟨n,hn,tn⟩ := HenkinAtomicRebase.exists_atom hM member d.omega firstTerm secondTerm
  have dn := replace_term hM member left (t := t) (u := u) (v := v) (p := p) (q := q) (n := n)
    d.omega d.zero d.zero_mem bw tt tu tv st.1 tp tq tn he hq hn dp dq
  have name₁ := select_pair left (fun a t => NameTerm (M := M) w a b t) nu nv
  have name₂ := select_pair left (fun a t => NameTerm (M := M) w a b t) nv nu
  exact HenkinAtomicDiagram.holds_of_at hM (member := member) d.omega d.theory is ls
    ⟨side left u v,side left v u,n,name₁,name₂,hn,tn,dn⟩

theorem refl {w z F H P T X E R} {x} (d : Data hM w z F H P T X E R) (hx : (V).mem x X) : (V).PairMember I x x E :=
  HenkinRelations.reflexive hM d.omega d.zero d.carrier d.path d.theory d.names d.equality hx

theorem symm {w z F H P T X E R} {x y} (d : Data hM w z F H P T X E R) (xy : (V).PairMember I x y E) : (V).PairMember I y x E := by
  obtain ⟨hx,hy,e⟩ := (d.equality x y).mp xy
  have xx := ((d.equality x x).mp (refl hM d hx)).2.2
  exact (d.equality y x).mpr ⟨hy,hx,replace hM d false true ((d.names x).mp hx).1 ((d.names y).mp hy).1 ((d.names x).mp hx).1 e xx⟩

theorem trans {w z F H P T X E R} {x y t} (d : Data hM w z F H P T X E R) (xy : (V).PairMember I x y E) (yt : (V).PairMember I y t E) :
    (V).PairMember I x t E := by
  obtain ⟨hx,hy,e⟩ := (d.equality x y).mp xy
  obtain ⟨_,ht,f⟩ := (d.equality y t).mp yt
  exact (d.equality x t).mpr ⟨hx,ht,replace hM d false false ((d.names y).mp hy).1 ((d.names t).mp ht).1 ((d.names x).mp hx).1 f e⟩

theorem mem_transport {w z F H P T X E R} {x y x' y'} (d : Data hM w z F H P T X E R)
    (xx : (V).PairMember I x x' E) (yy : (V).PairMember I y y' E) (xy : (V).PairMember I x y R) : (V).PairMember I x' y' R := by
  obtain ⟨hx,hx',e⟩ := (d.equality x x').mp xx
  obtain ⟨hy,hy',f⟩ := (d.equality y y').mp yy
  have wmem {t} (ht : (V).mem t X) := ((d.names t).mp ht).1
  have first := replace hM d true true (wmem hx) (wmem hx') (wmem hy) e ((d.membership x y).mp xy).2.2
  exact (d.membership x' y').mpr ⟨hx',hy',replace hM d true false (wmem hy) (wmem hy') (wmem hx') f first⟩

theorem mem_iff {w z F H P T X E R} {x y x' y'} (d : Data hM w z F H P T X E R)
    (xx : (V).PairMember I x x' E) (yy : (V).PairMember I y y' E) : (V).PairMember I x y R ↔ (V).PairMember I x' y' R :=
  ⟨mem_transport hM d xx yy,mem_transport hM d (symm hM d xx) (symm hM d yy)⟩

end PPAC.Migration.HenkinCongruence
