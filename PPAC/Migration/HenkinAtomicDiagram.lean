import PPAC.Migration.HenkinAtomicRebase

namespace PPAC.Migration.HenkinAtomicDiagram
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinAtoms HenkinRelations HenkinTrajectory
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

include hM
theorem initial_type {w z b p B q} (ez : ∀ u, ¬ (V).mem u z)
    (rb : HenkinRebase.Rebased hM w z b p B q) : HenkinRebase.Typed (M := M) w z b p := by
  obtain ⟨_,_,s,⟨code,carrier,fn,zero,_⟩,_⟩ := rb
  obtain ⟨_,_,code',typed⟩ := (carrier s).mp (fn.output_mem_of_pairMember (zero z ez))
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective code code'
  exact typed

def At (member : Bool) (w z l r b D : (V).Domain) := ∃ x y p,
  NameTerm (M := M) w l b x ∧ NameTerm (M := M) w r b y ∧ Atom (M := M) member w x y p ∧
  HenkinRebase.Typed (M := M) w z b p ∧ Consequence (M := M) w z b D p

private theorem at_accepted {member : Bool} {w z b p l r x y s tick B D}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z) (zw : (V).mem z w)
    (lw : (V).mem l w) (rw' : (V).mem r w) (nx : NameTerm (M := M) w l b x) (ny : NameTerm (M := M) w r b y)
    (head : Atom (M := M) member w x y p) (label : Label (M := M) s tick B D) (acc : Accepted hM w z b p s) :
    At (M := M) member w z l r B D := by
  obtain ⟨_,_,_,Q,ls,rq,dq⟩ := acc
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM label ls
  obtain ⟨X,Y,hX,hY,hQ⟩ := HenkinAtomicRebase.rebase_head hM ow zw lw rw' nx ny head (initial_type hM ez rq) rq
  exact ⟨X,Y,Q,hX,hY,hQ,HenkinRebase.rebased_typed hM rq,dq⟩

theorem holds_of_at {member : Bool} {w z H T l r s tick i b D}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (diagram : HenkinTheory.Diagram hM w z H T)
    (is : (V).PairMember I i s H) (ls : Label (M := M) s tick b D) (a : At (M := M) member w z l r b D) :
    Holds hM member w H T l r := by
  obtain ⟨x,y,p,nx,ny,head,tp,dp⟩ := a
  obtain ⟨bw,pw⟩ := HenkinRebase.natural_fields hM tp
  exact ⟨b,x,y,p,⟨i,s,tick,D,is,ls⟩,nx,ny,head,(diagram b p).mpr
    ⟨bw,pw,i,s,is,tick,b,D,p,ls,HenkinRebase.rebase_start hM ow tp,dp⟩⟩

/-- Two edges of the name diagram, possibly first recorded in different
scopes, have original checked proofs at one actual stage of the path. -/
theorem together {m n : Bool} {w z H P F T l r L R}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ u, ¬ (V).mem u z) (zw : (V).mem z w)
    (lw : (V).mem l w) (rw' : (V).mem r w) (Lw : (V).mem L w) (Rw : (V).mem R w)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P)
    (adj : Adjacent hM w z F H) (diagram : HenkinTheory.Diagram hM w z H T)
    (left : Holds hM m w H T l r) (right : Holds hM n w H T L R) :
    ∃ i s tick b D, (V).PairMember I i s H ∧ Label (M := M) s tick b D ∧
      At (M := M) m w z l r b D ∧ At (M := M) n w z L R b D := by
  obtain ⟨b,x,y,p,_,nx,ny,hp,mp⟩ := left
  obtain ⟨c,X,Y,q,_,nX,nY,hq,mq⟩ := right
  obtain ⟨i,s,is,lp,rq⟩ := HenkinDeduction.together hM ow ez car fn adj ((diagram b p).mp mp).2.2 ((diagram c q).mp mq).2.2
  obtain ⟨tick,B,D,Q,ls,rb,dq⟩ := lp
  exact ⟨i,s,tick,B,D,is,ls,at_accepted hM ow ez zw lw rw' nx ny hp ls ⟨tick,B,D,Q,ls,rb,dq⟩,
    at_accepted hM ow ez zw Lw Rw nX nY hq ls rq⟩

end PPAC.Migration.HenkinAtomicDiagram
