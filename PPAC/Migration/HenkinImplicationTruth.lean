import PPAC.Migration.HenkinLogicalTable

namespace PPAC.Migration.HenkinImplicationTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional HenkinAtoms HenkinCongruence HenkinLogicalTable HenkinRelations HenkinTrajectory
open ObjectTreeTemplate (Template)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

include hM
theorem of_consequent {w z F H P T X E R b x y n} (d : Data hM w z F H P T X E R) (reach : Reached hM H b)
    (tx : HenkinRebase.Typed (M := M) w z b x) (ty : HenkinRebase.Typed (M := M) w z b y)
    (tn : HenkinRebase.Typed (M := M) w z b n) (hd : HenkinBinary.Head (M := M) 2 w x y n)
    (hy : (V).PairMember I b y T) : (V).PairMember I b n T := by
  obtain ⟨k,hk,tk⟩ := HenkinEquality.arrow hM d.omega ty tn
  let xs : Fin 2 → (V).Domain := y ::: x ::: Fin.elim0
  let e := b ::: xs
  have gy := hole (xs := e) 1 (HenkinRebase.natural_fields hM ty).2
  have gx := hole (xs := e) 2 (HenkinRebase.natural_fields hM tx).2
  have graph := HenkinLogicalTable.imp gy (HenkinLogicalTable.imp gx gy hd) hk
  have law := original hM 2 (arr (.hole 1) (arr (.hole 2) (.hole 1)) : Template 3)
    (by simp [InternalProofTemplates.admissible])
    (by
      change ObjectLogicalAxiom.rule2 ∈ ObjectLogicalAxiom.shapes
      simp only [ObjectLogicalAxiom.shapes,List.mem_cons,or_true,true_or]) (by decide) xs d.omega d.zero d.zero_mem
    (HenkinRebase.natural_fields hM tx).1 (Fin.cases ty (Fin.cases tx (fun j => j.elim0))) graph
  exact HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory ty tn tk hk hy
    (HenkinExistentialTruth.provable hM d reach tk law)

theorem falsum_elim {w z F H P T X E R b q g} (d : Data hM w z F H P T X E R) (qf : QuotedFalse (M := M) w F)
    (reach : Reached hM H b) (tq : HenkinRebase.Typed (M := M) w z b q) (tg : HenkinRebase.Typed (M := M) w z b g)
    (hd : HenkinBinary.Head (M := M) 2 w F q g) : (V).PairMember I b g T := by
  let xs : Fin 1 → (V).Domain := fun _ => q
  let e := b ::: xs
  have graph := HenkinLogicalTable.imp (falsum hM e d.omega qf) (hole (xs := e) 1 (HenkinRebase.natural_fields hM tq).2) hd
  have law := original hM 8 (arr (.leaf 0) (.hole 1) : Template 2) (by simp [InternalProofTemplates.admissible])
    (by change ObjectLogicalAxiom.rule8 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes,List.mem_cons,or_true,true_or]) (by decide) xs d.omega d.zero d.zero_mem
    (HenkinRebase.natural_fields hM tq).1 (fun _ => tq) graph
  exact HenkinExistentialTruth.provable hM d reach tg law

theorem compose {w z F H P T X E R b A B C p q n} (d : Data hM w z F H P T X E R) (reach : Reached hM H b)
    (ta : HenkinRebase.Typed (M := M) w z b A) (tb : HenkinRebase.Typed (M := M) w z b B) (tc : HenkinRebase.Typed (M := M) w z b C)
    (tp : HenkinRebase.Typed (M := M) w z b p) (tq : HenkinRebase.Typed (M := M) w z b q) (tn : HenkinRebase.Typed (M := M) w z b n)
    (hp : HenkinBinary.Head (M := M) 2 w A B p) (hq : HenkinBinary.Head (M := M) 2 w B C q) (hn : HenkinBinary.Head (M := M) 2 w A C n)
    (mp : (V).PairMember I b p T) (mq : (V).PairMember I b q T) : (V).PairMember I b n T := by
  let xs : Fin 3 → (V).Domain := A ::: B ::: C ::: Fin.elim0
  let e := b ::: xs
  have ga := hole (xs := e) 1 (HenkinRebase.natural_fields hM ta).2
  have gb := hole (xs := e) 2 (HenkinRebase.natural_fields hM tb).2
  have gc := hole (xs := e) 3 (HenkinRebase.natural_fields hM tc).2
  obtain ⟨l,hl,tl⟩ := HenkinEquality.arrow hM d.omega ta tq
  obtain ⟨r,hr,tr⟩ := HenkinEquality.arrow hM d.omega tp tn
  obtain ⟨s,hs,ts⟩ := HenkinEquality.arrow hM d.omega tl tr
  have gl := HenkinLogicalTable.imp ga (HenkinLogicalTable.imp gb gc hq) hl
  have gr := HenkinLogicalTable.imp (HenkinLogicalTable.imp ga gb hp) (HenkinLogicalTable.imp ga gc hn) hr
  let sTemplate : Template 4 := arr (arr (.hole 1) (arr (.hole 2) (.hole 3)))
    (arr (arr (.hole 1) (.hole 2)) (arr (.hole 1) (.hole 3)))
  have law := original hM 0 sTemplate (by simp [sTemplate,InternalProofTemplates.admissible])
    (by change ObjectLogicalAxiom.rule0 ∈ ObjectLogicalAxiom.shapes
        simp only [ObjectLogicalAxiom.shapes,List.mem_cons,true_or]) (by decide) xs d.omega d.zero d.zero_mem
    (HenkinRebase.natural_fields hM ta).1 (Fin.cases ta (Fin.cases tb (Fin.cases tc (fun j => j.elim0)))) (HenkinLogicalTable.imp gl gr hs)
  have ml := of_consequent hM d reach ta tq tl hl mq
  have ms := HenkinExistentialTruth.provable hM d reach ts law
  have mr := HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory tl tr ts hs ml ms
  exact HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory tp tn tr hr mp mr

/-- The implication truth condition for arbitrary internally typed formulas. -/
theorem iff_imp {w z F H P T X E R b x y n} (d : Data hM w z F H P T X E R) (qf : QuotedFalse (M := M) w F)
    (reach : Reached hM H b) (tx : HenkinRebase.Typed (M := M) w z b x) (ty : HenkinRebase.Typed (M := M) w z b y)
    (tn : HenkinRebase.Typed (M := M) w z b n) (hd : HenkinBinary.Head (M := M) 2 w x y n) :
    (V).PairMember I b n T ↔ ((V).PairMember I b x T → (V).PairMember I b y T) := by
  refine ⟨fun hn hx => HenkinDeduction.modus_ponens hM d.omega d.zero d.carrier d.path d.adjacent d.theory tx ty tn hd hx hn,?_⟩
  intro h
  by_cases hx : (V).PairMember I b x T
  · exact of_consequent hM d reach tx ty tn hd (h hx)
  have tf := HenkinAtomicTruth.falsum_typed hM d.omega d.zero_mem (HenkinRebase.natural_fields hM tx).1 qf
  obtain ⟨i,hi,ti⟩ := HenkinEquality.arrow hM d.omega tx tf
  obtain ⟨j,hj,tj⟩ := HenkinEquality.arrow hM d.omega tf ty
  obtain ⟨k,s,tick,D,ks,ls⟩ := reach
  have mi := (HenkinDecision.refutation_iff hM d.omega d.zero qf d.carrier d.path d.adjacent d.theory ks ls tx tf ti hi).mpr hx
  have mj := falsum_elim hM d qf ⟨k,s,tick,D,ks,ls⟩ ty tj hj
  exact compose hM d ⟨k,s,tick,D,ks,ls⟩ tx tf ty ti tj tn hi hj hd mi mj

end PPAC.Migration.HenkinImplicationTruth
