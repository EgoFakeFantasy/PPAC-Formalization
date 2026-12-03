import PPAC.Migration.CheckerSubsetBody
import PPAC.Migration.CheckerBinder

namespace PPAC.Migration.CheckerUniversalTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal CheckerProgram CheckerUniversalView CheckerSubsetTemplate CheckerSubsetBody ForcingSeparationTrace
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private theorem child_truth {w z b D free x a a' i j child child' Q B c g}
    (step : (V).SuccessorOf D b) (o : Ordinary hM w z b free x a i child) (o' : Ordinary hM w z b free x a' j child')
    (agree : Read (M := M) true w z D free x c g → ¬ Read (M := M) false w z D free x c g)
    (_model : SetTheory.Internal.Smdl_d I c Q B) :
    SetTheory.Internal.Satisfies_d I w c child.code g ↔ SetTheory.Internal.Satisfies_d I w c child'.code g := by
  have extract {p k e} (ord : Ordinary hM w z b free x p k e) (bit : Bool)
      (h : if bit then SetTheory.Internal.Satisfies_d I w c e.code g else ¬ SetTheory.Internal.Satisfies_d I w c e.code g) :
      Read (M := M) bit w z D free x c g := by
    have depth := (ModelTransfer.extensionality hM).eq_of_same_members _ _ (fun t => (ord.step t).trans (step t).symm)
    have out := Entry.read hM e c g bit (by simpa only [ord.omega] using h)
    simpa only [ord.omega,ord.zero,ord.free_scope,ord.matrix,depth] using out
  constructor
  · intro yes
    exact Classical.byContradiction (fun no => agree (extract o true yes) (extract o' false no))
  · intro yes
    exact Classical.byContradiction (fun no => agree (extract o' true yes) (extract o false no))

private abbrev View (w z b free n x a : (V).Domain) :=
  Compact hM w b free n a ∨ ∃ i child, Ordinary hM w z b free x a i child

private theorem compare {w z b D free n x a a' Q B c t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (bw : (V).mem b w) (fw : (V).mem free w) (step : (V).SuccessorOf D b) (hd : AllHead (M := M) w x n)
    (one : View hM w z b free n x a) (two : View hM w z b free n x a')
    (model : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q)
    (agree : ∀ g, (V).IsSetFunctionFromTo I g w Q → Read (M := M) true w z D free x c g → ¬ Read (M := M) false w z D free x c g) :
    SetTheory.Internal.Satisfies_d I w c a t ↔ SetTheory.Internal.Satisfies_d I w c a' t := by
  have withLayout {p} (run : View hM w z b free n x p) {s} (l : Layout (M := M) w b free n s) :
      SetTheory.Internal.Satisfies_d I w c p t ↔ Value hM s Q B t := by
    rcases run with ⟨s',l',ev⟩ | ⟨i,k,ord⟩
    · exact (ev Q B c t model fn).trans (same_value hM ow bw l' l)
    · have body := body_unique hM ow hd l.head
      exact ordinary_value hM ow bw fw l (body ▸ ord) model fn
  rcases one with ⟨s,l,ev⟩ | ⟨i,k,ord⟩
  · exact (ev Q B c t model fn).trans (withLayout two l).symm
  rcases two with ⟨s,l,ev⟩ | ⟨j,k',ord'⟩
  · exact (withLayout (Or.inr ⟨i,k,ord⟩) l).trans (ev Q B c t model fn).symm
  obtain rfl := same_width hM ow bw ord.sum ord'.sum
  have widthNat : (V).mem i w := by
    let v : Fin 4 → (V).Domain := HenkinAtoms.cons w (HenkinAtoms.cons free (HenkinAtoms.cons b (HenkinAtoms.cons i Fin.elim0)))
    exact SourceInterpretation.read v (ZFArithmetic.add_range (SourceInterpretation.zf hM v) 0 1 2 3
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp fw) (.hyp ((HenkinIndex.sum_at v 0 1 2 3).mpr ord.sum)))
  refine (ord.eval Q B c t model fn).trans (Iff.trans ?_ (ord'.eval Q B c t model fn).symm)
  apply forall_congr'
  intro u
  apply forall_congr'
  intro g
  apply imp_congr_right
  intro hu
  apply imp_congr_right
  intro update
  exact child_truth hM step ord ord' (agree g (update.function_l I fn widthNat hu)) model

private theorem view_of_entry {w z b free n x} (e : Entry (M := M)) (hw : e.v e.w = w) (hz : e.v e.z = z)
    (hb : e.v e.b = b) (hf : e.v e.free = free) (hn : e.root = n) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (fw : (V).mem free w) (hd : AllHead (M := M) w x n) :
    View hM w z b free n x e.code := by
  simpa only [hw,hz,hb,hf,hn] using classify hM e x (hw.symm ▸ ow) (hz.symm ▸ ez)
    (by rw [hf,hw]; exact fw) (by rw [hw,hn]; exact hd)

open Source SourceAlgebra OmegaSyntax CheckerBinary CheckerBinder

private theorem coherence_at {m} (v : Fin m → (V).Domain) (w z D free x c t : Fin m)
    (h : Formula.Realize (V).mem v (coherent w z D free x c t)) :
    Read (M := M) true (v w) (v z) (v D) (v free) (v x) (v c) (v t) →
      ¬ Read (M := M) false (v w) (v z) (v D) (v free) (v x) (v c) (v t) :=
  fun p q => h ((read_at v true w z D free x c t).mpr p) ((read_at v false w z D free x c t).mpr q)

private theorem graph_at {m} (v : Fin m → (V).Domain) (w z D free x Q B c : Fin m)
    (whole : Formula.Realize (V).mem v (allAssignments w z D free x Q B c)) (g : (V).Domain)
    (assign : Formula.Realize (V).mem (Fin.lastCases g v) (existsEvaluationInputAt w.castSucc Q.castSucc B.castSucc c.castSucc (Fin.last m))) :
    Formula.Realize (V).mem (Fin.lastCases g v) (coherent w.castSucc z.castSucc D.castSucc free.castSucc x.castSucc c.castSucc (Fin.last m)) :=
  whole g assign

private theorem at_graph {m} (v : Fin m → (V).Domain) (w z D free x Q B c : Fin m)
    (whole : Formula.Realize (V).mem v (allAssignments w z D free x Q B c))
    (model : SetTheory.Internal.Smdl_d I (v c) (v Q) (v B)) (g : (V).Domain)
    (hg : (V).IsSetFunctionFromTo I g (v w) (v Q)) :
    Read (M := M) true (v w) (v z) (v D) (v free) (v x) (v c) g →
      ¬ Read (M := M) false (v w) (v z) (v D) (v free) (v x) (v c) g := by
  let e := Fin.lastCases (motive := fun _ => M.Carrier .set) g v
  have keep (i : Fin m) : e i.castSucc = v i := Fin.lastCases_castSucc ..
  have last : e (Fin.last m) = g := Fin.lastCases_last ..
  have assigned := (exists_evaluation_input_at_realizes hM w.castSucc Q.castSucc B.castSucc c.castSucc (Fin.last m) e).mpr
  rw [keep,keep,keep,keep,last] at assigned
  have point := graph_at v w z D free x Q B c whole g (assigned ⟨model,hg⟩)
  have result := coherence_at e w.castSucc z.castSucc D.castSucc free.castSucc x.castSucc c.castSucc (Fin.last m) point
  simpa -implicitDefEqProofs only [keep,last] using result

private theorem empty_members {m} (v : Fin m → (V).Domain) (z : Fin m) (ez : Formula.Realize (V).mem v (empty z)) :
    ∀ u, ¬ (V).mem u (v z) := by
  intro u
  have h := ez u
  change ¬ (V).mem (Fin.lastCases (motive := fun _ => (V).Domain) u v (Fin.last m))
    (Fin.lastCases (motive := fun _ => (V).Domain) u v z.castSucc) at h
  simpa only [Fin.lastCases_last,Fin.lastCases_castSucc] using h

private def law {m} (w z b D free n x Q B c t : Fin m) :=
  (omega w).imp ((empty z).imp ((Formula.mem b w).imp ((Formula.mem free w).imp ((successor D b).imp
    ((SyntaxLogicalSyntax.singleCode 9 w x n).imp ((existsEvaluationInputAt w Q B c t).imp
      ((allAssignments w z D free x Q B c).imp (coherent w z b free n c t))))))))

include hM in
private theorem at_model {m} (v : Fin m → (V).Domain) (w z b D free n x Q B c t : Fin m) :
    Formula.Realize (V).mem v (law w z b D free n x Q B c t) := by
  intro how ez bw fw su head input whole pos neg
  have ow := (ConstructibleParameters.omega_at _ v w).mp how
  have hn := (all_at v w x n).mp head
  have pair := (exists_evaluation_input_at_realizes hM w Q B c t v).mp input
  obtain ⟨p,pw,pz,pb,pf,pn,yes⟩ := entry_of_read hM v true w z b free n c t pos
  obtain ⟨q,qw,qz,qb,qf,qn,no⟩ := entry_of_read hM v false w z b free n c t neg
  have zero := empty_members v z ez
  have same := compare hM ow bw fw ((HenkinRebase.succ_at hM v D b).mp su) hn
    (view_of_entry hM p pw pz pb pf pn ow zero fw hn) (view_of_entry hM q qw qz qb qf qn ow zero fw hn)
    pair.1 pair.2 (at_graph hM v w z D free x Q B c whole pair.1)
  exact no (same.mp yes)

private theorem certificate {m} (w z b D free n x Q B c t : Fin m) :
    FirstOrder.Derives nativeZF [] (Translation.sentence (law w z b D free n x Q B c t).close) := by
  apply ModelTransfer.derives
  intro N hN
  apply (Translation.realizes_sentence N _).mpr
  exact (GodelDefOutput.close_semantics _ _).mpr (fun v => at_model hN v w z b D free n x Q B c t)

theorem universal_coherent {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (w z b D free n x Q B c t : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hb : Derives Γ (.mem b w)) (hf : Derives Γ (.mem free w))
    (step : Derives Γ (successor D b)) (hd : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w x n))
    (valid : Derives Γ (existsEvaluationInputAt w Q B c t)) (all : Derives Γ (allAssignments w z D free x Q B c)) :
    Derives Γ (coherent w z b free n c t) := by
  let P := law w z b D free n x Q B c t
  have rule := SyntaxRenameQuerySyntax.of_eq (Reverse.source_rename_id P) (specialize_native zf w P id (certificate ..))
  exact .impE (.impE (.impE (.impE (.impE (.impE (.impE (.impE rule hw) hz) hb) hf) step) hd) valid) all

end PPAC.Migration.CheckerUniversalTruth
