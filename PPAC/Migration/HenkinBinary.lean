import PPAC.Migration.HenkinTheory
import PPAC.Migration.Internal.SyntaxWeakenFreeLogicalInternal

namespace PPAC.Migration.HenkinBinary
open Internal Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxWeakenFreeSyntax (weakened weakened_rename)
open SyntaxLogicalSyntax (binaryCode binaryCode_rename)
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384

/-- A single fresh parameter preserves the actual binary constructor on
the original three formula codes, even when those codes are nonstandard. -/
theorem shift_head {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (k : Fin 4) (w a b B n q x y X Y : Fin m)
    (ow : Derives Γ (omega w)) (head : Derives Γ (binaryCode k w x y n))
    (wx : Derives Γ (weakened w a b B x X)) (wy : Derives Γ (weakened w a b B y Y))
    (wn : Derives Γ (weakened w a b B n q)) : Derives Γ (binaryCode k w X Y q) := by
  obtain tx := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ wx
  obtain ty := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ wy
  refine HenkinConditions.with_binary zf k w a B X Y ow tx ty _ ?_
  intro l Δ r v zfr move hv
  have hw := of_eq (omega_rename _ r) (move ow)
  have hx := of_eq (weakened_rename _ _ _ _ _ _ r) (move wx)
  have hy := of_eq (weakened_rename _ _ _ _ _ _ r) (move wy)
  have hn := of_eq (weakened_rename _ _ _ _ _ _ r) (move wn)
  have hty := SyntaxWeakenFreeOutput.source_type zfr _ _ _ _ _ _ hw hn
  have scope := Derives.conjR (FormulaCodeProperties.guards _ _ _ _ hty)
  have su := Derives.conjR (SyntaxWeakenFreeOutput.input_of_weakened zfr _ _ _ _ _ _ hw hn)
  have both := SyntaxWeakenFreeLogicalInternal.binary_iff zfr k _ _ _ _ _ _ _ _ _ _ hw
    (.conjL scope) (.conjR scope) su (of_eq (binaryCode_rename _ _ _ _ _ r) (move head)) hv
  have eq := SyntaxWeakenFreeUnique.unique zfr _ _ _ _ _ _ _ hw (.impE (.conjR both) (.conjI hx hy)) hn
  let φ := binaryCode k (r w).castSucc (r X).castSucc (r Y).castSucc (Fin.last l)
  have atArg (u : Fin l) : φ.instantiate u = binaryCode k (r w) (r X) (r Y) u := by
    simp only [φ,Formula.instantiate,binaryCode_rename,Fin.lastCases_castSucc,Fin.lastCases_last,id_eq]
  rw [binaryCode_rename]
  exact of_eq (atArg _) (.eqSubst φ eq (of_eq (atArg _).symm hv))

open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
private abbrev cons {α : Type} {n} (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
local infixr:60 " ::: " => cons

def Head (k : Fin 4) (w x y n : (V).Domain) := Source.Formula.Realize (V).mem (w ::: x ::: y ::: n ::: Fin.elim0)
  (binaryCode k 0 1 2 3)

theorem head_at {l} (v : Fin l → (V).Domain) (k : Fin 4) (w x y n : Fin l) :
    Source.Formula.Realize (V).mem v (binaryCode k w x y n) ↔ Head (M := M) k (v w) (v x) (v y) (v n) := by
  let r : Fin 4 → Fin l := w ::: x ::: y ::: n ::: Fin.elim0
  have e := binaryCode_rename k (0 : Fin 4) 1 2 3 r
  change _ = binaryCode k w x y n at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  have eq : (fun i => v (r i)) = v w ::: v x ::: v y ::: v n ::: Fin.elim0 := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) i
  rw [eq]
  rfl

private def law (k : Fin 4) : Source.Formula 10 := (omega 0).imp ((binaryCode k 0 6 7 4).imp
  ((weakened 0 1 2 3 6 8).imp ((weakened 0 1 2 3 7 9).imp ((weakened 0 1 2 3 4 5).imp (binaryCode k 0 8 9 5)))))

private theorem source (k : Fin 4) : Source.Derives (Source.SetLanguage.ZF.at 0) (law k).close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply shift_head (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) k 0 1 2 3 4 5 6 7 8 9
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

private def uniqueLaw (k : Fin 4) : Source.Formula 5 := (omega 0).imp ((binaryCode k 0 1 2 3).imp
  ((binaryCode k 0 1 2 4).imp (.equal 3 4)))

private theorem source_unique (k : Fin 4) : Source.Derives (Source.SetLanguage.ZF.at 0) (uniqueLaw k).close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply SyntaxConstructors.unique (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _)
    2 (SyntaxLogicalSyntax.binaryTag k) 0 (SyntaxAtomSyntax.two 1 2) 3 4
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

attribute [local irreducible] HenkinRebase.Shift binaryCode weakened

include hM in
theorem unique (k : Fin 4) {w x y n q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hn : Head (M := M) k w x y n) (hq : Head (M := M) k w x y q) : n = q := by
  let v : Fin 5 → (V).Domain := w ::: x ::: y ::: n ::: q ::: Fin.elim0
  have h := HenkinRebase.source_at hM (uniqueLaw k) (source_unique k) v
  unfold uniqueLaw at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ ((head_at v k 0 1 2 3).mpr hn)
  exact HenkinRebase.apply_imp (M := M) h₂ ((head_at v k 0 1 2 4).mpr hq)

include hM in
theorem next_head (k : Fin 4) {w a b B n q x y X Y}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (head : Head (M := M) k w x y n)
    (sx : HenkinRebase.Shift (M := M) w a b x B X) (sy : HenkinRebase.Shift (M := M) w a b y B Y)
    (sn : HenkinRebase.Shift (M := M) w a b n B q) : Head (M := M) k w X Y q := by
  let v : Fin 10 → (V).Domain := w ::: a ::: b ::: B ::: n ::: q ::: x ::: y ::: X ::: Y ::: Fin.elim0
  have h := HenkinRebase.source_at hM (law k) (source k) v
  unfold law at h
  have h₁ := HenkinRebase.apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have h₂ := HenkinRebase.apply_imp (M := M) h₁ ((head_at v k 0 6 7 4).mpr head)
  have h₃ := HenkinRebase.apply_imp (M := M) h₂ ((HenkinRebase.shift_at v 0 1 2 6 3 8).mpr sx)
  have h₄ := HenkinRebase.apply_imp (M := M) h₃ ((HenkinRebase.shift_at v 0 1 2 7 3 9).mpr sy)
  exact (head_at v k 0 8 9 5).mp (HenkinRebase.apply_imp (M := M) h₄ ((HenkinRebase.shift_at v 0 1 2 4 3 5).mpr sn))

private abbrev up3 {n} (x : Fin n) := x.succ.succ.succ
private def links_m {m} (k : Fin 4) (w a b x y n B : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.existsE (.conj (HenkinRebase.rebase_m (up3 w) (up3 a) (up3 b) (up3 x) (up3 B) 2)
    (.conj (HenkinRebase.rebase_m (up3 w) (up3 a) (up3 b) (up3 y) (up3 B) 1)
      (.conj (HenkinRebase.rebase_m (up3 w) (up3 a) (up3 b) (up3 n) (up3 B) 0)
        (ProjectSyntax.encode id (binaryCode k (up3 w) 2 1 0)))))))

private def Links (k : Fin 4) (w a b x y n B : (V).Domain) := ∃ X Y N,
  HenkinRebase.Rebased hM w a b x B X ∧ HenkinRebase.Rebased hM w a b y B Y ∧
  HenkinRebase.Rebased hM w a b n B N ∧ Head (M := M) k w X Y N

private theorem links_at {m} (v : Env V m) (k : Fin 4) (w a b x y n B : Fin m) :
    Project.Formula.satisfies v (links_m k w a b x y n B) ↔
    Links hM k (v.bound w) (v.bound a) (v.bound b) (v.bound x) (v.bound y) (v.bound n) (v.bound B) := by
  simp only [links_m,Links,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    HenkinRebase.rebase_at hM,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),head_at]
  rfl

theorem rebase_head (k : Fin 4) {w a b x y n B X Y N} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (tx : HenkinRebase.Typed (M := M) w a b x) (ty : HenkinRebase.Typed (M := M) w a b y)
    (tn : HenkinRebase.Typed (M := M) w a b n) (head : Head (M := M) k w x y n)
    (hB : (V).mem B w) (le : b = B ∨ (V).mem b B)
    (rx : HenkinRebase.Rebased hM w a b x B X) (ry : HenkinRebase.Rebased hM w a b y B Y)
    (rn : HenkinRebase.Rebased hM w a b n B N) : Head (M := M) k w X Y N := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let env : Env V 6 := (((((⟨fun _ => w,fun _ => w⟩ : Env V 1).push a).push b).push x).push y).push n
  let φ : Project.UnarySchema 6 := ⟨.imp (.disj (Project.Formula.extensionalEq (.bound 4) .newest)
    (.mem (.bound 4) .newest)) (links_m k 6 5 4 3 2 1 0),by
      simp -implicitDefEqProofs [links_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]⟩
  have start : Links hM k w a b x y n b := ⟨x,y,n,HenkinRebase.rebase_start hM ow tx,
    HenkinRebase.rebase_start hM ow ty,HenkinRebase.rebase_start hM ow tn,head⟩
  have all := hw.induction (fun d => b = d ∨ (V).mem b d → Links hM k w a b x y n d) (by
    obtain ⟨S,cut⟩ := ZF.separation_exists_d zf φ env w
    refine ⟨S,fun d => (cut d).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_mem_iff,
      Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),links_at hM]
    rfl) (by
    intro e empty edge
    rcases edge with rfl | lt
    · exact start
    · exact False.elim (empty b lt)) (by
    intro d _ ih e succ edge
    rcases edge with rfl | lt
    · exact start
    have prev : b = d ∨ (V).mem b d := ((succ b).mp lt).elim Or.inr (fun eq => Or.inl (zf.1.eq_of_same_members b d eq))
    obtain ⟨x₁,y₁,n₁,hx,hy,hn,h⟩ := ih prev
    obtain ⟨x₂,rx₂,sx⟩ := HenkinRebase.rebase_next hM ow hx succ
    obtain ⟨y₂,ry₂,sy⟩ := HenkinRebase.rebase_next hM ow hy succ
    obtain ⟨n₂,rn₂,sn⟩ := HenkinRebase.rebase_next hM ow hn succ
    exact ⟨x₂,y₂,n₂,rx₂,ry₂,rn₂,next_head hM k ow h sx sy sn⟩)
  obtain ⟨_,_,_,hx,hy,hn,result⟩ := all B hB le
  obtain rfl := HenkinRebase.rebase_unique hM ow rx hx
  obtain rfl := HenkinRebase.rebase_unique hM ow ry hy
  obtain rfl := HenkinRebase.rebase_unique hM ow rn hn
  exact result

end PPAC.Migration.HenkinBinary
