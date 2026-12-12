import PPAC.Migration.ForcingBinderFormula
import PPAC.Migration.ForcingRelationGuardProof
import PPAC.Migration.Internal.SyntaxCodedMixedBinderExistence

/-! The original preorder has THREE ordered native instantiations. Consume
actual ALL fields and the existing native judgments, and produce the exact
Cons(p,Cons(q,Cons(r,R))) direct opening. The finite row is the original
three-binder outer pattern; formula codes and runtime scopes remain internal. -/
namespace PPAC.Migration.ForcingPreorderPrefix
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- Open either original quantifier with its actual native instance. The
resulting direct substitution uses precisely the prefixed bound column. -/
theorem quantified_step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (all_ : Bool)
    (w z a f T A C R S P D n x Q F q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z T R S))
    (hA : Derives Γ (successor A a))
    (hc : Derives Γ (StructuralListSyntax.consCode w P R D))
    (hs : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag all_) w x n))
    (ht : Derives Γ (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag all_) w F Q))
    (hn : Derives Γ (substituted w R S a f z T n Q))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z T C P F q)) :
    Derives Γ ((SyntaxMixedImageCodeSyntax.termList w A z T D).conj
      (substituted w D S A f z T x q)) := by
  have hI := SyntaxTopFormulaTyping.instantiate_input hZ w z T C P F q hw hi
  have hP := Derives.conjL (Derives.conjL hI)
  have hC := Derives.conjR (Derives.conjL hI)
  have hD := TypedArgumentListConstruction.cons_list hZ w a A z T P R D hw hP (Derives.conjL he) hc hA
  apply Derives.conjI hD
  have hType := SyntaxMixedFormulaJudgmentTyping.source_type hZ w R S a f z T n Q hw hn
  have hX := Derives.conjR (Derives.impE (Derives.conjL (FormulaCodeKnownLogical.quantified_iff hZ all_ w a f x n A hw hs hA)) hType)
  have hDirect := SyntaxMixedFormulaOutputInduction.actual_exists hZ w D S A f z T x hw
    (Derives.conjI hX (Derives.conjI hD (Derives.conjR he)))
  with_zf hZ as hZ1 : obtain_object hE : E from hDirect in Δ : Γ
  move_facts (under · E) with [hw => hw1, hz => hz1 : empty_rename,
    he => he1 : SyntaxMixedImageCodeSyntax.termLists_rename, hA => hA1 : successor_rename,
    hC => hC1 : successor_rename, hc => hc1, hs => hs1 : SyntaxLogicalSyntax.singleCode_rename,
    ht => ht1 : SyntaxLogicalSyntax.singleCode_rename, hn => hn1 : substituted_rename, hi => hi1]
  have hLift := raised_coords% (SyntaxCodedMixedBinderExistence.exists_pair hZ1) 1 (w R S a f z T A C)
    hw1 (Derives.conjI he1 (Derives.conjI hA1 hC1))
  with_zf hZ1 as hZ3 : obtain_objects 2, hB : B := SyntaxCodedMixedBinderSyntax.lifted (old 2 w.castSucc) (old 2 R.castSucc) (old 2 S.castSucc) (old 2 a.castSucc) (old 2 f.castSucc)
    (old 2 z.castSucc) (old 2 T.castSucc) (old 2 A.castSucc) (old 2 C.castSucc) (slot 2 0) (slot 2 1) from hLift in Ξ : Δ
  move_facts (HornBinderRules.under_body 2 · B) with [hw1 => hw3, hz1 => hz3 : empty_rename,
    he1 => he3 : SyntaxMixedImageCodeSyntax.termLists_rename, hc1 => hc3,
    hs1 => hs3 : SyntaxLogicalSyntax.singleCode_rename, ht1 => ht3 : SyntaxLogicalSyntax.singleCode_rename,
    hn1 => hn3 : substituted_rename, hi1 => hi3]
  have hDirect3 := of_eq (raised_coords% substituted_rename 1 (w D S A f z T x) (Fin.last m) (old 2)) (HornBinderRules.under_body 2 hE B)
  have hType3 := SyntaxMixedFormulaJudgmentTyping.source_type hZ3 (old 2 w.castSucc) (old 2 R.castSucc) (old 2 S.castSucc) (old 2 a.castSucc) (old 2 f.castSucc) (old 2 z.castSucc) (old 2 T.castSucc)
    (old 2 n.castSucc) (old 2 Q.castSucc) hw3 hn3
  have hAdvance := Derives.impE (Derives.conjL (SyntaxMixedFormulaEndpoints.single_iff hZ3 (SyntaxLogicalSyntax.quantifierTag all_) true
    (by cases all_ <;> simp [SyntaxLogicalSyntax.quantifierTag])
    (old 2 w.castSucc) (old 2 R.castSucc) (old 2 S.castSucc) (old 2 a.castSucc) (old 2 f.castSucc) (old 2 z.castSucc) (old 2 T.castSucc)
    (old 2 n.castSucc) (old 2 Q.castSucc) (old 2 x.castSucc) (old 2 F.castSucc) hw3 (Derives.conjI hType3 he3) hs3 ht3)) hn3
  have hOpen := Derives.impE (Derives.conjL (SyntaxMixedFormulaAdvancedOutput.at_lift hZ3
    (old 2 w.castSucc) (old 2 x.castSucc) (old 2 R.castSucc) (old 2 S.castSucc) (old 2 a.castSucc) (old 2 f.castSucc) (old 2 z.castSucc) (old 2 T.castSucc)
    (old 2 F.castSucc) (old 2 A.castSucc) (old 2 C.castSucc) (slot 2 0) (slot 2 1) hw3 hB)) hAdvance
  have hEq := ForcingBinderFormula.native hZ3 (old 2 w.castSucc) (old 2 z.castSucc) (old 2 a.castSucc) (old 2 f.castSucc) (old 2 T.castSucc) (old 2 A.castSucc) (old 2 C.castSucc)
    (old 2 R.castSucc) (old 2 S.castSucc) (slot 2 0) (slot 2 1) (old 2 P.castSucc) (old 2 D.castSucc) (old 2 x.castSucc) (old 2 F.castSucc) (old 2 q.castSucc) (old 2 (Fin.last m))
    hw3 hz3 he3 hB hc3 hOpen hi3 hDirect3
  have hout := SyntaxMixedFormulaJudgmentSubst.subst_q (old 2 w.castSucc) (old 2 D.castSucc) (old 2 S.castSucc) (old 2 A.castSucc) (old 2 f.castSucc) (old 2 z.castSucc) (old 2 T.castSucc)
    (old 2 x.castSucc) (old 2 (Fin.last m)) (old 2 q.castSucc) (eq_symm hEq) hDirect3
  exact of_eq (by simp only [Formula.raise, substituted_rename]) hout


/-- The universal case used by the three-binder preorder. -/
theorem step {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f T A C R S P D n x Q F q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z T R S))
    (hA : Derives Γ (successor A a))
    (hc : Derives Γ (StructuralListSyntax.consCode w P R D))
    (hs : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w x n))
    (ht : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F Q))
    (hn : Derives Γ (substituted w R S a f z T n Q))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z T C P F q)) :
    Derives Γ ((SyntaxMixedImageCodeSyntax.termList w A z T D).conj
      (substituted w D S A f z T x q)) :=
  quantified_step hZ true w z a f T A C R S P D n x Q F q hw hz he hA hc hs ht hn hi


/-- Exact original cons, its derived type, and direct opening to the SAME
actual native output at this original preorder binder. -/
def oneData {m} (i : Fin 3) (w z f T R S D : Fin m) (a n q : Fin 4 → Fin m) (P : Fin 3 → Fin m) : Formula m :=
  (StructuralListSyntax.consCode w (P i) R D).conj
    ((SyntaxMixedImageCodeSyntax.termList w (a i.succ) z T D).conj (substituted w D S (a i.succ) f z T (n i.succ) (q i.succ)))

derive_rename oneData {m l} (i : Fin 3) (w z f T R S D : Fin m) (a n q : Fin 4 → Fin m) (P : Fin 3 → Fin m) (ρ : Fin m → Fin l) by
  simp only [oneData, Formula.rename, StructuralListSyntax.consCode_rename, SyntaxMixedImageCodeSyntax.termList_rename, substituted_rename]

/-- The THREE original prefixes in order, each retaining its exact direct
output, type and real cons operation. Final bound list is [P2,P1,P0]++R. -/
def data {m} (w z f T R S : Fin m) (a n q : Fin 4 → Fin m) (P D : Fin 3 → Fin m) : Formula m :=
  (oneData 0 w z f T R S (D 0) a n q P).conj
    ((oneData 1 w z f T (D 0) S (D 1) a n q P).conj (oneData 2 w z f T (D 1) S (D 2) a n q P))

derive_rename data {m l} (w z f T R S : Fin m) (a n q : Fin 4 → Fin m) (P D : Fin 3 → Fin m) (ρ : Fin m → Fin l) by
  simp only [data, Formula.rename, oneData_rename]

end PPAC.Migration.ForcingPreorderPrefix
