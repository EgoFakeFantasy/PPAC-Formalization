import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ForcingExistChildTerms
import PPAC.Migration.ForcingExistGuardsCode
import PPAC.Migration.ForcingRebindTerms
import PPAC.Migration.ForcingBinderFormula
import PPAC.Migration.ForcingRelationGuardFormula
import PPAC.Migration.ForcingGuardOpening

/-! Pinned Force.ex uses R(r,q), obtained by the original condition rebind
of the reverse order guard. Here r remains BOUND: opening that rebind equals
the actual closed-name table with the condition slot overwritten by bvar0.
The existing term laws and full internal formula cancellation are consumed;
there is no new compiler, recursion, induction or proof kernel. -/
namespace PPAC.Migration.ForcingExistOrderOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open StructuralListFieldSyntax (field field_rename)
open SyntaxMixedImageCodeSyntax (termLists termLists_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation frame {m l} (w z a f T A c R S K H j head E : Fin m) via r :=
  ⟪omega(w) ∧ empty(z) ∧ termLists(w, a, f, z, T, R, S)
    ∧ SyntaxCodedMixedBinderSyntax.lifted(w, R, S, a, f, z, T, A, c, K, H)
    ∧ SyntaxMixedImageHead.head(w, c, T, z, head)
    ∧ ForcingReflexiveImages.replacement(w, f, c, T, S, j, head, E) ∧ termLists(w, a, f, c, T, R, E)⟫

source_relation path {m l} (w a f A c T R E K H x u y o : Fin m) (v : Fin 6 → Fin m) via r :=
  ⟪SyntaxCodedMixedTermSyntax.substituted(w, v @ 3, v @ 5, a, f, A, f, x, u)
    ∧ SyntaxCodedMixedTermSyntax.substituted(w, K, H, A, f, c, T, u, y)
    ∧ SyntaxCodedMixedTermSyntax.substituted(w, R, E, a, f, c, T, x, o)⟫

/-- Expose the head and typed tail of a table with successor length. -/
theorem with_successor_table {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a A c b K : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (successor A a)) (hK : Derives Γ (SyntaxMixedImageCodeSyntax.termList w A c b K))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (P U : Fin l), ZFContext.Evidence Δ →
      (∀ {F : Formula m}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (.mem P (r w)) → Derives Δ (.mem U (r w)) →
      Derives Δ (StructuralListSyntax.consCode (r w) P U (r K)) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r c) (r b) P) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) (r a) (r c) (r b) U) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have hCases := TypedArgumentListCases.forward hZ w A c b K hw hK
  apply Derives.disjE hCases
  · let E := TypedArgumentListCases.nilCase w A c b K
    have hE : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    exact .botE (.impE (OmegaSyntax.empty_at A a (.conjL (.conjR hE))) (InsertLogic.new_member A a a (add ha E)))
  · let E := TypedArgumentListCases.consCase w A c b K
    let Δ := Context.add E Γ
    have hE : Derives Δ E := .hyp (Or.inl rfl)
    refine NativeProofQuotation.eliminate_objects (ZFContext.add hZ E) 2
      (fun r v => TypedArgumentListCases.consData (r w) (r A) (r c) (r b) (r K) (v 0) (v 1))
      hE out ?_
    intro l Ξ r v hZ1 lift hV
    have hp := Derives.conjR (.conjR hV)
    refine NativeProofQuotation.eliminate_objects hZ1 1 (fun s xs =>
      ((Formula.mem (xs 0) (s (r w))).conj (successor (s (r A)) (xs 0))).conj
        ((SyntaxTermSyntax.term (s (r w)) (s (r c)) (s (r b)) (s (v 0))).conj
          (SyntaxMixedImageCodeSyntax.termList (s (r w)) (xs 0) (s (r c)) (s (r b)) (s (v 1)))))
      hp (out.rename r) ?_
    intro l' Ω s xs hZ2 move hParts
    let p := s ∘ r
    have carry {F : Formula m} (h : Derives Γ F) : Derives Ω (F.rename p) :=
      of_eq (SourceAlgebra.rename_comp F r s) (move (lift (add h E)))
    move_facts carry with [hw => hw2, ha => ha2 : successor_rename]
    have e := SyntaxIndexLiftOrder.successor_injective hZ2 (p w) (p A) (xs 0) (p a)
      hw2 (.conjL (.conjL hParts)) (.conjR (.conjL hParts)) ha2
    let T := SyntaxMixedImageCodeSyntax.termList (p w).castSucc (Fin.last l') (p c).castSucc (p b).castSucc (s (v 1)).castSucc
    have hTail : Derives Ω (SyntaxMixedImageCodeSyntax.termList (p w) (xs 0) (p c) (p b) (s (v 1))) :=
      .conjR (.conjR hParts)
    have e0 : T.instantiate (xs 0) = SyntaxMixedImageCodeSyntax.termList (p w) (xs 0) (p c) (p b) (s (v 1)) := by
      simp only [T, Formula.instantiate, SyntaxMixedImageCodeSyntax.termList_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    have e1 : T.instantiate (p a) = SyntaxMixedImageCodeSyntax.termList (p w) (p a) (p c) (p b) (s (v 1)) := by
      simp only [T, Formula.instantiate, SyntaxMixedImageCodeSyntax.termList_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    have hList := of_eq e1 (.eqSubst T e (of_eq e0.symm hTail))
    have hCons := of_eq (StructuralListSyntax.consCode_rename (r w) (v 0) (v 1) (r K) s) (move (.conjL (.conjR hV)))
    exact of_eq (SourceAlgebra.rename_comp out r s).symm
      (use p (s (v 0)) (s (v 1)) hZ2 carry (move (.conjL (.conjL hV))) (move (.conjR (.conjL hV)))
        hCons (.conjL (.conjR hParts)) hList)

end PPAC.Migration.ForcingExistOrderOpening
