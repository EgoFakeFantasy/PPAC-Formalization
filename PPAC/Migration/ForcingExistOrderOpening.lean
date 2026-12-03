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

def frame {m} (w z a f T A c R S K H j head E : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((termLists w a f z T R S).conj
    ((SyntaxCodedMixedBinderSyntax.lifted w R S a f z T A c K H).conj
      ((SyntaxMixedImageHead.head w c T z head).conj
        ((ForcingReflexiveImages.replacement w f c T S j head E).conj
          (termLists w a f c T R E))))))

derive_rename frame {m l} (w z a f T A c R S K H j head E) with r using
  [Formula.rename, omega_rename, empty_rename, termLists_rename, SyntaxCodedMixedBinderSyntax.lifted_rename,
   SyntaxMixedImageHead.head_rename, ForcingReflexiveImages.replacement_rename]

def path {m} (w a f A c T R E K H x u y o : Fin m) (v : Fin 6 → Fin m) : Formula m :=
  (SyntaxCodedMixedTermSyntax.substituted w (v 3) (v 5) a f A f x u).conj
    ((SyntaxCodedMixedTermSyntax.substituted w K H A f c T u y).conj
      (SyntaxCodedMixedTermSyntax.substituted w R E a f c T x o))

derive_rename path {m l} (w a f A c T R E K H x u y o : Fin m) (v : Fin 6 → Fin m) (r : Fin m → Fin l) by
  simp only [path, Formula.rename, SyntaxCodedMixedTermSyntax.substituted_rename]

private structure Inputs {m} (Γ : Context m) (w z a f T A c R S K H j head E N Nraw x u y o : Fin m) (v : Fin 6 → Fin m) : Prop where
  zf : ZFContext.Evidence Γ
  hf : Derives Γ (frame w z a f T A c R S K H j head E)
  hc : Derives Γ (ForcingConditionRebind.data w a f A j N Nraw v)
  hp : Derives Γ (path w a f A c T R E K H x u y o v)

private theorem Inputs.add {m} {Γ : Context m} {w z a f T A c R S K H j head E N Nraw x u y o : Fin m} {v : Fin 6 → Fin m}
    (h : Inputs Γ w z a f T A c R S K H j head E N Nraw x u y o v) (B : Formula m) :
    Inputs (Context.add B Γ) w z a f T A c R S K H j head E N Nraw x u y o v :=
  ⟨ZFContext.add h.zf B, SourceLogic.add h.hf B, SourceLogic.add h.hc B, SourceLogic.add h.hp B⟩

private theorem Inputs.in_body {m n} {Γ : Context m} {w z a f T A c R S K H j head E N Nraw x u y o : Fin m} {v : Fin 6 → Fin m}
    (h : Inputs Γ w z a f T A c R S K H j head E N Nraw x u y o v) (B : Formula (m+n)) :
    Inputs (Context.add B (raisedContext n Γ)) (old n w) (old n z) (old n a) (old n f) (old n T) (old n A) (old n c) (old n R) (old n S) (old n K) (old n H) (old n j) (old n head) (old n E) (old n N) (old n Nraw) (old n x) (old n u) (old n y) (old n o) (fun i => old n (v i)) :=
  ⟨HornBinderRules.zf_body n h.zf B,
    of_eq (frame_rename w z a f T A c R S K H j head E (old n)) (HornBinderRules.under_body n h.hf B),
    of_eq (ForcingConditionRebind.data_rename w a f A j N Nraw v (old n)) (HornBinderRules.under_body n h.hc B),
    of_eq (path_rename w a f A c T R E K H x u y o v (old n)) (HornBinderRules.under_body n h.hp B)⟩

private theorem Inputs.hw {m} {Γ : Context m} {w z a f T A c R S K H j head E N Nraw x u y o : Fin m} {v : Fin 6 → Fin m}
    (h : Inputs Γ w z a f T A c R S K H j head E N Nraw x u y o v) : Derives Γ (omega w) := .conjL h.hf
private theorem Inputs.zero {m} {Γ : Context m} {w z a f T A c R S K H j head E N Nraw x u y o : Fin m} {v : Fin 6 → Fin m}
    (h : Inputs Γ w z a f T A c R S K H j head E N Nraw x u y o v) : Derives Γ (empty z) := .conjL (.conjR h.hf)
private theorem Inputs.lift {m} {Γ : Context m} {w z a f T A c R S K H j head E N Nraw x u y o : Fin m} {v : Fin 6 → Fin m}
    (h : Inputs Γ w z a f T A c R S K H j head E N Nraw x u y o v) : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a f z T A c K H) := .conjL (.conjR (.conjR (.conjR h.hf)))
private theorem Inputs.head {m} {Γ : Context m} {w z a f T A c R S K H j head E N Nraw x u y o : Fin m} {v : Fin 6 → Fin m}
    (h : Inputs Γ w z a f T A c R S K H j head E N Nraw x u y o v) : Derives Γ (SyntaxMixedImageHead.head w c T z head) := .conjL (.conjR (.conjR (.conjR (.conjR h.hf))))
private theorem Inputs.direct {m} {Γ : Context m} {w z a f T A c R S K H j head E N Nraw x u y o : Fin m} {v : Fin 6 → Fin m}
    (h : Inputs Γ w z a f T A c R S K H j head E N Nraw x u y o v) : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R E a f c T x o) := .conjR (.conjR h.hp)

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
