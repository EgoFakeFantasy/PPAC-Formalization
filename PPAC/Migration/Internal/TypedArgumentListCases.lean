import PPAC.Migration.Internal.TypedArgumentListConstruction

/-! 有类型原列表的完整内部Nil/Cons分支公式；组件及前驱长度均由对象量词绑定。 -/
namespace PPAC.Migration.Internal.TypedArgumentListCases
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)

def nilCase {m} (w k a b n : Fin m) : Formula m :=
  (StructuralListSyntax.nilCode w n).conj ((empty k).conj (SyntaxTermSyntax.contexts w a b))

def consData {m} (w k a b n h t : Fin m) : Formula m :=
  ((Formula.mem h w).conj (.mem t w)).conj ((StructuralListSyntax.consCode w h t n).conj (TypedArgumentListElimination.consParts w k a b h t))

def consBody {m} (w k a b n : Fin m) : Formula (m+2) :=
  consData (old 2 w) (old 2 k) (old 2 a) (old 2 b) (old 2 n) (slot 2 0) (slot 2 1)

def consCase {m} (w k a b n : Fin m) : Formula m := existsMany 2 (consBody w k a b n)

def cases {m} (w k a b n : Fin m) : Formula m := (nilCase w k a b n).disj (consCase w k a b n)

derive_rename nilCase {m j} (w k a b n) with ρ using
  [Formula.rename, StructuralListSyntax.nilCode_rename, empty_rename, SyntaxTermSyntax.contexts_rename]

derive_rename consData {m j} (w k a b n h t) with ρ using
  [Formula.rename, StructuralListSyntax.consCode_rename, TypedArgumentListElimination.consParts_rename]

theorem consBody_lift {m j} (w k a b n : Fin m) (ρ : Fin m → Fin j) :
    (consBody w k a b n).rename (lift 2 ρ) = consBody (ρ w) (ρ k) (ρ a) (ρ b) (ρ n) := by
  simp only [consBody, consData_rename, lift_old, lift_slot]

derive_rename consCase {m j} (w k a b n) with ρ using [existsMany_rename, consBody_lift]

derive_rename cases {m j} (w k a b n) with ρ using [Formula.rename, nilCase_rename, consCase_rename]

theorem intro_cons {m} {Γ : Context m} (w k a b n h t : Fin m) (hd : Derives Γ (consData w k a b n h t)) :
    Derives Γ (consCase w k a b n) := by
  let env : Fin 2 → Fin m := Fin.cases h (fun _ => t)
  apply HornBinderRules.intro_many 2 (consBody w k a b n) env
  exact of_eq (by simp only [consBody, consData_rename, assign_old, assign_slot]; rfl) hd

theorem nil_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w k a b n : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (StructuralListSyntax.nilCode w n)) :
    Derives Γ ((SyntaxMixedImageCodeSyntax.termList w k a b n).iff ((empty k).conj (SyntaxTermSyntax.contexts w a b))) := by
  apply Derives.conjI
  · assume_object E : SyntaxMixedImageCodeSyntax.termList w k a b n with_fact hE
    exact .conjI (StructuralListLengthRules.nil_empty (ZFContext.add hZ E) w n k (add hw E) (add hn E) (.conjR (.conjL (.conjR (.conjR hE))))) (.conjL (.conjR hE))
  · apply Derives.impI
    have hE : Derives (Context.add ((empty k).conj (SyntaxTermSyntax.contexts w a b)) Γ) ((empty k).conj (SyntaxTermSyntax.contexts w a b)) := .hyp (Or.inl rfl)
    exact TypedArgumentListConstruction.nil_list (ZFContext.add hZ _) w k a b n (add hw _) (.conjL hE) (.conjR hE) (add hn _)

theorem forward {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w k a b n : Fin m)
    (hw : Derives Γ (omega w)) (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w k a b n)) : Derives Γ (cases w k a b n) := by
  have hd := StructuralListTraceInvert.valid_decomposition hZ w n hw (StructuralListLengthBasic.valid_of_length w n k (.conjR (.conjL (.conjR (.conjR hL)))))
  apply Derives.disjE hd
  · let E := StructuralListSyntax.nilCode w n
    have hE : Derives (Context.add E Γ) E := .hyp (Or.inl rfl)
    have he := Derives.impE (.conjL (nil_iff (ZFContext.add hZ E) w k a b n (add hw E) hE)) (add hL E)
    exact .disjL (.conjI hE he)
  · let E := StructuralListDecodeSyntax.tailCase w n
    let T := (StructuralListTraceSyntax.valid w.castSucc (Fin.last m)).conj (StructuralListTraceSyntax.step w.castSucc (Fin.last m) n.castSucc)
    let Δ := Context.add T (Context.image Formula.raise (Context.add E Γ))
    apply Derives.exE (p := T) (.hyp (Or.inl rfl))
    have hT : Derives Δ T := .hyp (Or.inl rfl)
    obtain_object S := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (StructuralListSyntax.consCode w.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc n.castSucc.castSucc)
      from (.conjR hT) in Ξ : Δ
    have hZ2 := ZFContext.under (ZFContext.under (ZFContext.add hZ E) T) S
    have hw2 : Derives Ξ (omega w.castSucc.castSucc) := of_eq (by simp only [Formula.raise, omega_rename]) (under (under (add hw E) T) S)
    have hL2 : Derives Ξ (SyntaxMixedImageCodeSyntax.termList w.castSucc.castSucc k.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc n.castSucc.castSucc) := of_eq (by simp only [Formula.raise, SyntaxMixedImageCodeSyntax.termList_rename]) (under (under (add hL E) T) S)
    have ht2 : Derives Ξ (.mem (Fin.last m).castSucc w.castSucc.castSucc) := under (StructuralListValidity.range _ _ (.conjL hT)) S
    have hS : Derives Ξ S := .hyp (Or.inl rfl)
    have hp := TypedArgumentListElimination.cons_parts hZ2 w.castSucc.castSucc k.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc n.castSucc.castSucc hw2 hL2 (.conjL hS) ht2 (.conjR hS)
    have ho : Derives Ξ (cases w.castSucc.castSucc k.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc n.castSucc.castSucc) := .disjR
      (intro_cons _ _ _ _ _ _ _ (.conjI (.conjI (.conjL hS) ht2) (.conjI (.conjR hS) hp)))
    simpa only [Formula.raise, cases_rename] using ho

end PPAC.Migration.Internal.TypedArgumentListCases
