import PPAC.Migration.ForcingCodeTotal
import PPAC.Migration.Internal.FormulaCodeCaseLogic

/-! Determinism of the concrete pinned forcing-code dispatch. The only extra
premise is an object formula asserting functionality of earlier history reads.
The following recursive-uniqueness consumer must discharge that premise by
internal code induction; this module alone is not global uniqueness or Con.
All witnesses are internal, and no output is selected in Lean. -/
namespace PPAC.Migration.ForcingCodeStepUnique
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384
private def negativeData {k m} (R : Source.Formula (k+2)) (_H : Source.Formula (k+1)) (w z f j a A _B _C h n Q x X : Fin m) : Formula m :=
  (FormulaCodeRecursiveSyntax.singleFields 4 false w a z x n).conj
    ((ForcingCodeStep.read w h x a f X).conj (ForcingNegCode.compiled R w a A f j X Q))
private def negativeBody {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m) : Formula (m+2) :=
  negativeData R H (old 2 w) (old 2 z) (old 2 f) (old 2 j) (old 2 a) (old 2 A) (old 2 B) (old 2 C) (old 2 h) (old 2 n) (old 2 Q) (slot 2 0) (slot 2 1)

private theorem negative_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (arity label : Nat) (hne : label ≠ 4)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor arity label w xs n))
    (hb : Derives Γ (ForcingCodeStep.negative R H w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 2, hT : T := negativeBody R H w z f j a A B C h n Q from hb in Δ : Γ
  exact SyntaxConstructors.disjoint (HornBinderRules.zf_body 2 hZ T) arity 1 label 4 hne
    (old 2 w) (fun i => old 2 (xs i)) (fun _ => slot 2 0) (old 2 n)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T))
    (of_eq (SyntaxNodeSyntax.constructor_rename arity label w xs n (old 2)) (HornBinderRules.under_body 2 hc T)) (.conjL (.conjL hT))

private theorem negative_atomic_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (SyntaxAtomSyntax.atomic w a z n))
    (hb : Derives Γ (ForcingCodeStep.negative R H w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 2, hT : T := negativeBody R H w z f j a A B C h n Q from hb in Δ : Γ
  exact FormulaCodeCaseLogic.atomic_conflict (HornBinderRules.zf_body 2 hZ T) 1 4
    (by decide) (by decide) (by decide) (by decide) (old 2 w) (old 2 a) (old 2 z) (old 2 n) (fun _ => slot 2 0)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T)) (.conjL (.conjL hT))
    (of_eq (SyntaxAtomSyntax.atomic_rename w a z n (old 2)) (HornBinderRules.under_body 2 ha T))
private def universalData {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x X : Fin m) : Formula m :=
  (FormulaCodeRecursiveSyntax.singleFields 9 true w a z x n).conj
    ((ForcingCodeStep.read w h x A f X).conj (ForcingLogicalCode.universal R H w a A B C f j X Q))
private def universalBody {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m) : Formula (m+2) :=
  universalData R H (old 2 w) (old 2 z) (old 2 f) (old 2 j) (old 2 a) (old 2 A) (old 2 B) (old 2 C) (old 2 h) (old 2 n) (old 2 Q) (slot 2 0) (slot 2 1)

private theorem universal_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (arity label : Nat) (hne : label ≠ 9)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor arity label w xs n))
    (hb : Derives Γ (ForcingCodeStep.universal R H w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 2, hT : T := universalBody R H w z f j a A B C h n Q from hb in Δ : Γ
  exact SyntaxConstructors.disjoint (HornBinderRules.zf_body 2 hZ T) arity 1 label 9 hne
    (old 2 w) (fun i => old 2 (xs i)) (fun _ => slot 2 0) (old 2 n)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T))
    (of_eq (SyntaxNodeSyntax.constructor_rename arity label w xs n (old 2)) (HornBinderRules.under_body 2 hc T)) (.conjL (.conjL hT))

private theorem universal_atomic_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (SyntaxAtomSyntax.atomic w a z n))
    (hb : Derives Γ (ForcingCodeStep.universal R H w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 2, hT : T := universalBody R H w z f j a A B C h n Q from hb in Δ : Γ
  exact FormulaCodeCaseLogic.atomic_conflict (HornBinderRules.zf_body 2 hZ T) 1 9
    (by decide) (by decide) (by decide) (by decide) (old 2 w) (old 2 a) (old 2 z) (old 2 n) (fun _ => slot 2 0)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T)) (.conjL (.conjL hT))
    (of_eq (SyntaxAtomSyntax.atomic_rename w a z n (old 2)) (HornBinderRules.under_body 2 ha T))
private def existentialData {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x X : Fin m) : Formula m :=
  (FormulaCodeRecursiveSyntax.singleFields 10 true w a z x n).conj
    ((ForcingCodeStep.read w h x A f X).conj (ForcingExistCode.compiled R H w a A B C f j X Q))
private def existentialBody {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m) : Formula (m+2) :=
  existentialData R H (old 2 w) (old 2 z) (old 2 f) (old 2 j) (old 2 a) (old 2 A) (old 2 B) (old 2 C) (old 2 h) (old 2 n) (old 2 Q) (slot 2 0) (slot 2 1)

private theorem existential_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (arity label : Nat) (hne : label ≠ 10)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor arity label w xs n))
    (hb : Derives Γ (ForcingCodeStep.existential R H w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 2, hT : T := existentialBody R H w z f j a A B C h n Q from hb in Δ : Γ
  exact SyntaxConstructors.disjoint (HornBinderRules.zf_body 2 hZ T) arity 1 label 10 hne
    (old 2 w) (fun i => old 2 (xs i)) (fun _ => slot 2 0) (old 2 n)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T))
    (of_eq (SyntaxNodeSyntax.constructor_rename arity label w xs n (old 2)) (HornBinderRules.under_body 2 hc T)) (.conjL (.conjL hT))

private theorem existential_atomic_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (SyntaxAtomSyntax.atomic w a z n))
    (hb : Derives Γ (ForcingCodeStep.existential R H w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 2, hT : T := existentialBody R H w z f j a A B C h n Q from hb in Δ : Γ
  exact FormulaCodeCaseLogic.atomic_conflict (HornBinderRules.zf_body 2 hZ T) 1 10
    (by decide) (by decide) (by decide) (by decide) (old 2 w) (old 2 a) (old 2 z) (old 2 n) (fun _ => slot 2 0)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T)) (.conjL (.conjL hT))
    (of_eq (SyntaxAtomSyntax.atomic_rename w a z n (old 2)) (HornBinderRules.under_body 2 ha T))
private def binaryBody {k m} (kind : Fin 4) (R : Source.Formula (k+2)) (w z f j a A B C h n Q : Fin m) : Formula (m+4) :=
  ForcingCodeStep.binaryData kind R (old 4 w) (old 4 z) (old 4 f) (old 4 j) (old 4 a) (old 4 A) (old 4 B) (old 4 C) (old 4 h) (old 4 n) (old 4 Q) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)

private theorem binary_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (arity label : Nat) (hne : label ≠ SyntaxLogicalSyntax.binaryTag kind)
    (R : Source.Formula (k+2)) (w z f j a A B C h n Q : Fin m) (xs : Fin arity → Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor arity label w xs n))
    (hb : Derives Γ (ForcingCodeStep.binary kind R w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 4, hT : T := binaryBody kind R w z f j a A B C h n Q from hb in Δ : Γ
  exact SyntaxConstructors.disjoint (HornBinderRules.zf_body 4 hZ T) arity 2 label (SyntaxLogicalSyntax.binaryTag kind) hne
    (old 4 w) (fun i => old 4 (xs i)) (SyntaxAtomSyntax.two (slot 4 0) (slot 4 1)) (old 4 n)
    (of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw T))
    (of_eq (SyntaxNodeSyntax.constructor_rename arity label w xs n (old 4)) (HornBinderRules.under_body 4 hc T)) (.conjL (.conjL hT))

private theorem binary_atomic_reject {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (R : Source.Formula (k+2)) (w z f j a A B C h n Q : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (SyntaxAtomSyntax.atomic w a z n))
    (hb : Derives Γ (ForcingCodeStep.binary kind R w z f j a A B C h n Q)) : Derives Γ .bot := by
  obtain_objects 4, hT : T := binaryBody kind R w z f j a A B C h n Q from hb in Δ : Γ
  have h0 : SyntaxLogicalSyntax.binaryTag kind ≠ 0 := (by exact (show ∀ i : Fin 4, SyntaxLogicalSyntax.binaryTag i ≠ 0 by decide) kind)
  have h1 : SyntaxLogicalSyntax.binaryTag kind ≠ 1 := (by exact (show ∀ i : Fin 4, SyntaxLogicalSyntax.binaryTag i ≠ 1 by decide) kind)
  have h2 : SyntaxLogicalSyntax.binaryTag kind ≠ 2 := (by exact (show ∀ i : Fin 4, SyntaxLogicalSyntax.binaryTag i ≠ 2 by decide) kind)
  have h3 : SyntaxLogicalSyntax.binaryTag kind ≠ 3 := (by exact (show ∀ i : Fin 4, SyntaxLogicalSyntax.binaryTag i ≠ 3 by decide) kind)
  exact FormulaCodeCaseLogic.atomic_conflict (HornBinderRules.zf_body 4 hZ T) 2 (SyntaxLogicalSyntax.binaryTag kind) h0 h1 h2 h3
    (old 4 w) (old 4 a) (old 4 z) (old 4 n) (SyntaxAtomSyntax.two (slot 4 0) (slot 4 1))
    (of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw T)) (.conjL (.conjL hT))
    (of_eq (SyntaxAtomSyntax.atomic_rename w a z n (old 4)) (HornBinderRules.under_body 4 ha T))
theorem select_atomicFor {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxAtomSyntax.atomic w a z n))
    (hs : Derives Γ (ForcingCodeStep.casesFor φ R H w z f j a A B C h n Q)) : Derives Γ ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q)) := by
  have h_atomic : Derives Γ (((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q)).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .hyp (Or.inl rfl)
  have h_negative : Derives Γ ((ForcingCodeStep.negative R H w z f j a A B C h n Q).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .botE (negative_atomic_reject (ZFContext.add hZ _) R H w z f j a A B C h n Q (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  have h_b0 : Derives Γ ((ForcingCodeStep.binary 0 R w z f j a A B C h n Q).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .botE (binary_atomic_reject (ZFContext.add hZ _) 0 R w z f j a A B C h n Q (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  have h_b1 : Derives Γ ((ForcingCodeStep.binary 1 R w z f j a A B C h n Q).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .botE (binary_atomic_reject (ZFContext.add hZ _) 1 R w z f j a A B C h n Q (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  have h_b2 : Derives Γ ((ForcingCodeStep.binary 2 R w z f j a A B C h n Q).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .botE (binary_atomic_reject (ZFContext.add hZ _) 2 R w z f j a A B C h n Q (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  have h_b3 : Derives Γ ((ForcingCodeStep.binary 3 R w z f j a A B C h n Q).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .botE (binary_atomic_reject (ZFContext.add hZ _) 3 R w z f j a A B C h n Q (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  have h_universal : Derives Γ ((ForcingCodeStep.universal R H w z f j a A B C h n Q).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .botE (universal_atomic_reject (ZFContext.add hZ _) R H w z f j a A B C h n Q (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  have h_existential : Derives Γ ((ForcingCodeStep.existential R H w z f j a A B C h n Q).imp ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q))) := by
    apply Derives.impI
    exact .botE (existential_atomic_reject (ZFContext.add hZ _) R H w z f j a A B C h n Q (add hw _) (add hc _) (.hyp (Or.inl rfl)))
  exact .impE (FormulaCodeCaseLogic.disj_imp h_atomic (FormulaCodeCaseLogic.disj_imp h_negative (FormulaCodeCaseLogic.disj_imp h_b0 (FormulaCodeCaseLogic.disj_imp h_b1 (FormulaCodeCaseLogic.disj_imp h_b2 (FormulaCodeCaseLogic.disj_imp h_b3 (FormulaCodeCaseLogic.disj_imp h_universal h_existential))))))) hs

/-- Tags 4 through 10 correspond in order to negation, the four binary
connectives, and the two quantifiers. Atomic formulas are handled separately. -/
private def connective {k m} (R : Source.Formula (k+2)) (H : Source.Formula (k+1))
    (w z f j a A B C h n Q : Fin m) (i : Fin 7) : Formula m :=
  [ForcingCodeStep.negative R H w z f j a A B C h n Q,
   ForcingCodeStep.binary 0 R w z f j a A B C h n Q,
   ForcingCodeStep.binary 1 R w z f j a A B C h n Q,
   ForcingCodeStep.binary 2 R w z f j a A B C h n Q,
   ForcingCodeStep.binary 3 R w z f j a A B C h n Q,
   ForcingCodeStep.universal R H w z f j a A B C h n Q,
   ForcingCodeStep.existential R H w z f j a A B C h n Q].get i

private theorem select_connective {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k)
    (hZ : ZFContext.Evidence Γ) (i : Fin 7) (arity : Nat)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m)
    (xs : Fin arity → Fin m) (hw : Derives Γ (omega w))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor arity (4 + i.val) w xs n))
    (hs : Derives Γ (ForcingCodeStep.casesFor φ R H w z f j a A B C h n Q)) :
    Derives Γ (connective R H w z f j a A B C h n Q i) := by
  let branch := connective R H w z f j a A B C h n Q
  let select := SourceLogic.select_tag (Γ := Γ) branch i
  have atom : Derives Γ (((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiledFor φ w a z n Q)).imp
      (branch i)) := by
    apply Derives.impI
    exact .botE (FormulaCodeCaseLogic.atomic_conflict (ZFContext.add hZ _) arity (4 + i.val)
      (by omega) (by omega) (by omega) (by omega) w a z n xs (add hw _) (add hc _) (.conjL (.hyp (Or.inl rfl))))
  have neg := select 0 fun hne hp =>
    negative_reject (ZFContext.add hZ _) arity (4 + i.val) (by omega)
      R H w z f j a A B C h n Q xs (add hw _) (add hc _) hp
  have b0 := select 1 fun hne hp =>
    binary_reject (ZFContext.add hZ _) 0 arity (4 + i.val) (by unfold SyntaxLogicalSyntax.binaryTag; omega)
      R w z f j a A B C h n Q xs (add hw _) (add hc _) hp
  have b1 := select 2 fun hne hp =>
    binary_reject (ZFContext.add hZ _) 1 arity (4 + i.val) (by unfold SyntaxLogicalSyntax.binaryTag; omega)
      R w z f j a A B C h n Q xs (add hw _) (add hc _) hp
  have b2 := select 3 fun hne hp =>
    binary_reject (ZFContext.add hZ _) 2 arity (4 + i.val) (by unfold SyntaxLogicalSyntax.binaryTag; omega)
      R w z f j a A B C h n Q xs (add hw _) (add hc _) hp
  have b3 := select 4 fun hne hp =>
    binary_reject (ZFContext.add hZ _) 3 arity (4 + i.val) (by unfold SyntaxLogicalSyntax.binaryTag; omega)
      R w z f j a A B C h n Q xs (add hw _) (add hc _) hp
  have all := select 5 fun hne hp =>
    universal_reject (ZFContext.add hZ _) arity (4 + i.val) (by omega)
      R H w z f j a A B C h n Q xs (add hw _) (add hc _) hp
  have ex := select 6 fun hne hp =>
    existential_reject (ZFContext.add hZ _) arity (4 + i.val) (by omega)
      R H w z f j a A B C h n Q xs (add hw _) (add hc _) hp
  exact .impE (FormulaCodeCaseLogic.disj_imp atom (FormulaCodeCaseLogic.disj_imp neg
    (FormulaCodeCaseLogic.disj_imp b0 (FormulaCodeCaseLogic.disj_imp b1
    (FormulaCodeCaseLogic.disj_imp b2 (FormulaCodeCaseLogic.disj_imp b3
    (FormulaCodeCaseLogic.disj_imp all ex))))))) hs

theorem select_negativeFor {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 4 w (fun _ => x) n))
    (hs : Derives Γ (ForcingCodeStep.casesFor φ R H w z f j a A B C h n Q)) : Derives Γ (ForcingCodeStep.negative R H w z f j a A B C h n Q) :=
  select_connective φ hZ 0 1 R H w z f j a A B C h n Q (fun _ => x) hw hc hs

theorem select_universalFor {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 9 w (fun _ => x) n))
    (hs : Derives Γ (ForcingCodeStep.casesFor φ R H w z f j a A B C h n Q)) : Derives Γ (ForcingCodeStep.universal R H w z f j a A B C h n Q) :=
  select_connective φ hZ 5 1 R H w z f j a A B C h n Q (fun _ => x) hw hc hs

theorem select_existentialFor {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 10 w (fun _ => x) n))
    (hs : Derives Γ (ForcingCodeStep.casesFor φ R H w z f j a A B C h n Q)) : Derives Γ (ForcingCodeStep.existential R H w z f j a A B C h n Q) :=
  select_connective φ hZ 6 1 R H w z f j a A B C h n Q (fun _ => x) hw hc hs

theorem select_atomic {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxAtomSyntax.atomic w a z n))
    (hs : Derives Γ (ForcingCodeStep.cases R H w z f j a A B C h n Q)) : Derives Γ ((SyntaxAtomSyntax.atomic w a z n).conj (ForcingAtomCode.compiled R w a z n Q)) :=
  select_atomicFor (ForcingAtomCode.originalTemplates R) hZ R H w z f j a A B C h n Q hw hc hs

theorem select_negative {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 4 w (fun _ => x) n))
    (hs : Derives Γ (ForcingCodeStep.cases R H w z f j a A B C h n Q)) : Derives Γ (ForcingCodeStep.negative R H w z f j a A B C h n Q) :=
  select_negativeFor (ForcingAtomCode.originalTemplates R) hZ R H w z f j a A B C h n Q x hw hc hs

theorem select_universal {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 9 w (fun _ => x) n))
    (hs : Derives Γ (ForcingCodeStep.cases R H w z f j a A B C h n Q)) : Derives Γ (ForcingCodeStep.universal R H w z f j a A B C h n Q) :=
  select_universalFor (ForcingAtomCode.originalTemplates R) hZ R H w z f j a A B C h n Q x hw hc hs

theorem select_existential {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 10 w (fun _ => x) n))
    (hs : Derives Γ (ForcingCodeStep.cases R H w z f j a A B C h n Q)) : Derives Γ (ForcingCodeStep.existential R H w z f j a A B C h n Q) :=
  select_existentialFor (ForcingAtomCode.originalTemplates R) hZ R H w z f j a A B C h n Q x hw hc hs
/-- Expose the already proved exact branch selectors to the actual compiler
computation laws; no branch-disjointness proof is repeated. -/
theorem select_binaryFor {k m} {Γ : Context m} (φ : ForcingAtomCode.Templates k) (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x y : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (hs : Derives Γ (ForcingCodeStep.casesFor φ R H w z f j a A B C h n Q)) :
    Derives Γ (ForcingCodeStep.binary kind R w z f j a A B C h n Q) := by
  have cases : kind = 0 ∨ kind = 1 ∨ kind = 2 ∨ kind = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact select_connective φ hZ 1 2 R H w z f j a A B C h n Q (SyntaxAtomSyntax.two x y) hw hc hs
  · exact select_connective φ hZ 2 2 R H w z f j a A B C h n Q (SyntaxAtomSyntax.two x y) hw hc hs
  · exact select_connective φ hZ 3 2 R H w z f j a A B C h n Q (SyntaxAtomSyntax.two x y) hw hc hs
  · exact select_connective φ hZ 4 2 R H w z f j a A B C h n Q (SyntaxAtomSyntax.two x y) hw hc hs

theorem select_binary {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (R : Source.Formula (k+2)) (H : Source.Formula (k+1)) (w z f j a A B C h n Q x y : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (hs : Derives Γ (ForcingCodeStep.cases R H w z f j a A B C h n Q)) :
    Derives Γ (ForcingCodeStep.binary kind R w z f j a A B C h n Q) :=
  select_binaryFor (ForcingAtomCode.originalTemplates R) hZ kind R H w z f j a A B C h n Q x y hw hc hs

end PPAC.Migration.ForcingCodeStepUnique
