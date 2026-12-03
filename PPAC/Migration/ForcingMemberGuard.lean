import PPAC.Migration.ForcingGuardCode
import PPAC.Migration.ForcingFormulaAtoms
import PPAC.Migration.Internal.SyntaxForestFieldValues
import PPAC.Migration.Internal.SyntaxVariableImagePoint

/-! The ACTUAL member guard compiler has exactly the original condition term
and the original P free slot. All original compiler/quotation/atom witnesses
are eliminated in the object theory. This does not assert guard truth. -/
namespace PPAC.Migration.ForcingMemberGuard
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket (Tree leaf)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private theorem identity_converted_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f I S i Y : Fin m)
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f I))
    (hS : Derives Γ (IndexTermImageCodeSyntax.converted false w I S f a f))
    (hi : Derives Γ (Formula.mem i f)) (hY : Derives Γ (StructuralListFieldSyntax.field w S i Y)) :
    Derives Γ (SyntaxVariableSyntax.code false w i Y) := by
  obtain_objects 2, hE : E := IndexTermImageCodeSyntax.body false w I S f a f from hS in Δ : Γ
  have hZ2 := HornBinderRules.zf_body 2 hZ E
  have hI2 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w f I (old 2)) (HornBinderRules.under_body 2 hI E)
  have hY2 := of_eq (StructuralListFieldSyntax.field_rename w S i Y (old 2)) (HornBinderRules.under_body 2 hY E)
  have hi2 := HornBinderRules.under_body 2 hi E
  have hdiag := SyntaxIdentityCode.at_graph hZ2 (old 2 w) (old 2 f) (old 2 I) (slot 2 0) hI2 (.conjL hE)
  have hedge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges (old 2 w) (slot 2 1) (old 2 f) (old 2 a) (old 2 f) (old 2 S) (old 2 i) (old 2 Y) (.conjR (.conjR hE)))) (.conjI hi2 hY2)
  have hv := Derives.impE (.conjL (SyntaxVariableImageGraph.edge_iff hZ2 false (old 2 w) (slot 2 0) (old 2 f) (old 2 a) (old 2 f) (slot 2 1) (old 2 i) (old 2 Y) (.conjL (.conjR hE)))) hedge
  obtain_object hB : B := SyntaxVariableImageSyntax.body false (old 2 w) (slot 2 0) (old 2 a) (old 2 f) (old 2 i) (old 2 Y)
    from hv in Ξ : Δ
  have hd3 := of_eq (SyntaxRenameTermIdentity.diagonal_rename (slot 2 0) Fin.castSucc) (under hdiag B)
  have heq := SyntaxRenameTermIdentity.diagonal_at (slot 2 0).castSucc (old 2 i).castSucc (Fin.last (m+2)) hd3 (.conjL hB)
  exact of_eq (by simp only [Formula.raise, SyntaxVariableSyntax.code_rename])
    (SyntaxVariableImagePoint.code_subst_index false (old 2 w).castSucc (Fin.last (m+2)) (old 2 Y).castSucc (old 2 i).castSucc (eq_symm heq) (.conjL (.conjR hB)))

theorem identity_field {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a f S i Y : Fin m)
    (hS : Derives Γ (ForcingAtomicCode.identityImages w a f S))
    (hi : Derives Γ (Formula.mem i f)) (hY : Derives Γ (StructuralListFieldSyntax.field w S i Y)) :
    Derives Γ (SyntaxVariableSyntax.code false w i Y) := by
  let B := (SyntaxIdentityMapSyntax.identityCode w.castSucc f.castSucc (Fin.last m)).conj
    (IndexTermImageCodeSyntax.converted false w.castSucc (Fin.last m) S.castSucc f.castSucc a.castSucc f.castSucc)
  let Δ := Context.add B (Context.image Formula.raise Γ)
  apply Derives.exE (p := B) hS
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hY1 := of_eq (StructuralListFieldSyntax.field_rename w S i Y Fin.castSucc) (under hY B)
  have hout := identity_converted_field (ZFContext.under hZ B) w.castSucc a.castSucc f.castSucc (Fin.last m) S.castSucc i.castSucc Y.castSucc
    (.conjL hB) (.conjR hB) (under hi B) hY1
  exact of_eq (SyntaxVariableSyntax.code_rename false w i Y Fin.castSucc).symm hout

def data {m} (w x q i sym Y : Fin m) : Formula m :=
  (SyntaxAtomSyntax.zeroScalar w sym).conj ((SyntaxVariableSyntax.code false w i Y).conj
    (SyntaxAtomSyntax.memberCode w sym x Y q))
theorem data_rename {m l} (w x q i sym Y : Fin m) (ρ : Fin m → Fin l) :
    (data w x q i sym Y).rename ρ = data (ρ w) (ρ x) (ρ q) (ρ i) (ρ sym) (ρ Y) := by
  simp only [data, Formula.rename, SyntaxAtomSyntax.zeroScalar_rename, SyntaxVariableSyntax.code_rename, SyntaxAtomSyntax.memberCode_rename]

end PPAC.Migration.ForcingMemberGuard
