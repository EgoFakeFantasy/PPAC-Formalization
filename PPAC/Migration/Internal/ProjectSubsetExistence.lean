import PPAC.Migration.Internal.ProjectSubsetFinish

/-! Actual subset template code exists with every intermediate code and scope internal. -/
namespace PPAC.Migration.Internal.ProjectSubsetExistence
open Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax ProjectSubsetSyntax
open SyntaxRenameQuerySyntax (of_eq)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem exists_output {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w b z x y : Fin m)
    (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hz : Derives Γ (empty z))
    (hx : Derives Γ (SyntaxTermSyntax.branch true w b x)) (hy : Derives Γ (SyntaxTermSyntax.branch true w b y)) :
    Derives Γ (existsOutput w b z x y) := by
  have hzW := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz
  obtain_object hK0 : K0 := (Formula.mem (Fin.last m) w.castSucc).conj (successor (Fin.last m) b.castSucc)
    from (Derives.impE (OmegaSyntax.step_at w b (.conjL hw)) hb) in Γ1 : Γ
  have hZ1 := ZFContext.under hZ K0
  have hw1 := of_eq (omega_rename w Fin.castSucc) (under hw K0)
  have hx1 : Derives Γ1 (SyntaxTermSyntax.branch true w.castSucc b.castSucc x.castSucc) := by
    simpa only [Formula.raise, SyntaxTermSyntax.branch_rename] using (under hx K0)
  obtain_object hK1 : K1 := (Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj (ProjectBoundShiftSyntax.shifted w.castSucc.castSucc x.castSucc.castSucc (Fin.last (m+1)))
    from (ProjectBoundShiftExistence.exists_output hZ1 w.castSucc b.castSucc x.castSucc hw1 hx1) in Γ2 : Γ1
  have hZ2 := ZFContext.under hZ1 K1
  have hw2 := of_eq (omega_rename w.castSucc Fin.castSucc) (under hw1 K1)
  have hy2 : Derives Γ2 (SyntaxTermSyntax.branch true w.castSucc.castSucc b.castSucc.castSucc y.castSucc.castSucc) := by
    simpa only [Formula.raise, SyntaxTermSyntax.branch_rename] using (under (under hy K0) K1)
  obtain_object hK2 : K2 := (Formula.mem (Fin.last (m+2)) w.castSucc.castSucc.castSucc).conj (ProjectBoundShiftSyntax.shifted w.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc (Fin.last (m+2)))
    from (ProjectBoundShiftExistence.exists_output hZ2 w.castSucc.castSucc b.castSucc.castSucc y.castSucc.castSucc hw2 hy2) in Γ3 : Γ2
  have hZ3 := ZFContext.under hZ2 K2
  have hw3 := of_eq (omega_rename w.castSucc.castSucc Fin.castSucc) (under hw2 K2)
  have hzW3 : Derives Γ3 (.mem z.castSucc.castSucc.castSucc w.castSucc.castSucc.castSucc) := by
    simpa only [Formula.raise, Formula.rename] using (under (under (under hzW K0) K1) K2)
  obtain_object hK3 : K3 := (Formula.mem (Fin.last (m+3)) w.castSucc.castSucc.castSucc.castSucc).conj (SyntaxVariableSyntax.code true w.castSucc.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)))
    from (SyntaxVariables.exists_code hZ3 true w.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc hw3 hzW3) in Γ4 : Γ3
  have hZ4 := ZFContext.under hZ3 K3
  have hw4 := of_eq (omega_rename w.castSucc.castSucc.castSucc Fin.castSucc) (under hw3 K3)
  obtain_object hK4 : K4 := (Formula.mem (Fin.last (m+4)) w.castSucc.castSucc.castSucc.castSucc.castSucc).conj (SyntaxAtomSyntax.zeroScalar w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4)))
    from (SyntaxConstructors.exists_constructor hZ4 0 0 w.castSucc.castSucc.castSucc.castSucc Fin.elim0 hw4 (Derives.eqRefl w.castSucc.castSucc.castSucc.castSucc)) in Γ5 : Γ4
  have hZ5 := ZFContext.under hZ4 K4
  have hw5 := of_eq (omega_rename w.castSucc.castSucc.castSucc.castSucc Fin.castSucc) (under hw4 K4)
  have h0 : Derives Γ5 (successor (Fin.last m).castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc) := by
    simpa only [Formula.raise, successor_rename] using (under (under (under (under (Derives.conjR hK0) K1) K2) K3) K4)
  have h1 : Derives Γ5 (ProjectBoundShiftSyntax.shifted w.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc.castSucc) := by
    simpa only [Formula.raise, ProjectBoundShiftSyntax.shifted_rename] using (under (under (under (Derives.conjR hK1) K2) K3) K4)
  have h2 : Derives Γ5 (ProjectBoundShiftSyntax.shifted w.castSucc.castSucc.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc.castSucc) := by
    simpa only [Formula.raise, ProjectBoundShiftSyntax.shifted_rename] using (under (under (Derives.conjR hK2) K3) K4)
  have h3 : Derives Γ5 (SyntaxVariableSyntax.code true w.castSucc.castSucc.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+3)).castSucc) := by
    simpa only [Formula.raise, SyntaxVariableSyntax.code_rename] using (under (Derives.conjR hK3) K4)
  have h4 : Derives Γ5 (SyntaxAtomSyntax.zeroScalar w.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (m+4))) := by
    simpa only [Formula.raise, SyntaxAtomSyntax.zeroScalar_rename] using (Derives.conjR hK4)
  let e : Fin 5 → Fin (m+5) := fun i => match i.val with
    | 0 => (Fin.last m).castSucc.castSucc.castSucc.castSucc | 1 => (Fin.last (m+1)).castSucc.castSucc.castSucc | 2 => (Fin.last (m+2)).castSucc.castSucc | 3 => (Fin.last (m+3)).castSucc | _ => (Fin.last (m+4))
  have hp : Derives Γ5 (ProjectSubsetFinish.prepared w.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc.castSucc.castSucc e) := .conjI h0 (.conjI h1 (.conjI h2 (.conjI h3 h4)))
  have ho := ProjectSubsetFinish.finish (Γ := Γ5) hZ5 w.castSucc.castSucc.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc.castSucc.castSucc z.castSucc.castSucc.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc.castSucc.castSucc y.castSucc.castSucc.castSucc.castSucc.castSucc e hw5 hp
  exact of_eq (by simp only [Formula.raise, existsOutput_rename]) ho

end PPAC.Migration.Internal.ProjectSubsetExistence
