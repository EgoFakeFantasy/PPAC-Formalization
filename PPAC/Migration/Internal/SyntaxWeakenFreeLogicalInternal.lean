import PPAC.Migration.Internal.SyntaxWeakenFreeLogical

/-! 弱化逻辑构造律的全部映射码见证在对象存在量词内取得及消去。 -/
namespace PPAC.Migration.Internal.SyntaxWeakenFreeLogicalInternal
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax
open SyntaxWeakenFreeSyntax (weakened weakened_rename)
open SyntaxIdentityMapSyntax (identityCode identityCode_rename)
open SyntaxFreeShiftSyntax (shiftCode shiftCode_rename)
open SyntaxLogicalSyntax (singleCode singleCode_rename binaryCode binaryCode_rename quantifierTag)
attribute [local irreducible] NaturalRecursionSyntax.matrix

def codeBody {m} (w a b B : Fin m) : Formula (m+2) :=
  (identityCode w.castSucc.castSucc a.castSucc.castSucc (Fin.last m).castSucc).conj
    (shiftCode w.castSucc.castSucc b.castSucc.castSucc B.castSucc.castSucc (Fin.last (m+1)))

def actualCodes {m} (w a b B : Fin m) : Formula m := .ex (.ex (codeBody w a b B))

derive_rename actualCodes {m k} (w a b B) with ρ using
  [codeBody, Formula.rename, identityCode_rename, shiftCode_rename, Formula.liftRen, Fin.lastCases_last,
   Fin.lastCases_castSucc]

theorem actual_codes_exists {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b B : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (hB : Derives Γ (successor B b)) : Derives Γ (actualCodes w a b B) := by
  obtain_object R from (SyntaxIdentityCode.exists_code hZ w a hw ha) in Ξ : Γ
  have hs : Derives Ξ (SyntaxFreeShiftSyntax.existsCode w.castSucc b.castSucc B.castSucc) :=
    of_eq (SyntaxFreeShiftSyntax.existsCode_rename w b B Fin.castSucc)
      (under (SyntaxFreeShiftCode.exists_code hZ w b B hw hb hB) R)
  obtain_object hs2 : S from hs in Δ : Ξ
  have hr : Derives Ξ R := .hyp (Or.inl rfl)
  carry_facts Δ via (under · S) with [hr ⇒ hr2 normalize [R, Formula.raise, identityCode_rename]]
  have ho : Derives Δ (raised_coords% actualCodes 2 (w a b B)) := by
    apply Derives.exI (Fin.last m).castSucc
    apply Derives.exI (Fin.last (m+1))
    simp only [codeBody, Formula.instantiate, Formula.rename, identityCode_rename, shiftCode_rename,
      Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    exact .conjI hr2 hs2
  exact of_eq (by simp only [Formula.raise, actualCodes_rename]) ho

theorem actual_codes_elim {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b B : Fin m) (P : Formula m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w))
    (hB : Derives Γ (successor B b))
    (hc : Derives (Context.add (codeBody w a b B)
      (Context.image Formula.raise (Context.image Formula.raise Γ))) P.raise.raise) : Derives Γ P :=
  SyntaxRenameBinders.eliminate_2 (codeBody w a b B) P
    (actual_codes_exists hZ w a b B hw ha hb hB) hc

theorem binary_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w a b B n q x y X Y : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hB : Derives Γ (successor B b))
    (hn : Derives Γ (binaryCode kind w x y n)) (hq : Derives Γ (binaryCode kind w X Y q)) :
    Derives Γ ((weakened w a b B n q).iff ((weakened w a b B x X).conj (weakened w a b B y Y))) := by
  let C := codeBody w a b B
  let Δ := Context.add C (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply actual_codes_elim hZ w a b B _ hw ha hb hB
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ C
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  carry_facts Δ via (SyntaxRenameBinders.under_2 · C) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename],
    hn ⇒ hn2 normalize [Formula.raise, binaryCode_rename], hq ⇒ hq2 normalize [Formula.raise, binaryCode_rename]]
  close_raised [Formula.iff, Formula.rename, weakened_rename] using raised_coords% (SyntaxWeakenFreeLogical.binary_iff hZ2 kind) 2 (w a b B n q x y X Y)
    (Fin.last m).castSucc (Fin.last (m+1)) hw2 (.conjL hC) (.conjR hC) hn2 hq2

theorem quantified_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (universal : Bool)
    (w a b B n q x X u : Fin m) (hw : Derives Γ (omega w))
    (ha : Derives Γ (.mem a w)) (hb : Derives Γ (.mem b w)) (hB : Derives Γ (successor B b))
    (hu : Derives Γ (successor u a))
    (hn : Derives Γ (singleCode (quantifierTag universal) w x n))
    (hq : Derives Γ (singleCode (quantifierTag universal) w X q)) :
    Derives Γ ((weakened w a b B n q).iff (weakened w u b B x X)) := by
  let C := codeBody w a b B
  let Δ := Context.add C (Context.image Formula.raise (Context.image Formula.raise Γ))
  apply actual_codes_elim hZ w a b B _ hw ha hb hB
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ C
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  carry_facts Δ via (SyntaxRenameBinders.under_2 · C) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename],
    hu ⇒ hu2 normalize [Formula.raise, successor_rename], hn ⇒ hn2 normalize [Formula.raise, singleCode_rename],
    hq ⇒ hq2 normalize [Formula.raise, singleCode_rename]]
  have huN := OmegaStructureAlgebra.successor_member w.castSucc.castSucc u.castSucc.castSucc a.castSucc.castSucc
    (ZFContext.arithmetic hZ2).base.extensionality hw2 (SyntaxRenameBinders.under_2 ha C) hu2
  obtain_object hL : L from (SyntaxIdentityCode.exists_code hZ2 w.castSucc.castSucc u.castSucc.castSucc hw2 huN) in Ξ : Δ
  have hZ3 := ZFContext.under hZ2 L
  move_facts (under · L) with [hw2 => hw3, hu2 => hu3 : successor_rename, hn2 => hn3 : singleCode_rename,
    hq2 => hq3 : singleCode_rename]
  have hr3 : Derives Ξ (identityCode w.castSucc.castSucc.castSucc a.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc) :=
    of_eq (identityCode_rename _ _ _ Fin.castSucc) (under (.conjL hC) L)
  have hs3 : Derives Ξ (shiftCode w.castSucc.castSucc.castSucc b.castSucc.castSucc.castSucc B.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc) :=
    of_eq (shiftCode_rename _ _ _ _ Fin.castSucc) (under (.conjR hC) L)
  close_raised [Formula.iff, Formula.rename, weakened_rename] using raised_coords% (SyntaxWeakenFreeLogical.quantified_iff hZ3 universal) 3 (w a b B n q x X)
    (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc u.castSucc.castSucc.castSucc (Fin.last (m+2))
    hw3 hr3 hs3 hu3 hL hn3 hq3

end PPAC.Migration.Internal.SyntaxWeakenFreeLogicalInternal
