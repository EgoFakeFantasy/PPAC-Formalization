import PPAC.Migration.Internal.SyntaxAtomSyntax

/-! 原子式见证的原exE消去、三槽提升及对象等词传输。 -/
namespace PPAC.Migration.Internal.SyntaxAtomLogic
open Source SourceAlgebra SourceLogic SyntaxAtomSyntax SyntaxTermSyntax

theorem under_three {m} {Γ : Context m} {p : Formula m} (hp : Derives Γ p) (q : Formula (m+3)) :
    Derives (Context.add q (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ)))) p.raise.raise.raise :=
  .weaken (fun _ h => Or.inr h) (.rename Fin.castSucc (.rename Fin.castSucc (.rename Fin.castSucc hp)))

theorem zf_under_three {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (q : Formula (m+3)) :
    ZFContext.Evidence (Context.add q (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ)))) :=
  ZFContext.add (ZFContext.rename (ZFContext.rename (ZFContext.rename hZ Fin.castSucc) Fin.castSucc) Fin.castSucc) q

object_subst_rule term_output_subst for term () [w b f x] along x => y using he ht

object_subst_rule zeroScalar_output_subst for zeroScalar () [w x] along x => y using he ht

theorem intro_member {m} {Γ : Context m} (w b f s x y n : Fin m) (hd : Derives Γ (memberAt w b f s x y n)) : Derives Γ (membership w b f n) := by
  have hx : Derives Γ (term w b f x) := .conjL (.conjR (.conjL hd))
  apply Derives.conjI (Derives.conjL hx)
  supply_objects [s, x, y]
  simpa only [memberBody, Formula.instantiate, memberAt_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

theorem intro_equality {m} {Γ : Context m} (w b f x y n : Fin m) (hd : Derives Γ (equalAt w b f x y n)) : Derives Γ (equality w b f n) := by
  have hx : Derives Γ (term w b f x) := .conjL (.conjL hd)
  apply Derives.conjI (Derives.conjL hx)
  supply_objects [x, y]
  simpa only [equalBody, Formula.instantiate, equalAt_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hd

theorem eliminate_member {m} {Γ : Context m} (w b f n : Fin m) (q : Formula m) (hm : Derives Γ (membership w b f n))
    (hc : Derives (Context.add (memberBody w b f n) (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ)))) q.raise.raise.raise) : Derives Γ q := by
  apply Derives.exE (Derives.conjR hm)
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 2 using hc

theorem eliminate_equality {m} {Γ : Context m} (w b f n : Fin m) (q : Formula m) (hm : Derives Γ (equality w b f n))
    (hc : Derives (Context.add (equalBody w b f n) (Context.image Formula.raise (Context.image Formula.raise Γ))) q.raise.raise) : Derives Γ q := by
  apply Derives.exE (Derives.conjR hm)
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 1 using hc
end PPAC.Migration.Internal.SyntaxAtomLogic
