import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMapCodeDecode

/-! 映射自然码的真实binder提升：实际原图和实际提升图均由对象存在量词保留。 -/
namespace PPAC.Migration.Internal.SyntaxMapLiftSyntax
open Source SourceAlgebra SourceLogic SyntaxMapCodeSyntax SyntaxIndexLiftSyntax

def body {m} (w a c k u v l : Fin m) : Formula (m+2) :=
  (encoded w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc k.castSucc.castSucc).conj
    ((lifted w.castSucc.castSucc (Fin.last m).castSucc a.castSucc.castSucc c.castSucc.castSucc
      u.castSucc.castSucc v.castSucc.castSucc (Fin.last (m+1))).conj
        (encoded w.castSucc.castSucc (Fin.last (m+1)) u.castSucc.castSucc v.castSucc.castSucc l.castSucc.castSucc))

source_relation codedLift {m n} (w a c k u v l : Fin m) via ρ := .ex (.ex (body w a c k u v l))
  naturality_by simp only [codedLift, body, Formula.rename, encoded_rename, lifted_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

source_relation existsLiftCode {m n} (w a c k u v : Fin m) via ρ := ⟪∃ x, codedLift(w, a, c, k, u, v, x)⟫

source_relation outputAt {m n} (w r a c u v l : Fin m) via ρ :=
  ⟪∃ x, lifted(w, r, a, c, u, v, x) ∧ encoded(w, x, u, v, l)⟫

theorem intro_lift {m} {Γ : Context m} (w r g a c k u v l : Fin m)
    (hk : Derives Γ (encoded w r a c k)) (hg : Derives Γ (lifted w r a c u v g))
    (hl : Derives Γ (encoded w g u v l)) : Derives Γ (codedLift w a c k u v l) := by
  supply_objects [r, g]
  simp only [body, Formula.instantiate, Formula.rename, encoded_rename, lifted_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact .conjI hk (.conjI hg hl)

theorem eliminate_lift {m} {Γ : Context m} (w a c k u v l : Fin m) (Q : Formula m)
    (he : Derives Γ (codedLift w a c k u v l))
    (hc : Derives (Context.add (body w a c k u v l) (Context.image Formula.raise (Context.image Formula.raise Γ))) Q.raise.raise) :
    Derives Γ Q := by
  apply Derives.exE he
  apply Derives.exE (.hyp (Or.inl rfl))
  weaken_witnesses 1 using hc

theorem source_graph_subst {m} {Γ : Context m} (w r s a c u v g : Fin m)
    (he : Derives Γ (.equal r s)) (hr : Derives Γ (lifted w r a c u v g)) : Derives Γ (lifted w s a c u v g) := by
  let P := lifted w.castSucc (Fin.last m) a.castSucc c.castSucc u.castSucc v.castSucc g.castSucc
  have hi : Derives Γ (P.instantiate r) := by simpa only [P, Formula.instantiate, lifted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hr
  have ho := Derives.eqSubst P he hi
  simpa only [P, Formula.instantiate, lifted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.SyntaxMapLiftSyntax
