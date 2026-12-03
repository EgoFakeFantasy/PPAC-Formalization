import PPAC.Migration.Internal.SyntaxIndexLiftEdges

/-! 完整有限索引图的原自然列表码；保留实际图、原长度与目标范围。 -/
namespace PPAC.Migration.Internal.SyntaxMapCodeSyntax
open Source SourceAlgebra SourceLogic StructuralListEncodeSyntax SyntaxIndexMapSyntax

def encoded {m} (w r a c k : Fin m) : Formula m := (encoding w r a k).conj (indexMap w r a c)

def mapCode {m} (w a c k : Fin m) : Formula m := .ex
  (encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc)

def existsCode {m} (w r a c : Fin m) : Formula m := .ex
  (encoded w.castSucc r.castSucc a.castSucc c.castSucc (Fin.last m))

derive_rename encoded {m n} (w r a c k) with ρ using [Formula.rename, encoding_rename, indexMap_rename]

derive_rename mapCode {m n} (w a c k) with ρ using
  [Formula.rename, encoded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename existsCode {m n} (w r a c) with ρ using
  [Formula.rename, encoded_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_code {m} {Γ : Context m} (w r a c k : Fin m) (he : Derives Γ (encoded w r a c k)) :
    Derives Γ (mapCode w a c k) := by
  apply Derives.exI r
  simpa only [Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using he

theorem graph_subst {m} {Γ : Context m} (w r s a c k : Fin m)
    (he : Derives Γ (.equal r s)) (hr : Derives Γ (encoded w r a c k)) : Derives Γ (encoded w s a c k) := by
  let P := encoded w.castSucc (Fin.last m) a.castSucc c.castSucc k.castSucc
  have hi : Derives Γ (P.instantiate r) := by simpa only [P, Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hr
  have ho := Derives.eqSubst P he hi
  simpa only [P, Formula.instantiate, encoded_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho
end PPAC.Migration.Internal.SyntaxMapCodeSyntax
