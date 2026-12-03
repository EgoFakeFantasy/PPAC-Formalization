import PPAC.Migration.Internal.SyntaxIdentityCode

/-! 原 free 头槽弱化的实际位移图/自然码合同；全部索引和范围为对象变量。 -/
namespace PPAC.Migration.Internal.SyntaxFreeShiftSyntax
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxIndexMapSyntax SyntaxMapCodeSyntax

def matrix : Formula 2 := successor 1 0

def law {m} (b r : Fin m) : Formula m :=
  RelationGraphSyntax.edgeLaw matrix (Fin.elim0 : Fin 0 → Fin m) b r

def graph {m} (b r : Fin m) : Formula m :=
  RelationGraphSyntax.functionGraph matrix (Fin.elim0 : Fin 0 → Fin m) b r

def shiftMap {m} (w b B r : Fin m) : Formula m :=
  (successor B b).conj ((indexMap w r b B).conj (law b r))

def shiftCode {m} (w b B S : Fin m) : Formula m := .ex
  ((encoded w.castSucc (Fin.last m) b.castSucc B.castSucc S.castSucc).conj
    (shiftMap w.castSucc b.castSucc B.castSucc (Fin.last m)))

def existsMap {m} (w b B : Fin m) : Formula m := .ex
  (shiftMap w.castSucc b.castSucc B.castSucc (Fin.last m))

def existsCode {m} (w b B : Fin m) : Formula m := .ex
  (shiftCode w.castSucc b.castSucc B.castSucc (Fin.last m))

theorem matrix_rel {m} (ρ : Fin 0 → Fin m) (i j : Fin m) :
    ReplacementPredicates.rel matrix ρ i j = successor j i := by
  have h0 : Fin.lastCases j (Fin.lastCases i ρ) (0 : Fin 2) = i := by
    change Fin.lastCases j (Fin.lastCases i ρ) (Fin.last 0).castSucc = i
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have h1 : Fin.lastCases j (Fin.lastCases i ρ) (1 : Fin 2) = j := by
    change Fin.lastCases j (Fin.lastCases i ρ) (Fin.last 1) = j
    exact Fin.lastCases_last
  simp only [ReplacementPredicates.rel, Source.SetLanguage.relation, matrix, successor_rename, h0, h1]

derive_rename law {m k} (b r) with ρ using [RelationGraphSyntax.edgeLaw_rename, SyntaxAtomSyntax.zero_map]

derive_rename graph {m k} (b r) with ρ using [RelationGraphSyntax.functionGraph_rename, SyntaxAtomSyntax.zero_map]

derive_rename shiftMap {m k} (w b B r) with ρ using [Formula.rename, successor_rename, indexMap_rename, law_rename]

derive_rename shiftCode {m k} (w b B S) with ρ using
  [Formula.rename, encoded_rename, shiftMap_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename existsMap {m k} (w b B) with ρ using
  [Formula.rename, shiftMap_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename existsCode {m k} (w b B) with ρ using
  [Formula.rename, shiftCode_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem intro_code {m} {Γ : Context m} (w b B r S : Fin m)
    (he : Derives Γ (encoded w r b B S)) (hm : Derives Γ (shiftMap w b B r)) :
    Derives Γ (shiftCode w b B S) := by
  apply Derives.exI r
  simpa only [Formula.instantiate, Formula.rename, encoded_rename, shiftMap_rename,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI he hm
end PPAC.Migration.Internal.SyntaxFreeShiftSyntax
