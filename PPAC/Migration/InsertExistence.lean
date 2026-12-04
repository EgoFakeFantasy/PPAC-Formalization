import PPAC.Migration.InsertLogic

/-! 原Pairing/Union内单元素插入集的实际存在构造。 -/
namespace PPAC.Migration.InsertExistence
open Source SourceAlgebra SourceLogic PairSyntax InsertSyntax

theorem exists_insert {m} {Γ : Context m} (a x : Fin m)
    (hpair : Derives Γ (Source.SetLanguage.pairing.rename Fin.elim0))
    (hunion : Derives Γ (Source.SetLanguage.union.rename Fin.elim0)) : Derives Γ (insertExists a x) := by
  have hs := pairing_instance x x hpair
  obtain_object [change] S := pair (Fin.last m) x.castSucc x.castSucc from hs in Γs : Γ
  have resultS : Derives Γs (insertExists a.castSucc x.castSucc) := by
    have hsS : Derives Γs S := .hyp (Or.inl rfl)
    move_facts (under · S) with [hpair => hpairS : closed_rename, hunion => huS : closed_rename]
    have hp := pairing_instance a.castSucc (Fin.last m) hpairS
    obtain_object [change] P := pair (Fin.last (m+1)) a.castSucc.castSucc (Fin.last m).castSucc from hp in Γp : Γs
    have resultP : Derives Γp (insertExists a.castSucc.castSucc x.castSucc.castSucc) := by
      carry_facts Γp via (under · P) with [hsS ⇒ hsP normalize [Formula.raise, S, pair_rename]]
      have hpP : Derives Γp P := .hyp (Or.inl rfl)
      carry_facts Γp via (under · P) with [huS ⇒ huP : (Source.SetLanguage.union.rename Fin.elim0) by_simp [Formula.raise, closed_rename]]
      have hb := union_instance (Fin.last (m+1)) huP
      obtain_object [change] B := unionOf (Fin.last (m+2)) (Fin.last (m+1)).castSucc from hb in Γb : Γp
      have resultB : Derives Γb (insertExists a.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc) := by
        carry_facts Γb via (under · B) with [hsP ⇒ hsB normalize [Formula.raise, pair_rename],
          hpP ⇒ hpB normalize [Formula.raise, P, pair_rename]]
        have huB : Derives Γb B := .hyp (Or.inl rfl)
        have hi := InsertLogic.from_union (Fin.last (m+2)) a.castSucc.castSucc.castSucc x.castSucc.castSucc.castSucc
          (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc hsB hpB huB
        apply Derives.exI (Fin.last (m+2))
        simpa only [Formula.instantiate, insert_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
      simpa only [Formula.raise, insertExists_rename] using resultB
    simpa only [Formula.raise, insertExists_rename] using resultP
  simpa only [Formula.raise, insertExists_rename] using resultS
end PPAC.Migration.InsertExistence
