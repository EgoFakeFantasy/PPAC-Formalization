import PPAC.Migration.OmegaCut

/-! 原Infinity见证及实际分离取得最小归纳集ω，输出对象存在句子。 -/
namespace PPAC.Migration.OmegaExistence
open Source SourceAlgebra SourceLogic OmegaSyntax

theorem exists_omega {m} {Γ : Context m}
    (hi : Derives Γ (Source.SetLanguage.infinity.rename Fin.elim0))
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hs : Derives Γ ((Source.SetLanguage.separation matrix).rename Fin.elim0)) :
    Derives Γ (omegaExists.rename Fin.elim0) := by
  have hI := infinity_at hi
  obtain_object [change] I := isInductive (Fin.last m) from hI in Γi : Γ
  have resultI : Derives Γi (omegaExists.rename Fin.elim0) := by
    have hiI : Derives Γi I := .hyp (Or.inl rfl)
    move_facts (under · I) with [he => heI : closed_rename, hs => hsI : closed_rename]
    have hW := separate_cut (Fin.last m) hsI
    obtain_object [change] W := cut (Fin.last (m+1)) (Fin.last m).castSucc from hW in Γw : Γi
    have heW : Derives Γw (Source.SetLanguage.extensionality.rename Fin.elim0) := by
      simpa only [Formula.raise, closed_rename] using under heI W
    have hiW : Derives Γw (isInductive (Fin.last m).castSucc) := by
      simpa only [Formula.raise, I, isInductive_rename] using under hiI W
    have hcW : Derives Γw W := .hyp (Or.inl rfl)
    have hw := OmegaCut.from_cut (Fin.last (m+1)) (Fin.last m).castSucc heW hiW hcW
    have ho : Derives Γw (omegaExists.rename Fin.elim0) := by
      rw [omegaExists_at]
      apply Derives.exI (Fin.last (m+1))
      simpa only [Formula.instantiate, omega_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hw
    simpa only [Formula.raise, closed_rename] using ho
  simpa only [Formula.raise, closed_rename] using resultI
end PPAC.Migration.OmegaExistence
