import PPAC.Migration.TransitiveCoverExistence
import PPAC.Migration.ZFReplay

/-! 无额外背景假设的原ZF对象传递覆盖，以及实际精确末值集合的原核证书。 -/
namespace PPAC.Migration.ObjectTransitiveCover
open Source SourceAlgebra SourceLogic OmegaSyntax IterationValueSyntax IterationRangeSyntax TransitiveCoverSyntax

def coverSentence : Source.Sentence := (coverExists (0 : Fin 1)).close

theorem closed_at {T : Theory} {p : Source.Sentence} (h : Derives (T.at 0) p) (m) :
    Derives (T.at m) (p.rename Fin.elim0) := by
  refine Derives.weaken ?_ (Derives.rename (Fin.elim0 : Fin 0 → Fin m) h)
  rintro q ⟨r, ⟨s, hs, rfl⟩, rfl⟩
  exact ⟨s, hs, (closed_rename s (Fin.elim0 : Fin 0 → Fin m)).symm⟩

theorem empty_exists_at {m} {Γ : Context m} (h : Derives Γ (Source.SetLanguage.emptySet.rename Fin.elim0)) :
    Derives Γ (.ex (empty (Fin.last m))) := by
  have h0 : Formula.liftRen (Fin.elim0 : Fin 0 → Fin m) (0 : Fin 1) = Fin.last m := by
    change Fin.lastCases (Fin.last m) (fun i : Fin 0 => (Fin.elim0 i : Fin m).castSucc) (Fin.last 0) = Fin.last m
    exact Fin.lastCases_last
  simpa only [Source.SetLanguage.emptySet, empty_original, Formula.rename, empty_rename, h0] using h

theorem source_cover : Derives (Source.SetLanguage.ZF.at 0) coverSentence := by
  apply close_derives
  have hraw : Derives (Source.SetLanguage.ZF.at 1) (Source.SetLanguage.emptySet.rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.emptySet, rfl⟩
  have hz := empty_exists_at hraw
  have hw : Derives (Source.SetLanguage.ZF.at 1) (.ex (omega (Fin.last 1))) := by
    simpa only [omegaExists_at] using closed_at ObjectOmega.source_ZF_existence 1
  have hr : Derives (Source.SetLanguage.ZF.at 1) ((Source.SetLanguage.replacement matrix).rename Fin.elim0) :=
    .hyp ⟨_, Source.SetLanguage.IsZFAxiom.replacement matrix, rfl⟩
  let Z := empty (Fin.last 1)
  let Γz := Context.add Z (Context.image Formula.raise (Source.SetLanguage.ZF.at 1))
  apply Derives.exE (p := Z) hz
  have hAZ := IterationContext.under (IterationContext.source_ZF 1) Z
  have hwZ : Derives Γz (.ex (omega (Fin.last 2))) := by
    simpa only [Formula.raise, Formula.rename, omega_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc] using under hw Z
  obtain_object W := omega (Fin.last 2) from hwZ in Γw : Γz
  have hAW := IterationContext.under hAZ W
  have hZ : Derives Γz Z := .hyp (Or.inl rfl)
  have hzW : Derives Γw (empty (Fin.last 1).castSucc) := by
    simpa only [Formula.raise, Z, empty_rename] using under hZ W
  have hrZ : Derives Γz ((Source.SetLanguage.replacement matrix).rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using under hr Z
  have hrW : Derives Γw ((Source.SetLanguage.replacement matrix).rename Fin.elim0) := by
    simpa only [Formula.raise, closed_rename] using under hrZ W
  have hW : Derives Γw W := .hyp (Or.inl rfl)
  have hres := TransitiveCoverExistence.exists_cover hAW (Fin.last 1).castSucc (0 : Fin 1).castSucc.castSucc (Fin.last 2) hrW hW hzW
  simpa only [Formula.raise, coverExists_rename] using hres
end PPAC.Migration.ObjectTransitiveCover
