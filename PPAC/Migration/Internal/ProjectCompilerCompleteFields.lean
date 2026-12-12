import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.ObjectConjunction
import PPAC.Migration.Internal.ProjectCompilerCompleteQueries

/-! Every actual logical source-field matrix obtains an output from member induction. -/
namespace PPAC.Migration.Internal.ProjectCompilerCompleteFields
open Source SourceAlgebra SourceLogic OmegaSyntax ProjectCompilerCompleteSyntax ProjectCompilerCompleteQuerySyntax

theorem single_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (tag : Nat) (advance : Bool)
    (hs : (tag = 4 ∧ advance = false) ∨ (tag = 9 ∧ advance = true) ∨ (tag = 10 ∧ advance = true))
    (w n b f z x : Fin m) (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hz : Derives Γ (empty z))
    (hI : Derives Γ (allIH w n)) (hd : Derives Γ (ProjectSourceCodeRecursiveSyntax.singleFields tag advance w b f x n)) :
    Derives Γ (existsOutput w n b) := by
  have he := ProjectCompilerCompleteQueries.source_check_output advance w n x b f z hz hI (.conjL (.conjR hd)) (.conjR (.conjR hd))
  have hc := Derives.conjL hd
  obtain_zf hZ ⟨K, hK⟩ from he lifting [w n b z x] keeping [hw, hb, hz, hc]
  close_raised [existsOutput_rename] from
    ProjectCompilerCompleteConstructors.single_output hZ tag advance hs w n b z x K hw hb hz hc hK

theorem binary_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4)
    (w n b f z x y : Fin m) (hw : Derives Γ (omega w)) (hb : Derives Γ (.mem b w)) (hz : Derives Γ (empty z))
    (hI : Derives Γ (allIH w n)) (hd : Derives Γ (ProjectSourceCodeRecursiveSyntax.binaryFields kind w b f x y n)) :
    Derives Γ (existsOutput w n b) := by
  read_conjunction hd as ⟨hc, hx, hy, hsource⟩
  have heX := ProjectCompilerCompleteQueries.source_check_output false w n x b f z hz hI hx (.conjL hsource)
  have heY := ProjectCompilerCompleteQueries.source_check_output false w n y b f z hz hI hy (.conjR hsource)
  obtain_zf hZ ⟨X, hX⟩ from heX lifting [w n b z x y] keeping [hw, hb, hz, hc, heY]
  obtain_zf hZ ⟨Y, hY⟩ from heY lifting [w n b z x y X] keeping [hw, hb, hz, hc, hX]
  close_raised [existsOutput_rename] from
    ProjectCompilerCompleteConstructors.binary_output hZ kind w n b z x y X Y hw hb hz hc hX hY

end PPAC.Migration.Internal.ProjectCompilerCompleteFields
