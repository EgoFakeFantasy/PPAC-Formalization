import PPAC.Migration.CheckerTreeBranches

namespace PPAC.Migration.CheckerTreeBranches
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerTreeInduction CheckerOpenTruth CheckerLogicalValues
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

include hM in
theorem matched {m l k} {v : Fin m → (V).Domain} {e : Fin l → (V).Domain} {W P : Fin m} {W' P' : Fin l}
    {xs : Fin k → Fin m} {ys : Fin k → Fin l} {tag} (ow : ConstructibleParameters.omegaValue (V).mem (v W))
    (hw : e W' = v W) (hp : e P' = v P)
    (lhs : Source.Formula.Realize (V).mem v (SyntaxNodeSyntax.constructor k tag W xs P))
    (rhs : Source.Formula.Realize (V).mem e (SyntaxNodeSyntax.constructor k tag W' ys P')) :
    ∀ i, e (ys i) = v (xs i) := by
  have left := (head_at v tag W xs P).mp lhs
  have right := (head_at e tag W' ys P').mp rhs
  rw [hw,hp] at right
  exact congrFun (CheckerPropositional.same_fields hM ow right left)

include hM in
private theorem acceptedRow {m} (v : Fin m → (V).Domain) (w : Fin m) (xs : Fin 3 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (query : Source.Formula.Realize (V).mem v (OriginalAxiomExprQuery.rowQuery test 2 0 w (ProofTheorySyntax.axiomFields xs))) :
    CheckerTheoryModel.Accepts (M := M) (v w) (v (xs 2)) (v (xs 1)) := by
  obtain ⟨u,ctor,hit⟩ := query
  let e := Fin.lastCases (motive := fun _ => (V).Domain) u v
  let k := Fin.last m
  let Γ := SourceInterpretation.valuation (V).mem e
  let zf := SourceInterpretation.zf hM e
  have omega : Source.Derives Γ (OmegaSyntax.omega w.castSucc) := .hyp ((ConstructibleParameters.omega_at _ e w.castSucc).mpr
    (by simpa only [e,Fin.lastCases_castSucc] using ow))
  have row := Source.Derives.impE (Source.Derives.conjL (OriginalAxiomCodeTest.test_iff_row zf true w.castSucc k omega)) (.hyp hit)
  have result := SourceInterpretation.read e (.impE (.conjL (OriginalAxiomCodeTest.row_at zf true w.castSucc k
    (xs 2).castSucc (xs 1).castSucc omega (.hyp ctor))) row)
  simpa only [e,Fin.lastCases_castSucc] using (CheckerTheoryModel.accepts_at e w.castSucc (xs 2).castSucc (xs 1).castSucc).mp result

theorem theory {w z c A Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ j, ¬ (V).mem j z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q)
    (rows : ∀ cert n, CheckerTheoryModel.Accepts (M := M) w cert n → ∀ t, (V).mem t A → CheckerProgram.Read (M := M) true w z z z n c t) :
    Case (M := M) w z c A 1 := by
  intro m v W Z P xs ew ze ctor spec _ ty
  let r := @HornBinderSyntax.old m 3
  let s := @HornBinderSyntax.slot m 3
  obtain ⟨e,keep,matrix⟩ := CheckerAtomReading.unpack 3 spec
  have save (i : Fin m) : e (r i) = v i := keep i
  have omega : ConstructibleParameters.omegaValue (V).mem (v W) := ew ▸ ow
  have eq := matched (M := M) hM omega (save W) (save P) (xs := xs) (ys := s) ctor matrix.2.1
  have out := acceptedRow (M := M) hM e (r W) s ((save W) ▸ omega) matrix.2.2.2
  have e2 : e (s 2) = v (xs 2) := eq 2
  have e1 : e (s 1) = v (xs 1) := eq 1
  rw [save W,e2,e1] at out
  have raw := (CheckerTheoryModel.accepts_at v W (xs 2) (xs 1)).mpr out
  have empty : Source.Formula.Realize (V).mem v (OmegaSyntax.empty Z) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,ze] using ez
  have use := CheckerOpenTheory.accepted (M := M) (c := c) (Q := Q) (B := B) (A := A) hM v W Z (xs 0) (xs 2) (xs 1) omega empty raw
  rw [ew,ze] at use
  rw [ew] at out
  exact use ty mdl space (rows _ _ out)

end PPAC.Migration.CheckerTreeBranches
