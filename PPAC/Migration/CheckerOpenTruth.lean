import PPAC.Migration.CheckerFixedTruth

namespace PPAC.Migration.CheckerOpenTruth
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms CheckerProgram
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

def Reified (w z b n N : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: z ::: b ::: n ::: N ::: Fin.elim0) (ForcingOpenCode.reified 0 1 2 3 4)

theorem reified_at {m} (v : Fin m → (V).Domain) (w z b n N : Fin m) :
    Source.Formula.Realize (V).mem v (ForcingOpenCode.reified w z b n N) ↔
    Reified (M := M) (v w) (v z) (v b) (v n) (v N) := by
  let r := w ::: z ::: b ::: n ::: N ::: Fin.elim0
  have e := ForcingOpenCode.reified_rename (0 : Fin 5) 1 2 3 4 r
  change _ = ForcingOpenCode.reified w z b n N at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Reified,map_cons,map_nil]

def Holds (w z b n c t : (V).Domain) := ∃ N, Reified (M := M) w z b n N ∧ Read (M := M) true w z b z N c t

include hM in
theorem total {w z b n} (ow : ConstructibleParameters.omegaValue (V).mem w) (ty : HenkinRebase.Typed (M := M) w z b n) :
    ∃ N, Reified (M := M) w z b n N := by
  let v : Fin 4 → (V).Domain := w ::: z ::: b ::: n ::: Fin.elim0
  have data := SourceInterpretation.read (M := M) v (ForcingOpenCode.reify_total (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr ty)))
  obtain ⟨e,keep,hr⟩ := CheckerAtomReading.unpack (p := ForcingOpenCode.reified (0 : Fin 5) 1 2 3 4) 1 data
  have saved (i : Fin 4) : e i.castSucc = v i := keep i
  have ew : e 0 = w := saved 0
  have ez : e 1 = z := saved 1
  have eb : e 2 = b := saved 2
  have en : e 3 = n := saved 3
  exact ⟨e 4,by simpa only [ew,ez,eb,en] using (reified_at (M := M) e 0 1 2 3 4).mp hr⟩

include hM in
theorem hold_at {w z b n N c t} (ow : ConstructibleParameters.omegaValue (V).mem w) (hr : Reified (M := M) w z b n N) :
    Holds (M := M) w z b n c t ↔ Read (M := M) true w z b z N c t := by
  refine ⟨?_,fun h => ⟨N,hr,h⟩⟩
  rintro ⟨P,rp,hp⟩
  let v : Fin 6 → (V).Domain := w ::: z ::: b ::: n ::: P ::: N ::: Fin.elim0
  have eq : P = N := SourceInterpretation.read v (ForcingOpenCode.reified_unique (SourceInterpretation.zf hM v) 0 1 2 3 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((reified_at v 0 1 2 3 4).mpr rp)) (.hyp ((reified_at v 0 1 2 3 5).mpr hr)))
  exact eq ▸ hp

theorem typed {w z b n N} (hr : Reified (M := M) w z b n N) : HenkinRebase.Typed (M := M) w b z N := by
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: n ::: N ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  exact (HenkinRebase.typed_at v 0 2 1 4).mp (SourceInterpretation.read v
    (ForcingOpenCode.reified_type (Γ := Γ) 0 1 2 3 4 (.hyp ((reified_at v 0 1 2 3 4).mpr hr))))

/-- Read the actual binary constructor on the open proof node in its own
scope. All reified witnesses are obtained from the original total compiler. -/
theorem binary {w z b x y n c t Q B} (kind : Fin 4) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ i, ¬ (V).mem i z) (hn : HenkinRebase.Typed (M := M) w z b n)
    (hx : HenkinRebase.Typed (M := M) w z b x) (hy : HenkinRebase.Typed (M := M) w z b y)
    (hd : HenkinBinary.Head (M := M) kind w x y n)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    Holds (M := M) w z b n c t ↔ ForcingSeparationTrace.binaryTruth kind (Holds (M := M) w z b x c t) (Holds (M := M) w z b y c t) := by
  obtain ⟨N,rn⟩ := total hM ow hn
  obtain ⟨X,rx⟩ := total hM ow hx
  obtain ⟨Y,ry⟩ := total hM ow hy
  let v : Fin 9 → (V).Domain := w ::: z ::: b ::: n ::: x ::: y ::: N ::: X ::: Y ::: Fin.elim0
  have node := SourceInterpretation.read v (ForcingOpenCode.reified_binary (SourceInterpretation.zf hM v) kind 0 1 2 3 4 5 6 7 8
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((HenkinBinary.head_at v kind 0 4 5 3).mpr hd))
    (.hyp ((reified_at v 0 1 2 3 6).mpr rn)) (.hyp ((reified_at v 0 1 2 4 7).mpr rx)) (.hyp ((reified_at v 0 1 2 5 8).mpr ry)))
  exact (hold_at hM ow rn).trans ((CheckerQuotient.binary_reading hM kind ow ez (typed rn)
    ((HenkinBinary.head_at v kind 0 7 8 6).mp node) mdl fn).trans
      (ForcingSeparationTrace.binary_truth_congr kind (hold_at hM ow rx).symm (hold_at hM ow ry).symm))

/-- The exact closed falsum rejected by the final `InternalConsistency` root. -/
theorem falsum {w z n c t Q B} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (quote : HenkinAxioms.Quoted (M := M) (.falsum : PureSyntaxQuotation.Fm [] []) w n) (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t w Q) :
    ¬ Holds (M := M) w z z n c t := by
  rintro ⟨N,hr,read⟩
  let v : Fin 4 → (V).Domain := w ::: z ::: n ::: N ::: Fin.elim0
  have empty : Source.Formula.Realize (V).mem v (OmegaSyntax.empty 1) := by
    simpa only [OmegaSyntax.empty,Source.Formula.Realize,Fin.lastCases_castSucc,Fin.lastCases_last,show v 1 = z from rfl] using ez
  have same : N = n := SourceInterpretation.read v (ForcingOpenCode.reified_closed_eq (SourceInterpretation.zf hM v) .falsum 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp empty) (.hyp ((HenkinAxioms.quote_at v .falsum 0 2).mpr quote))
    (.hyp ((reified_at v 0 1 1 2 3).mpr hr)))
  subst N
  exact Bool.noConfusion ((CheckerSeparation.constant_reading hM false ow ez (typed hr) quote mdl fn).mp read)

end PPAC.Migration.CheckerOpenTruth
