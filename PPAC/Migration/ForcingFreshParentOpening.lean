import PPAC.Migration.Internal.RecallUnder
import PPAC.Migration.Internal.ObtainObjects
import PPAC.Migration.ForcingFreshOpeningInverse
import PPAC.Migration.ForcingWeakenedImages
import PPAC.Migration.ForcingMixedUnary
import PPAC.Migration.Internal.StructuralConsCore
import PPAC.Migration.ForcingNegCode
import PPAC.Migration.ForcingExistCode

/-! Open the actual queried universal or existential parent, with its original complete
mixed tables. Generate both lifted tables, both bodies, the weakened parent,
the native fresh instance, and the direct raw-body query. No expected body,
map equality, instance answer or external-standardness premise is supplied.
The remaining source guard/tail consumer must identify the generated raw
body with the SAME nested proof body; this file does not assume that match. -/
namespace PPAC.Migration.ForcingFreshParentOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

def quantifiedInput {m} (universal : Bool) (w z a f alpha b A B t R S n x Parent : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((successor alpha a).conj
    ((successor A z).conj ((successor B b).conj
      ((SyntaxVariableSyntax.code false w z t).conj
        ((SyntaxTermSyntax.term w z B t).conj
          ((SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w x n).conj
            (SyntaxMixedFormulaJudgmentSyntax.substituted w R S a f z b n Parent))))))))

derive_rename quantifiedInput {m l} (universal : Bool) (w z a f alpha b A B t R S n x Parent : Fin m) (rho : Fin m → Fin l) by
  simp only [quantifiedInput, Formula.rename, omega_rename, empty_rename, successor_rename,
    SyntaxVariableSyntax.code_rename, SyntaxTermSyntax.term_rename,
    SyntaxLogicalSyntax.singleCode_rename, SyntaxMixedFormulaJudgmentSyntax.substituted_rename]

/-- Nine retained outputs: old/new lifted bound/free tables, original and
weakened target bodies, weakened whole parent, prefixed raw bound table,
and its actual raw body output. The separate native output is eliminated
by the EXISTING generic binder formula theorem. -/
def quantifiedData {m} (universal : Bool) (w z a f alpha b A B t R S n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) : Formula m :=
  (quantifiedInput universal w z a f alpha b A B t R S n x Parent).conj
    ((ForcingWeakenedImages.data w a f z b B R S v).conj
      ((SyntaxCodedMixedBinderSyntax.lifted w R S a f z b alpha A (u 0) (u 1)).conj
        ((SyntaxCodedMixedBinderSyntax.lifted w (v 8) (v 9) a f z B alpha A (u 2) (u 3)).conj
          ((SyntaxMixedFormulaJudgmentSyntax.substituted w (u 0) (u 1) alpha f A b x (u 4)).conj
            ((SyntaxMixedFormulaJudgmentSyntax.substituted w (u 2) (u 3) alpha f A B x (u 5)).conj
              ((SyntaxMixedFormulaJudgmentSyntax.substituted w (v 8) (v 9) a f z B n (u 6)).conj
                ((StructuralListSyntax.consCode w t (v 8) (u 7)).conj
                  ((SyntaxMixedFormulaJudgmentSyntax.substituted w (u 7) (v 9) alpha f z B x (u 8)).conj
                    ((SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag universal) w (u 4) Parent).conj
                      ((ForcingFreshOpeningInverse.input w z b A B t (u 4) (u 5) (u 8)).conj
                        (SyntaxTopFormulaSyntax.abstracted w z b A B (u 8) (u 4))))))))))))

derive_rename quantifiedData {m l} (universal : Bool) (w z a f alpha b A B t R S n x Parent : Fin m) (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (rho : Fin m → Fin l) by
  simp only [quantifiedData, Formula.rename, quantifiedInput_rename, ForcingWeakenedImages.data_rename,
    SyntaxCodedMixedBinderSyntax.lifted_rename, SyntaxMixedFormulaJudgmentSyntax.substituted_rename,
    StructuralListSyntax.consCode_rename, SyntaxLogicalSyntax.singleCode_rename,
    ForcingFreshOpeningInverse.input_rename, SyntaxTopFormulaSyntax.abstracted_rename]


/-- Recover the raised quantifier and its original weakening from the retained
mixed queries. The fresh instance uses the body of this same quantifier. -/
theorem weakened_quantified {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (all : Bool) (w z a f alpha b A B t R S n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (h : Derives Γ (quantifiedData all w z a f alpha b A B t R S n x Parent v u)) :
    Derives Γ ((SyntaxWeakenFreeSyntax.weakened w z b B Parent (u 6)).conj
      (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag all) w (u 5) (u 6))) := by
  have hi := Derives.conjL h
  have hw := Derives.conjL hi
  read_conjunction h as ⟨_, images, _, lift, _, new⟩
  have query := Derives.conjL (.conjR new)
  have shell := Derives.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi))))))
  have input := SyntaxMixedFormulaOutput.input_of_substituted hZ w (v 8) (v 9) a f z B n (u 6) hw query
  exact .conjI (ForcingWeakenedImages.from_queries hZ w a f z b B R S n Parent (u 6) v
      (.conjI images (.conjI (.conjR shell) query)))
    (ForcingMixedUnary.quantified_constructor hZ all w (v 8) (v 9) a f z B n x (u 6) (u 5)
      alpha A (u 2) (u 3) hw input (.conjL shell) query lift (.conjL new))

source_relation quantifiedAtImages {m l} (universal : Bool) (w z a f alpha b A B t R S n x Parent : Fin m) (v : Fin 10 → Fin m) via rho :=
  existsMany 9 (quantifiedData universal (old 9 w) (old 9 z) (old 9 a) (old 9 f) (old 9 alpha) (old 9 b) (old 9 A) (old 9 B)
    (old 9 t) (old 9 R) (old 9 S) (old 9 n) (old 9 x) (old 9 Parent) (fun i => old 9 (v i)) (slot 9))
  naturality_by simp only [quantifiedAtImages, existsMany_rename, quantifiedData_rename, lift_old, lift_slot]

private def quantifiedBody {m} (universal : Bool) (w z a f alpha b A B t R S n x Parent : Fin m) : Formula (m+10) :=
  quantifiedAtImages universal (old 10 w) (old 10 z) (old 10 a) (old 10 f) (old 10 alpha) (old 10 b) (old 10 A) (old 10 B)
    (old 10 t) (old 10 R) (old 10 S) (old 10 n) (old 10 x) (old 10 Parent) (slot 10)

private structure Params (m : Nat) where
  universal : Bool
  (w z a f alpha b : Fin m)
  (A B t R S n : Fin m)
  (x Parent : Fin m)

private def Params.map {m l} (p : Params m) (rho : Fin m → Fin l) : Params l :=
  ⟨p.universal,rho p.w,rho p.z,rho p.a,rho p.f,rho p.alpha,rho p.b,rho p.A,rho p.B,
    rho p.t,rho p.R,rho p.S,rho p.n,rho p.x,rho p.Parent⟩

private structure Inputs {m} (Gamma : Context m) (p : Params m) (v : Fin 10 → Fin m) : Prop where
  zf : ZFContext.Evidence Gamma
  source : Derives Gamma (quantifiedInput p.universal p.w p.z p.a p.f p.alpha p.b p.A p.B p.t p.R p.S p.n p.x p.Parent)
  images : Derives Gamma (ForcingWeakenedImages.data p.w p.a p.f p.z p.b p.B p.R p.S v)

private theorem Inputs.in_body {m l} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) (E : Formula (m+l)) :
    Inputs (Context.add E (raisedContext l Gamma)) (p.map (old l)) (fun i => old l (v i)) :=
  ⟨HornBinderRules.zf_body l h.zf E,
    of_eq (quantifiedInput_rename p.universal p.w p.z p.a p.f p.alpha p.b p.A p.B p.t p.R p.S p.n p.x p.Parent (old l))
      (HornBinderRules.under_body l h.source E),
    of_eq (ForcingWeakenedImages.data_rename p.w p.a p.f p.z p.b p.B p.R p.S v (old l))
      (HornBinderRules.under_body l h.images E)⟩

private theorem Inputs.hw {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (omega p.w) := .conjL h.source
private theorem Inputs.hz {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (empty p.z) := .conjL (.conjR h.source)
private theorem Inputs.hAlpha {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (successor p.alpha p.a) := .conjL (.conjR (.conjR h.source))
private theorem Inputs.hA {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (successor p.A p.z) := .conjL (.conjR (.conjR (.conjR h.source)))
private theorem Inputs.hB {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (successor p.B p.b) := .conjL (.conjR (.conjR (.conjR (.conjR h.source))))
private theorem Inputs.fresh {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (SyntaxVariableSyntax.code false p.w p.z p.t) :=
  .conjL (.conjR (.conjR (.conjR (.conjR (.conjR h.source)))))
private theorem Inputs.term {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (SyntaxTermSyntax.term p.w p.z p.B p.t) :=
  .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h.source))))))
private theorem Inputs.ctor {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (SyntaxLogicalSyntax.singleCode (SyntaxLogicalSyntax.quantifierTag p.universal) p.w p.x p.n) :=
  .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h.source)))))))
private theorem Inputs.query {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted
      p.w p.R p.S p.a p.f p.z p.b p.n p.Parent) :=
  .conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h.source)))))))
private theorem Inputs.old_input {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (SyntaxMixedFormulaOutputSyntax.input p.w p.R p.S p.a p.f p.z p.b p.n) :=
  SyntaxMixedFormulaOutput.input_of_substituted h.zf p.w p.R p.S p.a p.f p.z p.b p.n p.Parent h.hw h.query
private theorem Inputs.child_type {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (FormulaCodeSyntax.formulaCode p.w p.x p.alpha p.f) :=
  .conjR (.impE (.conjL (FormulaCodeKnownLogical.quantified_iff h.zf p.universal p.w p.a p.f p.x p.n p.alpha
    h.hw h.ctor h.hAlpha)) (.conjL h.old_input))
private theorem Inputs.new_lists {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) : Derives Gamma (SyntaxMixedImageCodeSyntax.termLists p.w p.a p.f p.z p.B (v 8) (v 9)) :=
  SyntaxMixedImageCodePairs.term_lists p.w (v 6) (v 7) p.a p.f p.z p.B (v 8) (v 9)
    (.conjR (.conjR (.conjR (.conjR h.images))))

private theorem at_outputs {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) (K H L M F U W V D Y : Fin m)
    (hl0 : Derives Gamma (SyntaxCodedMixedBinderSyntax.lifted p.w p.R p.S p.a p.f p.z p.b p.alpha p.A K H))
    (hl1 : Derives Gamma (SyntaxCodedMixedBinderSyntax.lifted p.w (v 8) (v 9) p.a p.f p.z p.B p.alpha p.A L M))
    (hF : Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted p.w K H p.alpha p.f p.A p.b p.x F))
    (hU : Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted p.w L M p.alpha p.f p.A p.B p.x U))
    (hW : Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted p.w (v 8) (v 9) p.a p.f p.z p.B p.n W))
    (hV : Derives Gamma (SyntaxTopFormulaSyntax.instantiated p.w p.z p.B p.A p.t U V))
    (hD : Derives Gamma (StructuralListSyntax.consCode p.w p.t (v 8) D))
    (hY : Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted p.w D (v 9) p.alpha p.f p.z p.B p.x Y)) :
    Derives Gamma (quantifiedData p.universal p.w p.z p.a p.f p.alpha p.b p.A p.B p.t p.R p.S p.n p.x p.Parent v
      (Fin.cases K (Fin.cases H (Fin.cases L (Fin.cases M (Fin.cases F
        (Fin.cases U (Fin.cases W (SyntaxAtomSyntax.two D Y))))))))) := by
  have oldCtor := ForcingMixedUnary.quantified_constructor h.zf p.universal p.w p.R p.S p.a p.f p.z p.b p.n p.x p.Parent F
    p.alpha p.A K H h.hw h.old_input h.ctor h.query hl0 hF
  have newInput : Derives Gamma (SyntaxMixedFormulaOutputSyntax.input p.w (v 8) (v 9) p.a p.f p.z p.B p.n) :=
    .conjI (.conjL h.old_input) h.new_lists
  have newCtor := ForcingMixedUnary.quantified_constructor h.zf p.universal p.w (v 8) (v 9) p.a p.f p.z p.B p.n p.x W U
    p.alpha p.A L M h.hw newInput h.ctor hW hl1 hU
  have wholeWeak := ForcingWeakenedImages.from_queries h.zf p.w p.a p.f p.z p.b p.B p.R p.S p.n p.Parent W v
    (.conjI h.images (.conjI h.query hW))
  have targetType := SyntaxMixedFormulaJudgment.target_type p.w p.R p.S p.a p.f p.z p.b p.n p.Parent h.query
  have scopes := FormulaCodeProperties.guards p.w p.Parent p.z p.b targetType
  have bodyWeak := Derives.impE (.conjL (SyntaxWeakenFreeLogicalInternal.quantified_iff h.zf p.universal
    p.w p.z p.b p.B p.Parent W F U p.A h.hw (.conjL (.conjR scopes)) (.conjR (.conjR scopes))
    h.hB h.hA oldCtor newCtor)) wholeWeak
  have eq := ForcingBinderFormula.native h.zf p.w p.z p.a p.f p.B p.alpha p.A (v 8) (v 9) L M p.t D p.x U V Y
    h.hw h.hz h.new_lists hl1 hD hU hV hY
  let E := SyntaxTopFormulaSyntax.instantiated p.w.castSucc p.z.castSucc p.B.castSucc p.A.castSucc
    p.t.castSucc U.castSucc (Fin.last m)
  have inst : Derives Gamma (SyntaxTopFormulaSyntax.instantiated p.w p.z p.B p.A p.t U Y) :=
    of_eq (by simp only [E, Formula.instantiate, SyntaxTopFormulaSyntax.instantiated_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst E eq (of_eq (by simp only [E, Formula.instantiate, SyntaxTopFormulaSyntax.instantiated_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hV))
  have inverse : Derives Gamma (ForcingFreshOpeningInverse.input p.w p.z p.b p.A p.B p.t F U Y) :=
    .conjI h.hw (.conjI h.hz (.conjI h.hA (.conjI h.fresh (.conjI bodyWeak inst))))
  have abstract := ForcingFreshOpeningInverse.derive h.zf p.w p.z p.b p.A p.B p.t F U Y inverse
  exact .conjI h.source (.conjI h.images (.conjI hl0 (.conjI hl1 (.conjI hF (.conjI hU
    (.conjI hW (.conjI hD (.conjI hY (.conjI oldCtor (.conjI inverse abstract))))))))))


private theorem at_images {m} {Gamma : Context m} {p : Params m} {v : Fin 10 → Fin m}
    (h : Inputs Gamma p v) :
    Derives Gamma (quantifiedAtImages p.universal p.w p.z p.a p.f p.alpha p.b p.A p.B p.t p.R p.S p.n p.x p.Parent v) := by
  let p1 := p.map (old 2)
  let v1 := fun j : Fin 10 => old 2 (v j)
  obtain_objects 2, hl0_1 : E0 := SyntaxCodedMixedBinderSyntax.lifted p1.w p1.R p1.S p1.a p1.f p1.z p1.b
      p1.alpha p1.A (slot 2 0) (slot 2 1)
    from (SyntaxCodedMixedBinderExistence.exists_pair h.zf p.w p.R p.S p.a p.f p.z p.b p.alpha p.A h.hw
        (.conjI (.conjR h.old_input) (.conjI h.hAlpha h.hA)))
    in Delta1 : Gamma
  have h1 : Inputs Delta1 p1 v1 := h.in_body E0
  dsimp only [E0] at hl0_1
  let p2 := p1.map (old 2)
  let v2 := fun j : Fin 10 => old 2 (v1 j)
  obtain_objects 2, hl1_2 : E1 := SyntaxCodedMixedBinderSyntax.lifted p2.w (v2 8) (v2 9) p2.a p2.f p2.z p2.B
      p2.alpha p2.A (slot 2 0) (slot 2 1)
    from (SyntaxCodedMixedBinderExistence.exists_pair h1.zf p1.w (v1 8) (v1 9) p1.a p1.f p1.z p1.B p1.alpha
        p1.A h1.hw (.conjI h1.new_lists (.conjI h1.hAlpha h1.hA)))
    in Delta2 : Delta1
  have h2 : Inputs Delta2 p2 v2 := h1.in_body E1
  dsimp only [E1] at hl1_2
  recall_under hl0_2 := hl0_1 through [2:E1] using_rule SyntaxCodedMixedBinderSyntax.lifted_rename
  let p3 := p2.map (old 1)
  let v3 := fun j : Fin 10 => old 1 (v2 j)
  obtain_objects 1, hF_3 : E2 := SyntaxMixedFormulaJudgmentSyntax.substituted p3.w (old 1 (old 2 (slot 2 0)))
      (old 1 (old 2 (slot 2 1))) p3.alpha p3.f p3.A p3.b p3.x (slot 1 0)
    from (SyntaxMixedFormulaOutputInduction.actual_exists h2.zf p2.w (old 2 (slot 2 0)) (old 2 (slot 2 1))
        p2.alpha p2.f p2.A p2.b p2.x h2.hw (.conjI h2.child_type (SyntaxCodedMixedBinderTyping.output_lists
        p2.w p2.R p2.S p2.a p2.f p2.z p2.b p2.alpha p2.A (old 2 (slot 2 0)) (old 2 (slot 2 1)) hl0_2)))
    in Delta3 : Delta2
  have h3 : Inputs Delta3 p3 v3 := h2.in_body E2
  dsimp only [E2] at hF_3
  recall_under hl1_3 := hl1_2 through [1:E2] using_rule SyntaxCodedMixedBinderSyntax.lifted_rename
  let p4 := p3.map (old 1)
  let v4 := fun j : Fin 10 => old 1 (v3 j)
  obtain_objects 1, hU_4 : E3 := SyntaxMixedFormulaJudgmentSyntax.substituted p4.w (old 1 (old 1 (slot 2 0)))
      (old 1 (old 1 (slot 2 1))) p4.alpha p4.f p4.A p4.B p4.x (slot 1 0)
    from (SyntaxMixedFormulaOutputInduction.actual_exists h3.zf p3.w (old 1 (slot 2 0)) (old 1 (slot 2 1))
        p3.alpha p3.f p3.A p3.B p3.x h3.hw (.conjI h3.child_type (SyntaxCodedMixedBinderTyping.output_lists
        p3.w (v3 8) (v3 9) p3.a p3.f p3.z p3.B p3.alpha p3.A (old 1 (slot 2 0)) (old 1 (slot 2 1)) hl1_3)))
    in Delta4 : Delta3
  have h4 : Inputs Delta4 p4 v4 := h3.in_body E3
  dsimp only [E3] at hU_4
  let p5 := p4.map (old 1)
  let v5 := fun j : Fin 10 => old 1 (v4 j)
  obtain_objects 1, hW_5 : E4 := SyntaxMixedFormulaJudgmentSyntax.substituted p5.w (v5 8) (v5 9) p5.a p5.f
      p5.z p5.B p5.n (slot 1 0)
    from (SyntaxMixedFormulaOutputInduction.actual_exists h4.zf p4.w (v4 8) (v4 9) p4.a p4.f p4.z p4.B p4.n
        h4.hw (.conjI (.conjL h4.old_input) h4.new_lists))
    in Delta5 : Delta4
  have h5 : Inputs Delta5 p5 v5 := h4.in_body E4
  dsimp only [E4] at hW_5
  recall_under hU_5 := hU_4 through [1:E4] using_rule SyntaxMixedFormulaJudgmentSyntax.substituted_rename
  let p6 := p5.map (old 1)
  let v6 := fun j : Fin 10 => old 1 (v5 j)
  obtain_objects 1, hV_6 : E5 := SyntaxTopFormulaSyntax.instantiated p6.w p6.z p6.B p6.A p6.t (old 1 (old 1
      (slot 1 0))) (slot 1 0)
    from (SyntaxTopFormulaExistence.instantiate_exists h5.zf p5.w p5.z p5.B p5.A p5.t (old 1 (slot 1 0)) h5.hw
        (.conjI (.conjI h5.term h5.hA) (SyntaxMixedFormulaJudgment.target_type p5.w (old 1 (old 1 (old 1 (slot
        2 0)))) (old 1 (old 1 (old 1 (slot 2 1)))) p5.alpha p5.f p5.A p5.B p5.x (old 1 (slot 1 0)) hU_5)))
    in Delta6 : Delta5
  have h6 : Inputs Delta6 p6 v6 := h5.in_body E5
  dsimp only [E5] at hV_6
  let p7 := p6.map (old 1)
  let v7 := fun j : Fin 10 => old 1 (v6 j)
  obtain_objects 1, hCons : E6 := (Formula.mem (slot 1 0) (old 1 p6.w)).conj (StructuralListSyntax.consCode
      p7.w p7.t (v7 8) (slot 1 0))
    from (StructuralConsCore.exists_cons h6.zf p6.w p6.t (v6 8) h6.hw (SyntaxTerms.range h6.zf p6.w p6.z p6.B
        p6.t h6.hw h6.term) (.conjL (.conjL (.conjR (.conjR (.conjL h6.new_lists))))))
    in Delta7 : Delta6
  have h7 : Inputs Delta7 p7 v7 := h6.in_body E6
  have hD_7 := Derives.conjR hCons
  let p8 := p7.map (old 1)
  let v8 := fun j : Fin 10 => old 1 (v7 j)
  obtain_objects 1, hY_8 : E7 := SyntaxMixedFormulaJudgmentSyntax.substituted p8.w (old 1 (slot 1 0)) (v8 9)
      p8.alpha p8.f p8.z p8.B p8.x (slot 1 0)
    from (SyntaxMixedFormulaOutputInduction.actual_exists h7.zf p7.w (slot 1 0) (v7 9) p7.alpha p7.f p7.z p7.B
        p7.x h7.hw (.conjI h7.child_type (.conjI (TypedArgumentListConstruction.cons_list h7.zf p7.w p7.a
        p7.alpha p7.z p7.B p7.t (v7 8) (slot 1 0) h7.hw h7.term (.conjL h7.new_lists) hD_7 h7.hAlpha) (.conjR
        h7.new_lists))))
    in Delta8 : Delta7
  have h8 : Inputs Delta8 p8 v8 := h7.in_body E7
  dsimp only [E7] at hY_8
  recall_under hl0_8 := hl0_2 through [1:E2, 1:E3, 1:E4, 1:E5, 1:E6, 1:E7] using_rule SyntaxCodedMixedBinderSyntax.lifted_rename
  recall_under hl1_8 := hl1_3 through [1:E3, 1:E4, 1:E5, 1:E6, 1:E7] using_rule SyntaxCodedMixedBinderSyntax.lifted_rename
  recall_under hF_8 := hF_3 through [1:E3, 1:E4, 1:E5, 1:E6, 1:E7] using_rule SyntaxMixedFormulaJudgmentSyntax.substituted_rename
  recall_under hU_8 := hU_5 through [1:E5, 1:E6, 1:E7] using_rule SyntaxMixedFormulaJudgmentSyntax.substituted_rename
  recall_under hW_8 := hW_5 through [1:E5, 1:E6, 1:E7] using_rule SyntaxMixedFormulaJudgmentSyntax.substituted_rename
  recall_under hV_8 := hV_6 through [1:E6, 1:E7] using_rule SyntaxTopFormulaSyntax.instantiated_rename
  recall_under hD_8 := hD_7 through [1:E7] using_rule StructuralListSyntax.consCode_rename
  have hd := at_outputs h8 _ _ _ _ _ _ _ _ _ _ hl0_8 hl1_8 hF_8 hU_8 hW_8 hV_8 hD_8 hY_8
  have close {u : Fin 9 → _}
      (hu : Derives Delta8 (quantifiedData p8.universal p8.w p8.z p8.a p8.f p8.alpha p8.b
        p8.A p8.B p8.t p8.R p8.S p8.n p8.x p8.Parent v8 u)) :
      Derives Delta8 (quantifiedAtImages p8.universal p8.w p8.z p8.a p8.f p8.alpha p8.b
        p8.A p8.B p8.t p8.R p8.S p8.n p8.x p8.Parent v8) := by
    apply HornBinderRules.intro_many 9 _ u
    exact of_eq (by simp only [quantifiedData_rename, assign_old, assign_slot]) hu
  exact of_eq (by simp only [quantifiedAtImages_rename]; rfl) (close hd)

/-- Reuse the SAME actual weak-image record supplied by an existing source
producer, including WeakenedOverwrite. This is the unchanged private proof,
so canonical tables need not be regenerated or identified afterwards. -/
theorem produce_quantified_at_images {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma) (universal : Bool)
    (w z a f alpha b A B t R S n x Parent : Fin m) (v : Fin 10 → Fin m)
    (hi : Derives Gamma (quantifiedInput universal w z a f alpha b A B t R S n x Parent))
    (hv : Derives Gamma (ForcingWeakenedImages.data w a f z b B R S v)) :
    Derives Gamma (quantifiedAtImages universal w z a f alpha b A B t R S n x Parent v) :=
  at_images (Gamma := Gamma) (p := ⟨universal,w,z,a,f,alpha,b,A,B,t,R,S,n,x,Parent⟩) (v := v) ⟨hZ,hi,hv⟩

def input {m} (w z a f alpha b A B t R S n x Parent : Fin m) : Formula m :=
  quantifiedInput true w z a f alpha b A B t R S n x Parent

def data {m} (w z a f alpha b A B t R S n x Parent : Fin m) (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) : Formula m :=
  quantifiedData true w z a f alpha b A B t R S n x Parent v u

theorem data_rename {m l} (w z a f alpha b A B t R S n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (rho : Fin m → Fin l) :
    (data w z a f alpha b A B t R S n x Parent v u).rename rho =
      data (rho w) (rho z) (rho a) (rho f) (rho alpha) (rho b) (rho A) (rho B) (rho t) (rho R) (rho S) (rho n) (rho x) (rho Parent) (fun i => rho (v i)) (fun i => rho (u i)) :=
  quantifiedData_rename true w z a f alpha b A B t R S n x Parent v u rho

def body {m} (w z a f alpha b A B t R S n x Parent : Fin m) : Formula (m+10) :=
  quantifiedBody true w z a f alpha b A B t R S n x Parent

end PPAC.Migration.ForcingFreshParentOpening
