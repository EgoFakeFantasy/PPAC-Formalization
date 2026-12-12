import PPAC.Migration.ForcingSubstitutionComposition
import PPAC.Migration.ObjectConjunction
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ForcingFreshParentOpening
import PPAC.Migration.ForcingGuardOpening
import PPAC.Migration.ForcingRelationGuardFormula
import PPAC.Migration.ForcingWeakenedOverwrite

/-! The real guard compiler followed by ONE actual raw-body substitution.
Its bound table is the actual fresh cons table; its free table may already
contain condition overwrites. Do not require the unrelated fixed OpenLayout.
Reuse original singleton/identity fields and full FormulaInduction.cancel. -/
namespace PPAC.Migration.ForcingRawGuardOpening
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxCodedMixedTermSyntax (substituted substituted_rename)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

def frame {m} (w z t A f T head B I D S P V : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((SyntaxNumeralSyntax.numeral 1 t).conj
    ((SyntaxVariableSyntax.code true w z head).conj
      ((SyntaxForestSyntax.forest 1 w (fun _ => head) B).conj
        ((ForcingAtomicCode.identityImages w A f I).conj
          ((SyntaxMixedImageCodeSyntax.termLists w A f z T D S).conj
            ((StructuralListFieldSyntax.field w D z P).conj
              (SyntaxForestSyntax.forest 1 w (fun _ => P) V))))))))

derive_rename frame {m l} (w z t A f T head B I D S P V) with rho using
  [Formula.rename, omega_rename, empty_rename, SyntaxNumeralSyntax.numeral_rename,
   SyntaxVariableSyntax.code_rename, SyntaxForestSyntax.forest_rename, ForcingAtomicCode.identityImages_rename,
   SyntaxMixedImageCodeSyntax.termLists_rename, StructuralListFieldSyntax.field_rename]

source_relation path {m l} (w t A f z T B I D S V x u y o : Fin m) via rho :=
  ⟪substituted(w, B, I, t, f, A, f, x, u) ∧ substituted(w, D, S, A, f, z, T, u, y)
    ∧ substituted(w, V, S, t, f, z, T, x, o)⟫

private structure Inputs {m} (Gamma : Context m) (w z t A f T head B I D S P V x u y o : Fin m) : Prop where
  zf : ZFContext.Evidence Gamma
  hf : Derives Gamma (frame w z t A f T head B I D S P V)
  hp : Derives Gamma (path w t A f z T B I D S V x u y o)

private theorem Inputs.in_body {m l} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) (E : Formula (m+l)) :
    Inputs (Context.add E (raisedContext l Gamma)) (old l w) (old l z) (old l t) (old l A) (old l f)
      (old l T) (old l head) (old l B) (old l I) (old l D) (old l S) (old l P) (old l V)
      (old l x) (old l u) (old l y) (old l o) :=
  ⟨HornBinderRules.zf_body l h.zf E,
    of_eq (frame_rename w z t A f T head B I D S P V (old l)) (HornBinderRules.under_body l h.hf E),
    of_eq (path_rename w t A f z T B I D S V x u y o (old l)) (HornBinderRules.under_body l h.hp E)⟩

private theorem Inputs.hw {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (omega w) := .conjL h.hf
private theorem Inputs.hz {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (empty z) := .conjL (.conjR h.hf)
private theorem Inputs.ht {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (SyntaxNumeralSyntax.numeral 1 t) :=
  .conjL (.conjR (.conjR h.hf))
private theorem Inputs.head {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (SyntaxVariableSyntax.code true w z head) :=
  .conjL (.conjR (.conjR (.conjR h.hf)))
private theorem Inputs.bound {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (SyntaxForestSyntax.forest 1 w (fun _ => head) B) :=
  .conjL (.conjR (.conjR (.conjR (.conjR h.hf))))
private theorem Inputs.identity {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (ForcingAtomicCode.identityImages w A f I) :=
  .conjL (.conjR (.conjR (.conjR (.conjR (.conjR h.hf)))))
private theorem Inputs.lists {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (SyntaxMixedImageCodeSyntax.termLists w A f z T D S) :=
  .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h.hf))))))
private theorem Inputs.zero {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (StructuralListFieldSyntax.field w D z P) :=
  .conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h.hf)))))))
private theorem Inputs.direct {m} {Gamma : Context m} {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) : Derives Gamma (SyntaxForestSyntax.forest 1 w (fun _ => P) V) :=
  .conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR h.hf)))))))

private theorem variable_point {m} {Gamma : Context m} (bound : Bool)
    {w z t A f T head B I D S P V x u y o : Fin m}
    (h : Inputs Gamma w z t A f T head B I D S P V x u y o) (i : Fin m)
    (hi : Derives Gamma (.mem i (SyntaxTermSyntax.limit bound t f)))
    (hc : Derives Gamma (SyntaxVariableSyntax.code bound w i x)) : Derives Gamma (.equal y o) := by
  read_conjunction h.hp as ⟨first, second, direct⟩
  cases bound with
  | true =>
    have below := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff h.zf 1 t i h.ht)) hi
    have emptyi := Derives.disjE below (.botE (.hyp (Or.inl rfl))) (.hyp (Or.inl rfl))
    have iz := OmegaUniversal.empty_unique i z (ZFContext.arithmetic h.zf).base.extensionality emptyi h.hz
    have code := SyntaxVariableImagePoint.code_subst_index true w i x z iz hc
    have field0 := SyntaxCodedMixedTermFields.field_of_substituted h.zf true h.hw code first
    have uh := Derives.impE (.conjL (SyntaxForestFieldValues.field_at h.zf 1 w (fun _ => head) B 0 z u h.hw h.bound h.hz)) (.conjR field0)
    have second' := SyntaxMixedFormulaAtomicSubst.term_source w D S A f z T u y head uh second
    have field1 := SyntaxCodedMixedTermFields.field_of_substituted h.zf true h.hw h.head second'
    have yz := OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic h.zf).base.extensionality h.hw h.hz
    have yp := StructuralListFieldValues.unique h.zf w D z y P h.hw yz (.conjR field1) h.zero
    have field2 := SyntaxCodedMixedTermFields.field_of_substituted h.zf true h.hw code direct
    have op := Derives.impE (.conjL (SyntaxForestFieldValues.field_at h.zf 1 w (fun _ => P) V 0 z o h.hw h.direct h.hz)) (.conjR field2)
    exact eq_trans yp (eq_symm op)
  | false =>
    have field0 := SyntaxCodedMixedTermFields.field_of_substituted h.zf false h.hw hc first
    have cu := ForcingMemberGuard.identity_field h.zf w A f I i u h.identity (.conjL field0) (.conjR field0)
    have field1 := SyntaxCodedMixedTermFields.field_of_substituted h.zf false h.hw cu second
    have field2 := SyntaxCodedMixedTermFields.field_of_substituted h.zf false h.hw hc direct
    exact StructuralListFieldValues.unique h.zf w S i y o h.hw
      (SyntaxVariableDecode.index_natural false w i x hc) (.conjR field1) (.conjR field2)

/-- ALL internal template terms. Singleton bound scope is eliminated by the
original numeral law; free indices remain arbitrary internal naturals. -/
theorem term {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (w z t A f T head B I D S P V x u y o : Fin m)
    (hf : Derives Gamma (frame w z t A f T head B I D S P V))
    (hp : Derives Gamma (path w t A f z T B I D S V x u y o)) : Derives Gamma (.equal y o) := by
  have h : Inputs Gamma w z t A f T head B I D S P V x u y o := ⟨hZ,hf,hp⟩
  apply OriginalTermScopeElimination.eliminate w t f x (.equal y o)
    (SyntaxCodedMixedTermTyping.source_type w B I t f A f x u (.conjL hp))
  intro bound
  cases bound
  · let E := SyntaxTermSyntax.branchWitness false w f x
    have hE : Derives (Context.add E (Context.image Formula.raise Gamma)) E := .hyp (Or.inl rfl)
    exact variable_point false (h.in_body E) (Fin.last m) (.conjL hE) (.conjR hE)
  · let E := SyntaxTermSyntax.branchWitness true w t x
    have hE : Derives (Context.add E (Context.image Formula.raise Gamma)) E := .hyp (Or.inl rfl)
    exact variable_point true (h.in_body E) (Fin.last m) (.conjL hE) (.conjR hE)

source_relation formulaPath {m l} (w t A f z T B I D S V n q Y O : Fin m) via rho :=
  ⟪SyntaxMixedFormulaJudgmentSyntax.substituted(w, B, I, t, f, A, f, n, q)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, D, S, A, f, z, T, q, Y)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, V, S, t, f, z, T, n, O)⟫

/-- Cancel the two actual substitutions against the direct path, using
    the field comparison for each term in the extended context. -/
theorem formula {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (w z t A f T head B I D S P V n q Y O : Fin m)
    (hf : Derives Gamma (frame w z t A f T head B I D S P V))
    (hp : Derives Gamma (formulaPath w t A f z T B I D S V n q Y O)) : Derives Gamma (.equal Y O) := by
  read_conjunction hp as ⟨first, second, direct⟩
  apply ForcingQueryComposition.cancel_two_instantiation_steps hZ w T t f A f z B I D S V S
    n q Y O (.conjL hf) first second direct
  intro l Δ r x u y o zf carry first second direct
  exact term zf (r w) (r z) (r t) (r A) (r f) (r T) (r head) (r B) (r I) (r D) (r S) (r P) (r V)
    x u y o (of_eq (frame_rename _ _ _ _ _ _ _ _ _ _ _ _ _ r) (carry hf)) (.conjI first (.conjI second direct))

private theorem at_bound_map {k m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (order : Bool) (Reln : Source.Formula (k+2)) (w z A f T D S P head q Y V : Fin m) (v : Fin 4 → Fin m)
    (hw : Derives Gamma (omega w)) (hz : Derives Gamma (empty z))
    (hh : Derives Gamma (SyntaxVariableSyntax.code true w z head))
    (hp : Derives Gamma (SyntaxTermSyntax.term w z T P))
    (hl : Derives Gamma (SyntaxMixedImageCodeSyntax.termLists w A f z T D S))
    (hd : Derives Gamma (StructuralListFieldSyntax.field w D z P))
    (hm : Derives Gamma (ForcingGuardCode.matrix order Reln w A f head q v))
    (hq : Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted w D S A f z T q Y))
    (hv : Derives Gamma (SyntaxForestSyntax.forest 1 w (fun _ => P) V)) :
    Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted w V S (v 0) f z T (v 1) Y) := by
  have hf : Derives Gamma (frame w z (v 0) A f T head (v 2) (v 3) D S P V) :=
    .conjI hw (.conjI hz (.conjI (.conjL hm) (.conjI hh (.conjI (.conjL (.conjR (.conjR hm)))
      (.conjI (.conjL (.conjR (.conjR (.conjR (.conjR hm))))) (.conjI hl (.conjI hd hv)))))))
  have htV := ForcingAtomicCode.bound_forest_typed hZ w (v 0) z T V (fun _ => P)
    hw (.conjL hm) (.conjL hp) (fun _ => hp) hv
  have htN := Derives.conjR (.conjL (.conjR hm))
  have he := SyntaxMixedFormulaOutputInduction.actual_exists hZ w V S (v 0) f z T (v 1) hw (.conjI htN (.conjI htV (.conjR hl)))
  obtain_object hE : E := SyntaxMixedFormulaJudgmentSyntax.substituted w.castSucc V.castSucc S.castSucc (v 0).castSucc
    f.castSucc z.castSucc T.castSucc (v 1).castSucc (Fin.last m) from he in Delta : Gamma
  move_facts (SourceLogic.under · E) with [hf => hf1 : frame_rename, hm => hm1 : ForcingGuardCode.matrix_rename,
    hq => hq1 : SyntaxMixedFormulaJudgmentSyntax.substituted_rename]
  have hfirst := Derives.conjR (.conjR (.conjR (.conjR (.conjR hm1))))
  have eq := formula (ZFContext.under hZ E) w.castSucc z.castSucc (v 0).castSucc A.castSucc f.castSucc T.castSucc
    head.castSucc (v 2).castSucc (v 3).castSucc D.castSucc S.castSucc P.castSucc V.castSucc
    (v 1).castSucc q.castSucc Y.castSucc (Fin.last m) hf1 (.conjI hfirst (.conjI hq1 hE))
  have out := SyntaxMixedFormulaJudgmentSubst.subst_q w.castSucc V.castSucc S.castSucc (v 0).castSucc
    f.castSucc z.castSucc T.castSucc (v 1).castSucc (Fin.last m) Y.castSucc (eq_symm eq) hE
  exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w V S (v 0) f z T (v 1) Y Fin.castSucc).symm out

/-- Actual guard matrix followed by ONE raw query. The direct singleton
table and independent formula output are produced internally, then the
output is identified with SAME raw Y by the existing full cancellation. -/
theorem from_matrix {k m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (order : Bool) (Reln : Source.Formula (k+2)) (w z A f T D S P head q Y : Fin m) (v : Fin 4 → Fin m)
    (hw : Derives Gamma (omega w)) (hz : Derives Gamma (empty z))
    (hh : Derives Gamma (SyntaxVariableSyntax.code true w z head))
    (hp : Derives Gamma (SyntaxTermSyntax.term w z T P))
    (hl : Derives Gamma (SyntaxMixedImageCodeSyntax.termLists w A f z T D S))
    (hd : Derives Gamma (StructuralListFieldSyntax.field w D z P))
    (hm : Derives Gamma (ForcingGuardCode.matrix order Reln w A f head q v))
    (hq : Derives Gamma (SyntaxMixedFormulaJudgmentSyntax.substituted w D S A f z T q Y)) :
    Derives Gamma (ForcingGuardOpening.direct w z f T P S (v 0) (v 1) Y) := by
  have he := SyntaxForests.exists_forest hZ 1 w (fun _ => P) hw (.conjI (SyntaxTerms.range hZ w z T P hw hp) (.eqRefl w))
  obtain_object hE : E := (Formula.mem (Fin.last m) w.castSucc).conj
    (SyntaxForestSyntax.forest 1 w.castSucc (fun _ => P.castSucc) (Fin.last m)) from he in Delta : Gamma
  have out := at_bound_map (ZFContext.under hZ E) order Reln w.castSucc z.castSucc A.castSucc f.castSucc T.castSucc
    D.castSucc S.castSucc P.castSucc head.castSucc q.castSucc Y.castSucc (Fin.last m) (fun i => (v i).castSucc)
    (of_eq (omega_rename w Fin.castSucc) (SourceLogic.under hw E))
    (of_eq (empty_rename z Fin.castSucc) (SourceLogic.under hz E))
    (of_eq (SyntaxVariableSyntax.code_rename true w z head Fin.castSucc) (SourceLogic.under hh E))
    (of_eq (SyntaxTermSyntax.term_rename w z T P Fin.castSucc) (SourceLogic.under hp E))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename w A f z T D S Fin.castSucc) (SourceLogic.under hl E))
    (of_eq (StructuralListFieldSyntax.field_rename w D z P Fin.castSucc) (SourceLogic.under hd E))
    (of_eq (ForcingGuardCode.matrix_rename order Reln w A f head q v Fin.castSucc) (SourceLogic.under hm E))
    (of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w D S A f z T q Y Fin.castSucc) (SourceLogic.under hq E)) (.conjR hE)
  have result : Derives Delta (raised_coords% ForcingGuardOpening.direct 1 (w z f T P S) (v 0).castSucc (v 1).castSucc Y.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxForestSyntax.forest_rename,
      SyntaxMixedFormulaJudgmentSyntax.substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.conjI (.conjR hE) out)
  exact of_eq (ForcingGuardOpening.direct_rename w z f T P S (v 0) (v 1) Y Fin.castSucc).symm result

source_relation compilerInput {k m l} (order : Bool) (Reln : Source.Formula (k+2)) (w z A f T D S P head q Y : Fin m) via rho :=
  ⟪omega(w) ∧ empty(z) ∧ SyntaxVariableSyntax.code(true, w, z, head) ∧ SyntaxTermSyntax.term(w, z, T, P)
    ∧ SyntaxMixedImageCodeSyntax.termLists(w, A, f, z, T, D, S)
    ∧ StructuralListFieldSyntax.field(w, D, z, P) ∧ ForcingGuardCode.compiled(order, Reln, w, A, f, head, q)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, D, S, A, f, z, T, q, Y)⟫

/-- Both original member AND order compilers. All four compiler witnesses
and the direct singleton table are internal, with the actual free table S
preserved exactly; no fixed-layout or desired-output premise is required. -/
theorem from_compiled {k m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (order : Bool) (Reln : Source.Formula (k+2)) (w z A f T D S P head q Y : Fin m)
    (hi : Derives Gamma (compilerInput order Reln w z A f T D S P head q Y)) :
    Derives Gamma (ForcingGuardOpening.result order Reln w z f T P S A head q Y) := by
  have hc := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hi))))))
  obtain_objects 4, hE : E := ForcingGuardCode.body order Reln w A f head q from hc in Delta : Gamma
  have h := of_eq (compilerInput_rename order Reln w z A f T D S P head q Y (old 4)) (HornBinderRules.under_body 4 hi E)
  read_conjunction h as ⟨_, h1 @ ⟨_, h2 @ ⟨_, h3 @ ⟨_, h4 @ ⟨_, h5 @ ⟨_, h6⟩⟩⟩⟩⟩⟩
  have out := from_matrix (HornBinderRules.zf_body 4 hZ E) order Reln (old 4 w) (old 4 z) (old 4 A) (old 4 f)
    (old 4 T) (old 4 D) (old 4 S) (old 4 P) (old 4 head) (old 4 q) (old 4 Y) (slot 4)
    (.conjL h) (.conjL h1) (.conjL h2) (.conjL h3) (.conjL h4) (.conjL h5) hE (.conjR h6)
  have result : Derives Delta (mapped_coords% (ForcingGuardOpening.result order Reln) [old 4] (w z f T P S A head q Y)) := by
    apply HornBinderRules.intro_many 4 _ (slot 4)
    exact of_eq (by simp only [ForcingGuardOpening.body, ForcingGuardOpening.data_rename, assign_old, assign_slot]; rfl)
      (.conjI hE out)
  exact of_eq (ForcingGuardOpening.result_rename order Reln w z f T P S A head q Y (old 4)).symm result

def openedInput {k m} (order : Bool) (Reln : Source.Formula (k+2))
    (w z a f alpha b A B t R S n x Parent own head q Y : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) : Formula m :=
  (ForcingFreshParentOpening.data w z a f alpha b A B t R S n x Parent v u).conj
    ((SyntaxMixedImageHead.head w alpha f own head).conj
      ((ForcingGuardCode.compiled order Reln w alpha f head q).conj
        (SyntaxMixedFormulaJudgmentSyntax.substituted w (u 7) (v 9) alpha f z B q Y)))

/-- ACTUAL consumer of the accepted whole-parent opening. Its cons table
generates the needed bound-zero field internally. List types come from the
same weak-image records and source successor. The compiler's own zero is
internally aligned; no supplied field/type/body/map-equality answer. -/
theorem from_opened {k m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (order : Bool) (Reln : Source.Formula (k+2))
    (w z a f alpha b A B t R S n x Parent own head q Y : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (hi : Derives Gamma (openedInput order Reln w z a f alpha b A B t R S n x Parent own head q Y v u)) :
    Derives Gamma (ForcingGuardOpening.result order Reln w z f B t (v 9) alpha head q Y) := by
  read_conjunction hi as ⟨hop @ ⟨source @ ⟨hw, hz, hs, _, _, _, ht, _⟩, images, _⟩, _⟩
  have lists := SyntaxMixedImageCodePairs.term_lists w (v 6) (v 7) a f z B (v 8) (v 9)
    (.conjR (.conjR (.conjR (.conjR images))))
  have cons := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hop)))))))
  have typedD := TypedArgumentListConstruction.cons_list hZ w a alpha z B t (v 8) (u 7) hw ht (.conjL lists) cons hs
  have typed : Derives Gamma (SyntaxMixedImageCodeSyntax.termLists w alpha f z B (u 7) (v 9)) :=
    .conjI typedD (.conjR lists)
  have zero := StructuralListFieldCons.zero_value hZ w t (v 8) (u 7) z hw (SyntaxTerms.range hZ w z B t hw ht)
    (.conjL (.conjL (.conjR (.conjR (.conjL lists))))) cons hz
  have hh := Derives.conjL (.conjR hi)
  have oz := OmegaUniversal.empty_unique own z (ZFContext.arithmetic hZ).base.extensionality (.conjL hh) hz
  have head0 := SyntaxVariableImagePoint.code_subst_index true w own head z oz (.conjL (.conjR hh))
  exact from_compiled hZ order Reln w z alpha f B (u 7) (v 9) t head q Y
    (.conjI hw (.conjI hz (.conjI head0 (.conjI ht (.conjI typed (.conjI zero
      (.conjI (.conjL (.conjR (.conjR hi))) (.conjR (.conjR (.conjR hi))))))))))

end PPAC.Migration.ForcingRawGuardOpening
