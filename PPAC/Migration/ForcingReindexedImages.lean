import PPAC.Migration.ForcingSubstitutionComposition
import PPAC.Migration.ObjectConjunction
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.ForcingBinderFormula
import PPAC.Migration.Internal.SyntaxTermImagePushBoth

/-! Reuse the original target-index push of BOTH complete term-image graphs.
The old decoded graphs, pushed graphs and new original list codes are produced
under six object existential binders. No pointwise map answer is an input. -/
namespace PPAC.Migration.ForcingReindexedImages
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax GraphSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedImageCodeSyntax (encodings encodings_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation data {m l} (w a b c d C D R S I J : Fin m) (v : Fin 6 → Fin m) via ρ :=
  ⟪encodings(w, v @ 0, v @ 1, a, b, c, d, R, S)
    ∧ SyntaxTermImagePushBoth.both(w, I, J, c, d, C, D, v @ 0, v @ 1, a, b, v @ 2, v @ 3)
    ∧ encodings(w, v @ 2, v @ 3, a, b, C, D, v @ 4, v @ 5)⟫

def body {m} (w a b c d C D R S I J : Fin m) : Formula (m+6) :=
  data (old 6 w) (old 6 a) (old 6 b) (old 6 c) (old 6 d) (old 6 C) (old 6 D)
    (old 6 R) (old 6 S) (old 6 I) (old 6 J) (slot 6)

def produced {m} (w a b c d C D R S I J : Fin m) : Formula m :=
  existsMany 6 (body w a b c d C D R S I J)

derive_rename produced {m l} (w a b c d C D R S I J) with ρ using [existsMany_rename, body, data_rename, lift_old, lift_slot]

private theorem at_push {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b c d C D R S I J r s g h : Fin m)
    (hw : Derives Γ (omega w)) (he : Derives Γ (encodings w r s a b c d R S))
    (hp : Derives Γ (SyntaxTermImagePushBoth.both w I J c d C D r s a b g h)) :
    Derives Γ (produced w a b c d C D R S I J) := by
  obtain_objects 2, E := mapped_coords% encodings [old 2] (w g h a b C D) (slot 2 0) (slot 2 1) from (SyntaxMixedImageCodePairs.exists_codes hZ w g h a b C D hw
      (SyntaxTermImagePushBoth.target_maps w I J c d C D r s a b g h hp)) in Δ : Γ
  move_facts (HornBinderRules.under_body 2 · E) with [he => he2 : encodings_rename,
    hp => hp2 : SyntaxTermImagePushBoth.both_rename]
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hd : Derives Δ (mapped_coords% data [old 2] (w a b c d C D R S I J)
      (Fin.cases (old 2 r) (Fin.cases (old 2 s) (Fin.cases (old 2 g) (Fin.cases (old 2 h) (SyntaxAtomSyntax.two (slot 2 0) (slot 2 1))))))) :=
    .conjI he2 (.conjI hp2 hE)
  have ho : Derives Δ (mapped_coords% produced [old 2] (w a b c d C D R S I J)) := by
    apply HornBinderRules.intro_many 6 _
      (Fin.cases (old 2 r) (Fin.cases (old 2 s) (Fin.cases (old 2 g) (Fin.cases (old 2 h) (SyntaxAtomSyntax.two (slot 2 0) (slot 2 1))))))
    exact of_eq (by simp only [body, data_rename, assign_old, assign_slot]) hd
  exact of_eq (produced_rename w a b c d C D R S I J (old 2)).symm ho

private theorem at_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b c d C D R S I J r s : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxIndexMapSyntax.maps w I J c d C D))
    (he : Derives Γ (encodings w r s a b c d R S)) : Derives Γ (produced w a b c d C D R S I J) := by
  obtain_objects 2, E := mapped_coords% SyntaxTermImagePushBoth.both [old 2] (w I J c d C D r s a b) (slot 2 0) (slot 2 1) from (SyntaxTermImagePushBoth.exists_both hZ w I J c d C D r s a b hw hm
      (.conjI (.conjL (.conjL he)) (.conjL (.conjR he)))) in Δ : Γ
  have ho := at_push (HornBinderRules.zf_body 2 hZ E)
    (old 2 w) (old 2 a) (old 2 b) (old 2 c) (old 2 d) (old 2 C) (old 2 D)
    (old 2 R) (old 2 S) (old 2 I) (old 2 J) (old 2 r) (old 2 s) (slot 2 0) (slot 2 1)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw E))
    (of_eq (encodings_rename w r s a b c d R S (old 2)) (HornBinderRules.under_body 2 he E)) (.hyp (Or.inl rfl))
  exact of_eq (produced_rename w a b c d C D R S I J (old 2)).symm ho

/-- Complete original graph/list operations, not supplied covariance laws. -/
theorem produce {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b c d C D R S I J : Fin m)
    (hw : Derives Γ (omega w)) (hm : Derives Γ (SyntaxIndexMapSyntax.maps w I J c d C D))
    (ht : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a b c d R S)) :
    Derives Γ (produced w a b c d C D R S I J) := by
  obtain_objects 2, E := encodings (old 2 w) (slot 2 0) (slot 2 1) (old 2 a) (old 2 b) (old 2 c) (old 2 d) (old 2 R) (old 2 S)
    from (SyntaxMixedImageCodePairs.exists_graphs hZ w a b c d R S hw ht) in Δ : Γ
  have ho := at_graphs (HornBinderRules.zf_body 2 hZ E)
    (old 2 w) (old 2 a) (old 2 b) (old 2 c) (old 2 d) (old 2 C) (old 2 D)
    (old 2 R) (old 2 S) (old 2 I) (old 2 J) (slot 2 0) (slot 2 1)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw E))
    (of_eq (SyntaxIndexMapSyntax.maps_rename w I J c d C D (old 2)) (HornBinderRules.under_body 2 hm E)) (.hyp (Or.inl rfl))
  exact of_eq (produced_rename w a b c d C D R S I J (old 2)).symm ho

/-- Each actual new field is the original target rename of the SAME old
field. Source bound/free is only a selector; its output category is arbitrary. -/
theorem field_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool)
    (w a b c d C D R S I J i u t : Fin m) (v : Fin 6 → Fin m)
    (hd : Derives Γ (data w a b c d C D R S I J v))
    (hu : Derives Γ ((Formula.mem i (SyntaxTermSyntax.limit bound a b)).conj
      (StructuralListFieldSyntax.field w (SyntaxIndexMapSyntax.selectMap bound R S) i u))) :
    Derives Γ (((Formula.mem i (SyntaxTermSyntax.limit bound a b)).conj
      (StructuralListFieldSyntax.field w (SyntaxIndexMapSyntax.selectMap bound (v 4) (v 5)) i t)).iff
      (SyntaxRenameTermSyntax.renamed w I J c d C D u t)) := by
  have he := SyntaxCodedMixedTermFields.selected_encoded bound w (v 0) (v 1) a b c d R S (.conjL hd)
  have hn := SyntaxCodedMixedTermFields.selected_encoded bound w (v 2) (v 3) a b C D (v 4) (v 5) (.conjR (.conjR hd))
  have hp : Derives Γ (SyntaxTermImagePushSyntax.pushed w I J c d C D
      (SyntaxIndexMapSyntax.selectMap bound (v 0) (v 1)) (SyntaxTermSyntax.limit bound a b)
      (SyntaxIndexMapSyntax.selectMap bound (v 2) (v 3))) := by
    cases bound
    · exact .conjR (.conjL (.conjR hd))
    · exact .conjL (.conjL (.conjR hd))
  have hEdge := Derives.impE (.conjR (SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ _ _ he)) hu
  have hPush := SyntaxTermImagePushGraph.at_value hZ w I J c d C D
    (SyntaxIndexMapSyntax.selectMap bound (v 0) (v 1)) (SyntaxTermSyntax.limit bound a b)
    (SyntaxIndexMapSyntax.selectMap bound (v 2) (v 3)) i u t hp hEdge
  have hNew := SyntaxMixedImageCodeFields.edges _ _ _ _ _ _ i t hn
  exact SyntaxTypeLocalTransfer.iff_trans (.conjI (.conjR hNew) (.conjL hNew)) hPush

source_relation private termInput {m l} (w a b c d C D R S I J F G P Q x u t o : Fin m) (v : Fin 6 → Fin m) via ρ :=
  (omega w).conj ((data w a b c d C D R S I J v).conj
    ((IndexTermRenameTransportSyntax.realization w I J F G c d C D P Q).conj
      ((SyntaxCodedMixedTermSyntax.substituted w R S a b c d x u).conj
        ((SyntaxCodedMixedTermSyntax.substituted w P Q c d C D u t).conj
          (SyntaxCodedMixedTermSyntax.substituted w (v 4) (v 5) a b C D x o)))))
  naturality_by simp only [termInput, Formula.rename, omega_rename, data_rename,
    IndexTermRenameTransportSyntax.realization_rename, SyntaxCodedMixedTermSyntax.substituted_rename]

/-- The root term comparison follows the SAME old and newly produced
fields. Arbitrary internal indices are eliminated by the existing two
variable branches; the desired comparison is never an input. -/
private theorem term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b c d C D R S I J F G P Q x u t o : Fin m) (v : Fin 6 → Fin m)
    (hi : Derives Γ (termInput w a b c d C D R S I J F G P Q x u t o v)) :
    Derives Γ (.equal t o) := by
  have h0 := Derives.conjL (.conjR (.conjR (.conjR hi)))
  have ht := SyntaxCodedMixedTermTyping.source_type w R S a b c d x u h0
  apply OriginalTermScopeElimination.eliminate w a b x (.equal t o) ht
  intro bound
  let E := SyntaxTermSyntax.branchWitness bound w (SyntaxTermSyntax.limit bound a b) x
  let Δ := Context.add E (Context.image Formula.raise Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hZ1 := ZFContext.under hZ E
  have h1 := of_eq (termInput_rename w a b c d C D R S I J F G P Q x u t o v Fin.castSucc) (under hi E)
  read_conjunction h1 as ⟨hw1, hd, hr, hOld, hNext, hNew⟩
  have hCode : Derives Δ (SyntaxVariableSyntax.code bound w.castSucc (Fin.last m) x.castSucc) := .conjR hE
  have hOldLists := SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjL hd)
  have hOldField := Derives.impE (.conjL (raised_coords% (SyntaxCodedMixedTermFields.at_field hZ1 bound) 1 (w R S a b c d x u) (Fin.last m)
    hw1 hOldLists hCode)) hOld
  have hNewLists := SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ (.conjR (.conjR hd))
  have hNewField := SyntaxCodedMixedTermFields.field_of_substituted hZ1 bound hw1 hCode hNew
  have hDirect := Derives.impE (.conjL (raised_coords% (field_iff hZ1 bound) 1 (w a b c d C D R S I J)
    (Fin.last m) u.castSucc o.castSucc (fun i => (v i).castSucc) hd hOldField)) hNewField
  have hSequential := raised_coords% (IndexTermRenameTransport.term_reverse hZ1) 1 (w I J F G c d C D P Q u t) hw1 hr hNext
  exact raised_coords% (SyntaxRenameTermUnique.unique hZ1) 1 (w I J c d C D u t o) hw1 hSequential hDirect

source_relation comparisonInput {m l} (w a b c d C D R S I J F G P Q n u t o : Fin m) (v : Fin 6 → Fin m) via ρ :=
  ⟪omega(w) ∧ data(w, a, b, c, d, C, D, R, S, I, J, v)
    ∧ IndexTermRenameTransportSyntax.realization(w, I, J, F, G, c, d, C, D, P, Q)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, R, S, a, b, c, d, n, u)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, P, Q, c, d, C, D, u, t)
    ∧ SyntaxMixedFormulaJudgmentSyntax.substituted(w, v @ 4, v @ 5, a, b, C, D, n, o)⟫

/-- Produce and eliminate all four identity-index/image witnesses. Only
actual push/realization records and three actual formula queries remain. -/
theorem compare {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b c d C D R S I J F G P Q n u t o : Fin m) (v : Fin 6 → Fin m)
    (hi : Derives Γ (comparisonInput w a b c d C D R S I J F G P Q n u t o v)) : Derives Γ (.equal t o) := by
  read_conjunction hi as ⟨hw, hData, hReal, h0, h1, h3⟩
  apply ForcingQueryComposition.cancel_two_instantiation_steps hZ w D a b c d C R S P Q
    (v 4) (v 5) n u t o hw h0 h1 h3
  intro l Δ r x u t o zf carry first second direct
  exact term zf (r w) (r a) (r b) (r c) (r d) (r C) (r D) (r R) (r S) (r I) (r J) (r F) (r G) (r P) (r Q)
    x u t o (r ∘ v) (.conjI (of_eq (omega_rename w r) (carry hw))
      (.conjI (of_eq (data_rename w a b c d C D R S I J v r) (carry hData))
        (.conjI (of_eq (IndexTermRenameTransportSyntax.realization_rename _ _ _ _ _ _ _ _ _ _ _ r) (carry hReal))
          (.conjI first (.conjI second direct)))))

end PPAC.Migration.ForcingReindexedImages
