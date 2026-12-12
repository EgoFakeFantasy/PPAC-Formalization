import PPAC.Migration.ForcingSubstitutionComposition
import PPAC.Migration.ObjectConjunction
import PPAC.Migration.ForcingScopeIdentity
import PPAC.Migration.ForcingProofUniversal
import PPAC.Migration.Internal.SyntaxCodedMixedTermFields
import PPAC.Migration.Internal.IndexTermImageCodeFields

/-! Original fresh FIRST-free-slot weak/abstract cancellation. All runtime
scope, index, term and formula values stay internal. Use existing exact
fields and the completed full formula diagram, not a new recursion/induction. -/
namespace PPAC.Migration.ForcingFreshBackground
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxCodedMixedTermSyntax (substituted substituted_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000
attribute [local irreducible] NaturalRecursionSyntax.matrix

source_relation private freeInput {m l} (w z b A B I J R S K H i x u t : Fin m) via ρ :=
  (omega w).conj ((SyntaxFreeShiftSyntax.shiftCode w b B J).conj
    ((IndexTermImageCodeSyntax.environment w I J R S z b z B).conj
      ((SyntaxTopCodedEnvironmentSyntax.abstractCoded w z b A B K H).conj
        ((Formula.mem i b).conj ((SyntaxVariableSyntax.code false w i x).conj
          ((substituted w R S z b z B x u).conj (substituted w K H z B A b u t)))))))
  naturality_by simp only [freeInput, Formula.rename, omega_rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    IndexTermImageCodeSyntax.environment_rename, SyntaxTopCodedEnvironmentSyntax.abstractCoded_rename,
    SyntaxVariableSyntax.code_rename, substituted_rename]

/-- OLD free i -> fresh-free successor j -> OLD free i, in the ACTUAL
converted shift and original abstract-prefix fields. Both graph and index
witnesses are generated/eliminated inside the object derivation. -/
private theorem free_at {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B I J R S K H i x u t : Fin m)
    (hi : Derives Γ (freeInput w z b A B I J R S K H i x u t)) : Derives Γ (.equal x t) := by
  with_zf hZ as hZ1 : obtain_object hE0 : E0 := (SyntaxMapCodeSyntax.encoded w.castSucc (Fin.last m) b.castSucc B.castSucc J.castSucc).conj
    (SyntaxFreeShiftSyntax.shiftMap w.castSucc b.castSucc B.castSucc (Fin.last m)) from (.conjL (.conjR hi)) in Δ1 : Γ
  have h1 := of_eq (freeInput_rename w z b A B I J R S K H i x u t Fin.castSucc) (under hi E0)
  have hj := InsertExistence.exists_insert i.castSucc i.castSucc
    (ZFContext.arithmetic hZ1).base.pairing (ZFContext.arithmetic hZ1).base.union
  with_zf hZ1 as hZ2 : obtain_object hE1 : E1 := successor (Fin.last (m+1)) (old 2 i) from hj in Δ2 : Δ1
  have h2 := of_eq (raised_coords% freeInput_rename 1 (w z b A B I J R S K H i x u t) Fin.castSucc) (under h1 E1)
  read_conjunction h2 as ⟨hw2, _, hEnv, hAbs, hIndex, hX, h0, h1q⟩
  have hGraph : Derives Δ2 ((SyntaxMapCodeSyntax.encoded (old 2 w) (Fin.last m).castSucc (old 2 b) (old 2 B) (old 2 J)).conj
      (SyntaxFreeShiftSyntax.shiftMap (old 2 w) (old 2 b) (old 2 B) (Fin.last m).castSucc)) :=
    of_eq (by simp only [E0, Formula.raise, Formula.rename, SyntaxMapCodeSyntax.encoded_rename,
      SyntaxFreeShiftSyntax.shiftMap_rename]; rfl) (under hE0 E1)
  have hedge := Derives.impE (.conjR (SyntaxFreeShiftGraph.edge_iff (old 2 b) (Fin.last m).castSucc
    (old 2 i) (Fin.last (m+1)) (SyntaxFreeShiftGraph.to_graph _ _ _ _ (.conjR hGraph)))) (.conjI hIndex hE1)
  have hField := Derives.impE (.conjL (mapped_coords% (SyntaxCodedMixedTermFields.at_field hZ2 false) [old 2] (w R S z b z B x u i)
    hw2 (IndexTermImageCodeTyping.environment_lists _ _ _ _ _ _ _ _ _ hEnv) hX)) h0
  have hU := Derives.impE (.conjL (IndexTermImageCodeFields.at_edge hZ2 false (old 2 w) (old 2 J) (old 2 S)
    (old 2 b) (old 2 z) (old 2 B) (Fin.last m).castSucc (old 2 i) (Fin.last (m+1)) (old 2 u)
    (.conjR hEnv) (.conjL hGraph) hedge)) hField
  have hFieldAbs := Derives.impE (.conjL (mapped_coords% (SyntaxCodedMixedTermFields.at_field hZ2 false) [old 2] (w K H z B A b u t) (Fin.last (m+1))
    hw2 (SyntaxTopCodedEnvironmentTyping.abstract_lists _ _ _ _ _ _ _ hAbs) hU)) h1q
  have hT := Derives.impE (.conjL (mapped_coords% (SyntaxTopCodedEnvironmentFields.abstract_free hZ2) [old 2] (w z b A B K H)
    (Fin.last (m+1)) (old 2 i) (old 2 t) hw2 hAbs hIndex hE1)) hFieldAbs
  exact SyntaxVariables.unique hZ2 false (old 2 w) (old 2 i) (old 2 x) (old 2 t) hw2 hX hT

theorem term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B I J R S K H x u t : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S z b z B))
    (hAbs : Derives Γ (SyntaxTopCodedEnvironmentSyntax.abstractCoded w z b A B K H))
    (h0 : Derives Γ (substituted w R S z b z B x u))
    (h1 : Derives Γ (substituted w K H z B A b u t)) : Derives Γ (.equal x t) := by
  apply OriginalTermScopeElimination.eliminate w z b x (.equal x t)
    (SyntaxCodedMixedTermTyping.source_type w R S z b z B x u h0)
  intro bound
  cases bound
  · let E := SyntaxTermSyntax.branchWitness false w b x
    let Δ := Context.add E (Context.image Formula.raise Γ)
    have hE : Derives Δ E := .hyp (Or.inl rfl)
    have hp := free_at (ZFContext.under hZ E) w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc I.castSucc J.castSucc
      R.castSucc S.castSucc K.castSucc H.castSucc (Fin.last m) x.castSucc u.castSucc t.castSucc
      (.conjI (of_eq (omega_rename w Fin.castSucc) (under hw E)) (.conjI
        (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename w b B J Fin.castSucc) (under hShift E)) (.conjI
          (of_eq (IndexTermImageCodeSyntax.environment_rename w I J R S z b z B Fin.castSucc) (under hEnv E)) (.conjI
            (of_eq (SyntaxTopCodedEnvironmentSyntax.abstractCoded_rename w z b A B K H Fin.castSucc) (under hAbs E)) (.conjI
              (.conjL hE) (.conjI (.conjR hE) (.conjI
                (of_eq (substituted_rename w R S z b z B x u Fin.castSucc) (under h0 E))
                (of_eq (substituted_rename w K H z B A b u t Fin.castSucc) (under h1 E)))))))))
    exact hp
  · let E := SyntaxTermSyntax.branchWitness true w z x
    let Δ := Context.add E (Context.image Formula.raise Γ)
    have hE : Derives Δ E := .hyp (Or.inl rfl)
    exact .botE (.impE (OmegaSyntax.empty_at z.castSucc (Fin.last m)
      (of_eq (empty_rename z Fin.castSucc) (under hz E))) (.conjL hE))

private def four {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

/-- Reuse the SAME promoted free identity and SAME converted free table for
both the direct edge and the final identity edge. No extra free table choice. -/
def frame {m} (w z b A B G I J R S K H I2 R2 : Fin m) (v : Fin 4 → Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((SyntaxFreeShiftSyntax.shiftCode w b B J).conj
    ((IndexTermImageCodeSyntax.environment w I J R S z b z B).conj
      ((SyntaxTopCodedEnvironmentSyntax.abstractCoded w z b A B K H).conj
        ((SyntaxIdentityMapSyntax.identityCode w A I2).conj
          ((IndexTermImageCodeSyntax.converted true w I2 R2 A A b).conj
            (ForcingScopeIdentity.promotedData w z b A G v)))))))

derive_rename frame {m l} (w z b A B G I J R S K H I2 R2 : Fin m) (v : Fin 4 → Fin m) (ρ : Fin m → Fin l) by
  simp only [frame, Formula.rename, omega_rename, empty_rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    IndexTermImageCodeSyntax.environment_rename, SyntaxTopCodedEnvironmentSyntax.abstractCoded_rename,
    SyntaxIdentityMapSyntax.identityCode_rename, IndexTermImageCodeSyntax.converted_rename, ForcingScopeIdentity.promotedData_rename]

private theorem identity_env {m} {Γ : Context m} (w z b A G I2 R2 : Fin m) (v : Fin 4 → Fin m)
    (hBound : Derives Γ (IndexTermImageCodeSyntax.converted true w I2 R2 A A b))
    (hProm : Derives Γ (ForcingScopeIdentity.promotedData w z b A G v)) :
    Derives Γ (IndexTermImageCodeSyntax.environment w I2 (v 1) R2 (v 3) A b A b) :=
  .conjI hBound (.conjR (.conjL (.conjR (.conjR hProm))))

theorem term_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B G I J R S K H I2 R2 : Fin m) (v : Fin 4 → Fin m)
    (hi : Derives Γ (frame w z b A B G I J R S K H I2 R2 v)) :
    Derives Γ (ForcingTermDiagram.diagram w (four z z A A) (four b B b b)
      (four R K R2 (v 2)) (four S H (v 3) (v 3))) := by
  assume_object [5] E in_context Δ with_fact hE
  have h5 := of_eq (frame_rename w z b A B G I J R S K H I2 R2 v (old 5)) (HornBinderRules.under_body 5 hi E)
  have hZ5 := HornBinderRules.zf_body 5 hZ E
  read_conjunction h5 as ⟨hw, hz, hShift, hEnv, hAbs, hIA, hCB, hProm⟩
  have hXT := mapped_coords% (term hZ5) [old 5] (w z b A B I J R S K H) (slot 5 0) (slot 5 1) (slot 5 2)
    hw hz hShift hEnv hAbs (.conjL hE) (.conjL (.conjR hE))
  have hTY := ForcingBinderFormula.identity_term_output hZ5 (old 5 w) (old 5 A) (old 5 b)
    (old 5 I2) (old 5 (v 1)) (old 5 R2) (old 5 (v 3)) (slot 5 2) (slot 5 3)
    hw hIA (.conjL (.conjR hProm)) (identity_env _ _ _ _ _ _ _ _ hCB hProm)
    (.conjL (.conjR (.conjR hE)))
  have hXO := ForcingScopeIdentity.promoted_term_identity hZ5 (old 5 w) (old 5 z) (old 5 b) (old 5 A) (old 5 G)
    (slot 5 0) (slot 5 4) (fun i => old 5 (v i)) hw hz hProm (.conjR (.conjR (.conjR hE)))
  exact eq_trans (eq_symm hTY) (eq_trans (eq_symm hXT) hXO)

/-- The full INTERNAL formula induction is REUSED, not repeated. Literal
same G direct output comes from the completed promoted-code consumer. -/
private theorem compare_promoted {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B G W Q I J R S K H : Fin m) (v : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hShift : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S z b z B))
    (hKM : Derives Γ (SyntaxTopCodedEnvironmentSyntax.abstractCoded w z b A B K H))
    (hProm : Derives Γ (ForcingScopeIdentity.promotedData w z b A G v))
    (hWeak : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z b z B G W))
    (hAbs : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W Q)) : Derives Γ (.equal Q G) := by
  have hAQ := Derives.impE (.conjL (SyntaxTopFormulaCodes.abstract_at_codes hZ w z b A B W Q K H hw hKM)) hAbs
  apply ForcingQueryComposition.cancel_two_instantiation_steps hZ w b z b z B A R S K H (v 2) (v 3)
    G W Q G hw hWeak hAQ (.conjL (.conjR (.conjR (.conjR hProm))))
  intro l Δ r x u t o zf carry first second direct
  have omega' := of_eq (omega_rename w r) (carry hw)
  have zero' := of_eq (empty_rename z r) (carry hz)
  have hx := term zf (r w) (r z) (r b) (r A) (r B) (r I) (r J) (r R) (r S) (r K) (r H) x u t
    omega' zero' (of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ r) (carry hShift))
    (of_eq (IndexTermImageCodeSyntax.environment_rename _ _ _ _ _ _ _ _ _ r) (carry hEnv))
    (of_eq (SyntaxTopCodedEnvironmentSyntax.abstractCoded_rename _ _ _ _ _ _ _ r) (carry hKM)) first second
  exact eq_trans (eq_symm hx) (ForcingScopeIdentity.promoted_term_identity zf (r w) (r z) (r b) (r A) (r G)
    x o (r ∘ v) omega' zero' (of_eq (ForcingScopeIdentity.promotedData_rename _ _ _ _ _ v r) (carry hProm)) direct)

theorem formula {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z b A B G W Q I J R S K H I2 R2 : Fin m) (v : Fin 4 → Fin m)
    (hf : Derives Γ (frame w z b A B G I J R S K H I2 R2 v))
    (hWeak : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z b z B G W))
    (hAbs : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W Q)) : Derives Γ (.equal Q G) := by
  read_conjunction hf as ⟨hw, hz, hShift, hEnv, hKM, _, _, hProm⟩
  exact compare_promoted hZ w z b A B G W Q I J R S K H v hw hz hShift hEnv hKM hProm hWeak hAbs

/-- Only actual original free-head weakening, with original scope guards.
No chosen operation tables, abstract output or expected equality. -/
def input {m} (w z b A B G W : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((successor A z).conj (SyntaxWeakenFreeSyntax.weakened w z b B G W)))

derive_rename input {m l} (w z b A B G W) with ρ using
  [Formula.rename, omega_rename, empty_rename, successor_rename, SyntaxWeakenFreeSyntax.weakened_rename]

source_relation private opening {m l} (w z b A B G W I J R S K H : Fin m) via ρ :=
  (input w z b A B G W).conj ((SyntaxFreeShiftSyntax.shiftCode w b B J).conj
    ((IndexTermImageCodeSyntax.environment w I J R S z b z B).conj
      ((SyntaxTopCodedEnvironmentSyntax.abstractCoded w z b A B K H).conj
        (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z b z B G W))))
  naturality_by simp only [opening, Formula.rename, input_rename, SyntaxFreeShiftSyntax.shiftCode_rename,
    IndexTermImageCodeSyntax.environment_rename, SyntaxTopCodedEnvironmentSyntax.abstractCoded_rename,
    SyntaxMixedFormulaJudgmentSyntax.substituted_rename]

private structure Opened {m} (Γ : Context m) (w z b A B G W I J R S K H : Fin m) : Prop where
  zf : ZFContext.Evidence Γ
  ho : Derives Γ (opening w z b A B G W I J R S K H)

private theorem Opened.in_body {m l} {Γ : Context m} {w z b A B G W I J R S K H : Fin m}
    (h : Opened Γ w z b A B G W I J R S K H) (E : Formula (m+l)) :
    Opened (Context.add E (raisedContext l Γ)) (old l w) (old l z) (old l b) (old l A) (old l B) (old l G) (old l W)
      (old l I) (old l J) (old l R) (old l S) (old l K) (old l H) :=
  ⟨HornBinderRules.zf_body l h.zf E, of_eq (opening_rename w z b A B G W I J R S K H (old l)) (HornBinderRules.under_body l h.ho E)⟩

private theorem Opened.source {m} {Γ : Context m} {w z b A B G W I J R S K H : Fin m}
    (h : Opened Γ w z b A B G W I J R S K H) : Derives Γ (FormulaCodeSyntax.formulaCode w G z b) :=
  .conjL (SyntaxWeakenFreeOutput.input_of_weakened h.zf w z b B G W
    (.conjL (.conjL h.ho)) (.conjR (.conjR (.conjR (.conjL h.ho)))))

private theorem at_abstract {m} {Γ : Context m} (w z b A B G W I J R S K H Q : Fin m)
    (v : Fin 4 → Fin m) (h : Opened Γ w z b A B G W I J R S K H)
    (hp : Derives Γ (ForcingScopeIdentity.promotedData w z b A G v))
    (hQ : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W Q)) :
    Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G) := by
  read_conjunction h.ho as ⟨hi, hShift, hEnv, hKM, hWeak⟩
  have same := compare_promoted h.zf w z b A B G W Q I J R S K H v (.conjL hi) (.conjL (.conjR hi))
    hShift hEnv hKM hp hWeak hQ
  subst_object same in hQ at_matrix
    (raised_coords% SyntaxTopFormulaSyntax.abstracted 1 (w z b A B W) (Fin.last m)) via [SyntaxTopFormulaSyntax.abstracted_rename]

private theorem with_promotion {m} {Γ : Context m} (w z b A B G W I J R S K H : Fin m)
    (v : Fin 4 → Fin m) (h : Opened Γ w z b A B G W I J R S K H)
    (hp : Derives Γ (ForcingScopeIdentity.promotedData w z b A G v)) :
    Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G) := by
  read_conjunction h.ho as ⟨hi @ ⟨hw, _⟩, _, _, hKM, _⟩
  have htW := SyntaxWeakenFreeOutput.target_type w z b B G W (.conjR (.conjR (.conjR hi)))
  have he := SyntaxTopFormulaExistence.abstract_at_codes_exists h.zf w z b A B W K H hw hKM htW
  obtain_object hE : E from he in Δ : Γ
  have hh := raised_coords% at_abstract 1 (w z b A B G W I J R S K H) (Fin.last m)
    (fun i => (v i).castSucc) (h.in_body E)
    (of_eq (ForcingScopeIdentity.promotedData_rename w z b A G v Fin.castSucc) (under hp E)) hE
  exact of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B W G Fin.castSucc).symm hh

private theorem after_opening {m} {Γ : Context m} (w z b A B G W I J R S K H : Fin m)
    (h : Opened Γ w z b A B G W I J R S K H) :
    Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G) := by
  have hi := Derives.conjL h.ho
  have he := ForcingScopeIdentity.promote h.zf w z b A G (.conjL hi) (.conjL (.conjR hi))
    (.conjL (.conjR (.conjR hi))) h.source
  obtain_objects 4, hE : E := ForcingScopeIdentity.promotedData (old 4 w) (old 4 z) (old 4 b) (old 4 A) (old 4 G) (slot 4)
    from he in Δ : Γ
  have hh := mapped_coords% with_promotion [old 4] (w z b A B G W I J R S K H) (slot 4) (h.in_body E) hE
  exact of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B W G (old 4)).symm hh

private structure Raw {m} (Γ : Context m) (w z b A B G W : Fin m) : Prop where
  zf : ZFContext.Evidence Γ
  hi : Derives Γ (input w z b A B G W)

private theorem Raw.in_body {m l} {Γ : Context m} {w z b A B G W : Fin m}
    (h : Raw Γ w z b A B G W) (E : Formula (m+l)) :
    Raw (Context.add E (raisedContext l Γ)) (old l w) (old l z) (old l b) (old l A) (old l B) (old l G) (old l W) :=
  ⟨HornBinderRules.zf_body l h.zf E, of_eq (input_rename w z b A B G W (old l)) (HornBinderRules.under_body l h.hi E)⟩

private theorem after_environment {m} {Γ : Context m} (w z b A B G W I J R S : Fin m)
    (h : Raw Γ w z b A B G W)
    (hJ : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (hEnv : Derives Γ (IndexTermImageCodeSyntax.environment w I J R S z b z B))
    (hMixed : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w R S z b z B G W)) :
    Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G) := by
  read_conjunction h.hi as ⟨hw, _, _, hWeak⟩
  have hInp := SyntaxWeakenFreeOutput.input_of_weakened h.zf w z b B G W hw hWeak
  have hAbsInput : Derives Γ (SyntaxTopEnvironmentSyntax.abstractInput w z b A B) :=
    .conjI (.conjR (FormulaCodeProperties.guards w G z b (.conjL hInp)))
      (.conjI (.conjL (.conjR (.conjR h.hi))) (.conjR hInp))
  have he := SyntaxTopCodedEnvironmentExistence.abstract_exists h.zf w z b A B hw hAbsInput
  obtain_objects 2, hE : E := SyntaxTopCodedEnvironmentSyntax.abstractCoded (old 2 w) (old 2 z) (old 2 b) (old 2 A) (old 2 B) (slot 2 0) (slot 2 1)
    from he in Δ : Γ
  have hRaw := h.in_body E
  have hJ2 := of_eq (SyntaxFreeShiftSyntax.shiftCode_rename w b B J (old 2)) (HornBinderRules.under_body 2 hJ E)
  have hEnv2 := of_eq (IndexTermImageCodeSyntax.environment_rename w I J R S z b z B (old 2)) (HornBinderRules.under_body 2 hEnv E)
  have hMix2 := of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w R S z b z B G W (old 2)) (HornBinderRules.under_body 2 hMixed E)
  have hh := mapped_coords% after_opening [old 2] (w z b A B G W I J R S) (slot 2 0) (slot 2 1)
    ⟨hRaw.zf, .conjI hRaw.hi (.conjI hJ2 (.conjI hEnv2 (.conjI hE hMix2)))⟩
  exact of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B W G (old 2)).symm hh

source_relation private weakData {m l} (w z b B G W I J : Fin m) via ρ :=
  ⟪SyntaxIdentityMapSyntax.identityCode(w, z, I) ∧ (SyntaxFreeShiftSyntax.shiftCode(w, b, B, J) ∧ SyntaxRenameJudgmentSyntax.renamed(w, I, J, z, b, z, B, G, W))⟫

private theorem after_weak {m} {Γ : Context m} (w z b A B G W I J : Fin m)
    (h : Raw Γ w z b A B G W) (hv : Derives Γ (weakData w z b B G W I J)) :
    Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G) := by
  have hw := Derives.conjL h.hi
  have he := IndexTermImageEnvironment.exists_environment h.zf w I J z b z B hw
    (SyntaxIdentityCode.map_code w z I (.conjL hv))
    (SyntaxFreeShiftCode.map_code w b B J (.conjL (.conjR hv)))
  obtain_objects 2, hE : E := IndexTermImageCodeSyntax.environment (old 2 w) (old 2 I) (old 2 J) (slot 2 0) (slot 2 1)
    (old 2 z) (old 2 b) (old 2 z) (old 2 B) from he in Δ : Γ
  have h2 := h.in_body E
  have hv2 := of_eq (weakData_rename w z b B G W I J (old 2)) (HornBinderRules.under_body 2 hv E)
  have hm := IndexFormulaRenameInduction.forward h2.zf (old 2 w) (old 2 I) (old 2 J) (slot 2 0) (slot 2 1)
    (old 2 z) (old 2 b) (old 2 z) (old 2 B) (old 2 G) (old 2 W) (.conjL h2.hi) hE (.conjR (.conjR hv2))
  have hh := mapped_coords% after_environment [old 2] (w z b A B G W I J) (slot 2 0) (slot 2 1) h2 (.conjL (.conjR hv2)) hE hm
  exact of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B W G (old 2)).symm hh

/-- Original ACTUAL weakening -> original ACTUAL abstraction back to SAME G.
All THIRTEEN operation/code/output witnesses are generated and eliminated.
No frame, chosen tables, abstract output or expected equality premise. -/
theorem derive {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b A B G W : Fin m)
    (hi : Derives Γ (input w z b A B G W)) :
    Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B W G) := by
  obtain_objects 2, hE : E := weakData (old 2 w) (old 2 z) (old 2 b) (old 2 B) (old 2 G) (old 2 W) (slot 2 0) (slot 2 1)
    from (.conjR (.conjR (.conjR hi))) in Δ : Γ
  have h2 := (show Raw Γ w z b A B G W from ⟨hZ, hi⟩).in_body E
  have hh := mapped_coords% after_weak [old 2] (w z b A B G W) (slot 2 0) (slot 2 1) h2 hE
  exact of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B W G (old 2)).symm hh

end PPAC.Migration.ForcingFreshBackground
