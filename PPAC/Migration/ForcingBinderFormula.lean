import PPAC.Migration.ForcingDiagonalSubstitution

/-! One actual lifted opening followed by native instantiation equals the
original mixed substitution with the prefixed closed bound table. The
identity maps used to specialize the EXISTING full internal cancellation
are constructed in the object theory, including for nonstandard scopes. -/
namespace PPAC.Migration.ForcingBinderFormula
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
attribute [local irreducible] NaturalRecursionSyntax.matrix

private def four {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

model_hypotheses identityShiftTermTables :=
  (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
  (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f J))
  (he : Derives Γ (IndexTermImageCodeSyntax.environment w I J B F A f A f))

private family_theorem identity_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b I J R S x u : Fin m) (hw : Derives Γ (omega w))
    ⟪identityShiftTermTables [A => a, f => b, B => R, F => S]⟫
    (hq : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b a b x u)) :
    Derives Γ (.equal x u) :=
  ForcingScopeIdentity.diagonal_substitution hZ w a b a b I J R S x u hw hI hJ he hq

private theorem term_input {m} {Γ : Context m} (w R S a b c d x y u : Fin m)
    (he : Derives Γ (.equal x y))
    (hq : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b c d x u)) :
    Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b c d y u) := by
  let F := raised_coords% SyntaxCodedMixedTermSyntax.substituted 1 (w R S a b c d) (Fin.last m) u.castSucc
  have h0 : Derives Γ (F.instantiate x) := of_eq
    (by simp only [F, Formula.instantiate, SyntaxCodedMixedTermSyntax.substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hq
  exact of_eq
    (by simp only [F, Formula.instantiate, SyntaxCodedMixedTermSyntax.substituted_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (Derives.eqSubst F he h0)


private model_theorem term_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f T A C R S K H P r s D I J B F : Fin m)
    (hf : Derives Γ (ForcingBinderInstantiation.frame w z a f T A C R S K H P r s D))
    ⟪identityShiftTermTables⟫ :
    Derives Γ (ForcingTermDiagram.diagram w (four A A C z) (four f f T T)
      (four B K r D) (four F H s S)) := by
  apply OriginalUniversalBlock.intro_many 5
  assume_object E in_context Δ with_fact hE
  have hZ5 := HornBinderRules.zf_body 5 hZ E
  move_facts (HornBinderRules.under_body 5 · E) with [hf => hf5 : ForcingBinderInstantiation.frame_rename,
    hI => hI5 : SyntaxIdentityMapSyntax.identityCode_rename, hJ => hJ5 : SyntaxIdentityMapSyntax.identityCode_rename,
    he => he5 : IndexTermImageCodeSyntax.environment_rename]
  have hEq := identity_term hZ5 (old 5 w) (old 5 A) (old 5 f) (old 5 I) (old 5 J) (old 5 B) (old 5 F)
    (slot 5 0) (slot 5 1) (Derives.conjL hf5) hI5 hJ5 he5 (Derives.conjL hE)
  have hFirst := mapped_coords% term_input [old 5] (w K H A f C T)
    (slot 5 1) (slot 5 0) (slot 5 2) (eq_symm hEq) (Derives.conjL (Derives.conjR hE))
  exact mapped_coords% (ForcingBinderInstantiation.term hZ5) [old 5] (w z a f T A C R S K H P r s D)
    (slot 5 0) (slot 5 2) (slot 5 3) (slot 5 4) hf5
    (Derives.conjI hFirst (Derives.conjI (Derives.conjL (Derives.conjR (Derives.conjR hE))) (Derives.conjR (Derives.conjR (Derives.conjR hE)))))

private model_theorem at_identity {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f T A C R S K H P r s D I J B F n u v y : Fin m)
    (hf : Derives Γ (ForcingBinderInstantiation.frame w z a f T A C R S K H P r s D))
    ⟪identityShiftTermTables⟫
    (h1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w K H A f C T n u))
    (h2 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w r s C T z T u v))
    (h3 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S A f z T n y)) :
    Derives Γ (.equal v y) := by
  have hw := Derives.conjL hf
  have ht := SyntaxMixedFormulaJudgmentTyping.source_type hZ w D S A f z T n y hw h3
  have hi := SyntaxIdentityInduction.reflexive hZ w I J A f n hw hI hJ ht
  have h0 := Derives.impE (Derives.conjL (IndexFormulaRenameBridge.rename_iff hZ w I J B F A f A f n n hw he)) hi
  exact ForcingFormulaInduction.cancel hZ w (four A A C z) (four f f T T) (four B K r D) (four F H s S)
    n n u v y hw (term_diagram hZ w z a f T A C R S K H P r s D I J B F hf hI hJ he) h0 h1 h2 h3


/-- The three ACTUAL original mixed formula queries, with no candidate
identity code or desired output equality in the hypothesis. -/
def path {m} (w z f T A C S K H r s D n u v y : Fin m) : Formula m :=
  (SyntaxMixedFormulaJudgmentSyntax.substituted w K H A f C T n u).conj
    ((SyntaxMixedFormulaJudgmentSyntax.substituted w r s C T z T u v).conj
      (SyntaxMixedFormulaJudgmentSyntax.substituted w D S A f z T n y))

derive_rename path {m l} (w z f T A C S K H r s D n u v y) with ρ using
  [Formula.rename, SyntaxMixedFormulaJudgmentSyntax.substituted_rename]

private theorem at_codes {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f T A C R S K H P r s D I J n u v y : Fin m)
    (hf : Derives Γ (ForcingBinderInstantiation.frame w z a f T A C R S K H P r s D))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w A I))
    (hJ : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f J))
    (hp : Derives Γ (path w z f T A C S K H r s D n u v y)) : Derives Γ (.equal v y) := by
  have he := IndexTermImageEnvironment.exists_environment hZ w I J A f A f (Derives.conjL hf)
    (SyntaxIdentityCode.map_code w A I hI) (SyntaxIdentityCode.map_code w f J hJ)
  with_zf hZ as hZ2 : obtain_objects 2, hE : E := IndexTermImageCodeSyntax.environment (old 2 w) (old 2 I) (old 2 J) (slot 2 0) (slot 2 1) (old 2 A) (old 2 f) (old 2 A) (old 2 f)
    from he in Δ : Γ
  move_facts (HornBinderRules.under_body 2 · E) with [hf => hf2 : ForcingBinderInstantiation.frame_rename,
    hI => hI2 : SyntaxIdentityMapSyntax.identityCode_rename, hJ => hJ2 : SyntaxIdentityMapSyntax.identityCode_rename,
    hp => hp2 : path_rename]
  exact mapped_coords% (at_identity hZ2) [old 2] (w z a f T A C R S K H P r s D I J) (slot 2 0) (slot 2 1) (old 2 n) (old 2 u) (old 2 v) (old 2 y)
    hf2 hI2 hJ2 hE (Derives.conjL hp2) (Derives.conjL (Derives.conjR hp2)) (Derives.conjR (Derives.conjR hp2))

/-- All internal formulas, including nonstandard codes and scopes. All four
auxiliary identity index/image codes are constructed and eliminated inside
ZF. This specializes existing full internal cancellation; no second formula
induction or syntax checker is introduced. -/
theorem formula {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f T A C R S K H P r s D n u v y : Fin m)
    (hf : Derives Γ (ForcingBinderInstantiation.frame w z a f T A C R S K H P r s D))
    (hp : Derives Γ (path w z f T A C S K H r s D n u v y)) : Derives Γ (.equal v y) := by
  have hw := Derives.conjL hf
  have hl := Derives.conjL (Derives.conjR (Derives.conjR (Derives.conjR hf)))
  have hLists := SyntaxCodedMixedBinderTyping.output_lists w R S a f z T A C K H hl
  have hi := SyntaxIdentityCode.exists_code hZ w A hw (Derives.conjL (Derives.conjL hLists))
  with_zf hZ as hZ1 : obtain_object hE : E from hi in Δ : Γ
  move_facts (under · E) with [hw => hw1, hf => hf1 : ForcingBinderInstantiation.frame_rename]
  have hfw1 : Derives Δ (.mem f.castSucc w.castSucc) := under (Derives.conjL (Derives.conjR hLists)) E
  have hj := SyntaxIdentityCode.exists_code hZ1 w.castSucc f.castSucc hw1 hfw1
  with_zf hZ1 as hZ2 : obtain_object hB : B from hj in Ξ : Δ
  have hf2 := of_eq (raised_coords% ForcingBinderInstantiation.frame_rename 1 (w z a f T A C R S K H P r s D) Fin.castSucc) (under hf1 B)
  have hI2 := of_eq (SyntaxIdentityMapSyntax.identityCode_rename w.castSucc A.castSucc (Fin.last m) Fin.castSucc) (under hE B)
  carry_facts Ξ via (under · B) with [(under hp E) ⇒ hp2 normalize [Formula.raise, path_rename]]
  exact raised_coords% (at_codes hZ2) 2 (w z a f T A C R S K H P r s D)
    (Fin.last m).castSucc (Fin.last (m+1)) n.castSucc.castSucc u.castSucc.castSucc v.castSucc.castSucc y.castSucc.castSucc hf2 hI2 hB hp2


/-- Direct consumer of the SAME native InstantiateTop judgment used by the
preorder instance chain. Its two actual substitution environments are
object-eliminated; the prefixed table type follows from the real cons.
Neither an environment answer nor a table typing answer is supplied. -/
theorem native {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z a f T A C R S K H P D n u v y : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hLists : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z T R S))
    (hl : Derives Γ (SyntaxCodedMixedBinderSyntax.lifted w R S a f z T A C K H))
    (hc : Derives Γ (StructuralListSyntax.consCode w P R D))
    (h1 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w K H A f C T n u))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z T C P u v))
    (h3 : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w D S A f z T n y)) :
    Derives Γ (.equal v y) := by
  with_zf hZ as hZ2 : obtain_objects 2, hE : E := mapped_coords% SyntaxTopFormulaSyntax.instantiateState [old 2] (w z T C P u v) (slot 2 0) (slot 2 1)
    from hi in Δ : Γ
  move_facts (HornBinderRules.under_body 2 · E) with [hw => hw2, hz => hz2 : empty_rename,
    hLists => hLists2 : SyntaxMixedImageCodeSyntax.termLists_rename,
    hl => hl2 : SyntaxCodedMixedBinderSyntax.lifted_rename, hc => hc2,
    h1 => h12 : SyntaxMixedFormulaJudgmentSyntax.substituted_rename,
    h3 => h32 : SyntaxMixedFormulaJudgmentSyntax.substituted_rename]
  have htP := Derives.conjL (SyntaxTopCodedEnvironmentTyping.instantiate_input (old 2 w) (old 2 z) (old 2 T) (old 2 C) (old 2 P) (slot 2 0) (slot 2 1) (Derives.conjL hE))
  have hA := Derives.conjL (Derives.conjR (mapped_coords% SyntaxCodedMixedBinderTyping.input_of_lifted [old 2] (w R S a f z T A C K H) hl2))
  have hD := mapped_coords% (TypedArgumentListConstruction.cons_list hZ2) [old 2] (w a A z T P R D)
    hw2 htP (Derives.conjL hLists2) hc2 hA
  have hf : Derives Δ (mapped_coords% ForcingBinderInstantiation.frame [old 2] (w z a f T A C R S K H P) (slot 2 0) (slot 2 1) (old 2 D)) :=
    .conjI hw2 (.conjI hz2 (.conjI hLists2 (.conjI hl2 (.conjI (Derives.conjL hE) (.conjI hc2 hD)))))
  exact mapped_coords% (formula hZ2) [old 2] (w z a f T A C R S K H P) (slot 2 0) (slot 2 1) (old 2 D) (old 2 n) (old 2 u) (old 2 v) (old 2 y)
    hf (.conjI h12 (.conjI (Derives.conjR hE) h32))

/-- Public access to the existing identity-term proof. The original private
proof is reused verbatim; no second identity argument or decoder is added. -/
family_theorem identity_term_output {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a b I J R S x u : Fin m) (hw : Derives Γ (omega w))
    ⟪identityShiftTermTables [A => a, f => b, B => R, F => S]⟫
    (hq : Derives Γ (SyntaxCodedMixedTermSyntax.substituted w R S a b a b x u)) :
    Derives Γ (.equal x u) :=
  identity_term hZ w a b I J R S x u hw hI hJ he hq

end PPAC.Migration.ForcingBinderFormula
