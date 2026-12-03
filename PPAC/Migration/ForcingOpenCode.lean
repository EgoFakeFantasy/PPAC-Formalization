import PPAC.Migration.ForcingCodeUnique
import PPAC.Migration.ForcingMixedBinary
import PPAC.Migration.ForcingMixedUnary
import PPAC.Migration.SchemaClosureTyping
import PPAC.Migration.Internal.SyntaxVariableTableFields
import PPAC.Migration.Internal.SyntaxMixedImageCodePairs
import PPAC.Migration.Internal.SyntaxMixedFormulaOutputInduction
import PPAC.Migration.Internal.NativeFormulaQuotationConstruct
import PPAC.Migration.Internal.StructuralListLengthConstruct

/-! Concrete code production for arbitrary open native proof formulas. Existing
mixed substitution sends fvar i to bvar i; the existing internal forall block
then closes all name slots before the actual forcing-code compiler is called.
R/H and the target parameter slots retain their existing contracts. All tables,
codes and closures are object witnesses, including at nonstandard scopes.
This is the code-production adapter; six-rule preservation and Con are not
claimed by its totality or uniqueness certificates. -/
namespace PPAC.Migration.ForcingOpenCode
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

private def reifyData {m} (w z b n t : Fin m) (v : Fin 4 → Fin m) : Formula m :=
  (SyntaxVariableTableSyntax.identity false w b z (v 0)).conj
    ((SyntaxVariableTableSyntax.identity true w b z (v 1)).conj
      ((SyntaxMixedImageCodeSyntax.encodings w (v 0) (v 1) z b b z (v 2) (v 3)).conj
        (SyntaxMixedFormulaJudgmentSyntax.substituted w (v 2) (v 3) z b b z n t)))
private theorem reifyData_rename {m l} (w z b n t : Fin m) (v : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (reifyData w z b n t v).rename r = reifyData (r w) (r z) (r b) (r n) (r t) (fun i => r (v i)) := by
  simp only [reifyData, Formula.rename, SyntaxVariableTableSyntax.identity_rename, SyntaxMixedImageCodeSyntax.encodings_rename,
    SyntaxMixedFormulaJudgmentSyntax.substituted_rename]
private def reifyBody {m} (w z b n t : Fin m) : Formula (m+4) :=
  reifyData (old 4 w) (old 4 z) (old 4 b) (old 4 n) (old 4 t) (slot 4)

/-- On empty z, this replaces every free name by its bound variable, preserving
all binders through the existing mixed-substitution lifting laws. -/
def reified {m} (w z b n t : Fin m) : Formula m :=
  (formulaCode w n z b).conj (existsMany 4 (reifyBody w z b n t))
derive_rename reified {m l} (w z b n t) with r using
  [Formula.rename, formulaCode_rename, existsMany_rename, reifyBody, reifyData_rename, lift_old, lift_slot]

def existsReified {m} (w z b n : Fin m) : Formula m := .ex
  (reified w.castSucc z.castSucc b.castSucc n.castSucc (Fin.last m))
derive_rename existsReified {m l} (w z b n) with r using
  [Formula.rename, reified_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem intro_reified {m} {Γ : Context m} (w z b n t : Fin m) (v : Fin 4 → Fin m)
    (hc : Derives Γ (formulaCode w n z b)) (hd : Derives Γ (reifyData w z b n t v)) : Derives Γ (reified w z b n t) := by
  apply Derives.conjI hc
  apply HornBinderRules.intro_many 4 _ v
  exact of_eq (by simp only [reifyBody, reifyData_rename, assign_old, assign_slot]) hd

theorem reified_type {m} {Γ : Context m} (w z b n t : Fin m)
    (hr : Derives Γ (reified w z b n t)) : Derives Γ (formulaCode w t b z) := by
  obtain_objects 4, hT : T := reifyBody w z b n t from (.conjR hr) in Δ : Γ
  exact of_eq (formulaCode_rename w t b z (old 4)).symm
    (SyntaxMixedFormulaJudgment.target_type (old 4 w) (slot 4 2) (slot 4 3) (old 4 z) (old 4 b) (old 4 b) (old 4 z) (old 4 n) (old 4 t)
      (.conjR (.conjR (.conjR hT))))

private theorem from_environment {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n r s L S : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (formulaCode w n z b))
    (hr : Derives Γ (SyntaxVariableTableSyntax.identity false w b z r))
    (hs : Derives Γ (SyntaxVariableTableSyntax.identity true w b z s))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encodings w r s z b b z L S)) : Derives Γ (existsReified w z b n) := by
  let T := SyntaxMixedFormulaJudgmentSyntax.substituted w.castSucc L.castSucc S.castSucc z.castSucc b.castSucc b.castSucc z.castSucc n.castSucc (Fin.last m)
  let Δ := Context.add T (Context.image Formula.raise Γ)
  apply Derives.exE (p := T) (SyntaxMixedFormulaOutputInduction.actual_exists hZ w L S z b b z n hw
    (.conjI hc (SyntaxMixedImageCodePairs.term_lists w r s z b b z L S he)))
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  move_facts (under · T) with [hc => hc1, hr => hr1 : SyntaxVariableTableSyntax.identity_rename,
    hs => hs1 : SyntaxVariableTableSyntax.identity_rename, he => he1 : SyntaxMixedImageCodeSyntax.encodings_rename]
  let v : Fin 4 → Fin (m+1) := Fin.cases r.castSucc (Fin.cases s.castSucc (SyntaxAtomSyntax.two L.castSucc S.castSucc))
  have hq := intro_reified w.castSucc z.castSucc b.castSucc n.castSucc (Fin.last m) v hc1 (.conjI hr1 (.conjI hs1 (.conjI he1 hT)))
  have ho : Derives Δ (existsReified w.castSucc z.castSucc b.castSucc n.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, reified_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hq
  exact of_eq (existsReified_rename w z b n Fin.castSucc).symm ho

private theorem from_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n r s : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (formulaCode w n z b))
    (hr : Derives Γ (SyntaxVariableTableSyntax.identity false w b z r))
    (hs : Derives Γ (SyntaxVariableTableSyntax.identity true w b z s)) : Derives Γ (existsReified w z b n) := by
  let T := SyntaxMixedImageCodeSyntax.encodings (old 2 w) (old 2 r) (old 2 s) (old 2 z) (old 2 b) (old 2 b) (old 2 z) (slot 2 0) (slot 2 1)
  let Δ := Context.add T (raisedContext 2 Γ)
  apply HornBinderRules.eliminate_many 2 T _ (SyntaxMixedImageCodePairs.exists_codes hZ w r s z b b z hw
    (.conjI (SyntaxVariableTableUnique.identity_type false w b z r hr) (SyntaxVariableTableUnique.identity_type true w b z s hs)))
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  apply of_eq (existsReified_rename w z b n (old 2)).symm
  exact from_environment (HornBinderRules.zf_body 2 hZ T) (old 2 w) (old 2 z) (old 2 b) (old 2 n) (old 2 r) (old 2 s) (slot 2 0) (slot 2 1)
    (of_eq (omega_rename w (old 2)) (HornBinderRules.under_body 2 hw T))
    (of_eq (formulaCode_rename w n z b (old 2)) (HornBinderRules.under_body 2 hc T))
    (of_eq (SyntaxVariableTableSyntax.identity_rename false w b z r (old 2)) (HornBinderRules.under_body 2 hr T))
    (of_eq (SyntaxVariableTableSyntax.identity_rename true w b z s (old 2)) (HornBinderRules.under_body 2 hs T)) hT

/-- Actual complete tables, codes and substitution output, with no environment
or renamed formula supplied by the caller. -/
theorem reify_total {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (formulaCode w n z b)) : Derives Γ (existsReified w z b n) := by
  have hg := Derives.conjR (FormulaCodeProperties.guards w n z b hc)
  have ht : Derives Γ (SyntaxTermSyntax.contexts w b z) := .conjI (.conjR hg) (.conjL hg)
  obtain_object hT : T := SyntaxVariableTableSyntax.identity false w.castSucc b.castSucc z.castSucc (Fin.last m)
    from (SyntaxVariableTableExistence.identity_exists hZ false w b z hw ht) in Δ : Γ
  move_facts (under · T) with [hw => hw1, hc => hc1, ht => ht1 : SyntaxTermSyntax.contexts_rename]
  obtain_object hV : V := SyntaxVariableTableSyntax.identity true w.castSucc.castSucc b.castSucc.castSucc z.castSucc.castSucc (Fin.last (m+1))
    from (SyntaxVariableTableExistence.identity_exists (ZFContext.under hZ T) true w.castSucc b.castSucc z.castSucc hw1 ht1) in Ξ : Δ
  have hT2 : Derives Ξ (SyntaxVariableTableSyntax.identity false w.castSucc.castSucc b.castSucc.castSucc z.castSucc.castSucc (Fin.last m).castSucc) :=
    of_eq (by simp only [T, Formula.raise, SyntaxVariableTableSyntax.identity_rename]) (under hT V)
  have ho := from_tables (ZFContext.under (ZFContext.under hZ T) V) w.castSucc.castSucc z.castSucc.castSucc b.castSucc.castSucc n.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
    (of_eq (omega_rename w.castSucc Fin.castSucc) (under hw1 V)) (of_eq (formulaCode_rename w.castSucc n.castSucc z.castSucc b.castSucc Fin.castSucc) (under hc1 V)) hT2 hV
  exact of_eq (by simp only [Formula.raise, existsReified_rename]) ho

private theorem reify_data_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n t u : Fin m) (xs ys : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (reifyData w z b n t xs)) (hy : Derives Γ (reifyData w z b n u ys)) : Derives Γ (.equal t u) := by
  have er := SyntaxVariableTableUnique.identity_unique hZ false w b z (xs 0) (ys 0) (.conjL hx) (.conjL hy)
  have es := SyntaxVariableTableUnique.identity_unique hZ true w b z (xs 1) (ys 1) (.conjL (.conjR hx)) (.conjL (.conjR hy))
  have hcR := SyntaxMixedImageCodeUnique.subst_graph w (xs 0) z b z (xs 2) (ys 0) er (.conjL (.conjL (.conjR (.conjR hx))))
  have hcS := SyntaxMixedImageCodeUnique.subst_graph w (xs 1) b b z (xs 3) (ys 1) es (.conjR (.conjL (.conjR (.conjR hx))))
  have eR := SyntaxMixedImageCodeUnique.unique_code hZ w (ys 0) z b z (xs 2) (ys 2) hw hcR (.conjL (.conjL (.conjR (.conjR hy))))
  have eS := SyntaxMixedImageCodeUnique.unique_code hZ w (ys 1) b b z (xs 3) (ys 3) hw hcS (.conjR (.conjL (.conjR (.conjR hy))))
  have hs := SyntaxMixedFormulaJudgmentSubst.subst_s w (ys 2) (xs 3) z b b z n t (ys 3) eS
    (SyntaxMixedFormulaJudgmentSubst.subst_r w (xs 2) (xs 3) z b b z n t (ys 2) eR (.conjR (.conjR (.conjR hx))))
  exact SyntaxMixedFormulaOutputInduction.unique hZ w (ys 2) (ys 3) z b b z n t u hw hs (.conjR (.conjR (.conjR hy)))

private theorem reified_at_data_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n t u : Fin m) (xs : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hx : Derives Γ (reifyData w z b n t xs)) (hy : Derives Γ (reified w z b n u)) : Derives Γ (.equal t u) := by
  obtain_objects 4, hT : T := reifyBody w z b n u from (.conjR hy) in Δ : Γ
  exact reify_data_unique (HornBinderRules.zf_body 4 hZ T) (old 4 w) (old 4 z) (old 4 b) (old 4 n) (old 4 t) (old 4 u) (fun i => old 4 (xs i)) (slot 4)
    (of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw T))
    (of_eq (reifyData_rename w z b n t xs (old 4)) (HornBinderRules.under_body 4 hx T)) hT

theorem reified_unique {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n t u : Fin m)
    (hw : Derives Γ (omega w)) (ht : Derives Γ (reified w z b n t)) (hu : Derives Γ (reified w z b n u)) : Derives Γ (.equal t u) := by
  obtain_objects 4, hT : T := reifyBody w z b n t from (.conjR ht) in Δ : Γ
  exact reified_at_data_unique (HornBinderRules.zf_body 4 hZ T) (old 4 w) (old 4 z) (old 4 b) (old 4 n) (old 4 t) (old 4 u) (slot 4)
    (of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw T)) hT
    (of_eq (reified_rename w z b n u (old 4)) (HornBinderRules.under_body 4 hu T))

/-- Reification at the empty free scope preserves the exact code of a quoted
closed sentence, including sentences with quantifiers. -/
theorem reified_closed_eq {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (φ : PureSyntaxQuotation.Fm [] []) (w z n t : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hφ : Derives Γ (PureQuotationSyntax.formula φ w n))
    (ht : Derives Γ (reified w z z n t)) : Derives Γ (.equal t n) := by
  let T := reifyBody w z z n t
  apply HornBinderRules.eliminate_many 4 T _ (.conjR ht)
  let Δ := Context.add T (raisedContext 4 Γ)
  have hT : Derives Δ T := .hyp (Or.inl rfl)
  let W := old 4 w
  let Z := old 4 z
  let N := old 4 n
  let U := old 4 t
  let L : Fin (m+4) := slot 4 2
  let S : Fin (m+4) := slot 4 3
  have hZ1 := HornBinderRules.zf_body 4 hZ T
  move_facts (HornBinderRules.under_body 4 · T) with [hw => hw1, hz => hz1 : empty_rename,
    hφ => hφ1 : PureQuotationSyntax.formula_rename]
  have lists := SyntaxMixedImageCodePairs.term_lists W (slot 4 0) (slot 4 1) Z Z Z Z L S
    (.conjL (.conjR (.conjR hT)))
  have nil (X : Fin (m+4)) (hX : Derives Δ (SyntaxMixedImageCodeSyntax.termList W Z Z Z X)) :
      Derives Δ (StructuralListSyntax.nilCode W X) :=
    StructuralListLengthConstruct.nil_of_empty_length hZ1 W X Z (.conjR (.conjL (.conjR (.conjR hX)))) hz1
  let σ : NativeSubstitutionSyntax.Mapping [] [] [] := YesMetaZFC.Logic.FirstOrder.VariableSubstitution.boundId
  let τ : NativeSubstitutionSyntax.Mapping [] [] [] := YesMetaZFC.Logic.FirstOrder.VariableSubstitution.freeId
  have env : Derives Δ (NativeSubstitutionSyntax.environment σ τ W Z Z Z Z L S) := by
    simpa only [NativeSubstitutionSyntax.environment, NativeSubstitutionImages.images,
      TermQuotationEnvironmentSyntax.environment, TermImageQuotationSyntax.images,
      TermImageQuotationSyntax.trees, List.map_nil, OriginalTreeQuotationSyntax.forest] using
      (Derives.conjI (.conjI (nil L (.conjL lists)) (nil S (.conjR lists))) lists)
  have self := NativeFormulaQuotationConstruct.construct hZ1 φ σ τ W L S Z Z Z Z N N
    hw1 hz1 hz1 hz1 hz1 env hφ1
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F W N)
      (YesMetaZFC.Logic.FirstOrder.Formula.substituteMapped_id φ).symm) hφ1)
  exact SyntaxMixedFormulaOutputInduction.unique hZ1 W L S Z Z Z Z N U N hw1
    (.conjR (.conjR (.conjR hT))) self
private theorem reified_in_environment {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n t r s L S : Fin m)
    (hw : Derives Γ (omega w)) (hr : Derives Γ (SyntaxVariableTableSyntax.identity false w b z r))
    (hs : Derives Γ (SyntaxVariableTableSyntax.identity true w b z s))
    (he : Derives Γ (SyntaxMixedImageCodeSyntax.encodings w r s z b b z L S))
    (ht : Derives Γ (reified w z b n t)) : Derives Γ (SyntaxMixedFormulaJudgmentSyntax.substituted w L S z b b z n t) := by
  let E := SyntaxMixedFormulaJudgmentSyntax.substituted w.castSucc L.castSucc S.castSucc z.castSucc b.castSucc b.castSucc z.castSucc n.castSucc (Fin.last m)
  let Δ := Context.add E (Context.image Formula.raise Γ)
  apply Derives.exE (p := E) (SyntaxMixedFormulaOutputInduction.actual_exists hZ w L S z b b z n hw
    (.conjI (.conjL ht) (SyntaxMixedImageCodePairs.term_lists w r s z b b z L S he)))
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  move_facts (under · E) with [hw => hw1, hr => hr1 : SyntaxVariableTableSyntax.identity_rename,
    hs => hs1 : SyntaxVariableTableSyntax.identity_rename, he => he1 : SyntaxMixedImageCodeSyntax.encodings_rename]
  have hc1 := of_eq (formulaCode_rename w n z b Fin.castSucc) (under (.conjL ht) E)
  have ht1 := of_eq (reified_rename w z b n t Fin.castSucc) (under ht E)
  let v : Fin 4 → Fin (m+1) := Fin.cases r.castSucc (Fin.cases s.castSucc (SyntaxAtomSyntax.two L.castSucc S.castSucc))
  have hu := intro_reified w.castSucc z.castSucc b.castSucc n.castSucc (Fin.last m) v hc1 (.conjI hr1 (.conjI hs1 (.conjI he1 hE)))
  have eq := reified_unique (ZFContext.under hZ E) w.castSucc z.castSucc b.castSucc n.castSucc (Fin.last m) t.castSucc hw1 hu ht1
  exact of_eq (SyntaxMixedFormulaJudgmentSyntax.substituted_rename w L S z b b z n t Fin.castSucc).symm
    (SyntaxMixedFormulaJudgmentSubst.subst_q w.castSucc L.castSucc S.castSucc z.castSucc b.castSucc b.castSucc z.castSucc n.castSucc (Fin.last m) t.castSucc eq hE)

/-- Arbitrary independent reifications preserve all four literal binary nodes.
Use one actual parent environment, then existing totality/uniqueness to align
both child outputs with it. No caller-supplied environment or standard scope. -/
theorem reified_binary {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (w z b n x y Q X Y : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode kind w x y n))
    (hn : Derives Γ (reified w z b n Q)) (hx : Derives Γ (reified w z b x X)) (hy : Derives Γ (reified w z b y Y)) :
    Derives Γ (SyntaxLogicalSyntax.binaryCode kind w X Y Q) := by
  obtain_objects 4, hE : E := reifyBody w z b n Q from (.conjR hn) in Δ : Γ
  have hZ4 := HornBinderRules.zf_body 4 hZ E
  have hw4 := of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw E)
  have he : Derives Δ (SyntaxMixedImageCodeSyntax.encodings (old 4 w) (slot 4 0) (slot 4 1) (old 4 z) (old 4 b) (old 4 b) (old 4 z) (slot 4 2) (slot 4 3)) := .conjL (.conjR (.conjR hE))
  move_facts (HornBinderRules.under_body 4 · E) with [hx => hx4 : reified_rename, hy => hy4 : reified_rename]
  have hX := reified_in_environment hZ4 (old 4 w) (old 4 z) (old 4 b) (old 4 x) (old 4 X) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)
    hw4 (.conjL hE) (.conjL (.conjR hE)) he hx4
  have hY := reified_in_environment hZ4 (old 4 w) (old 4 z) (old 4 b) (old 4 y) (old 4 Y) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)
    hw4 (.conjL hE) (.conjL (.conjR hE)) he hy4
  exact of_eq (SyntaxLogicalSyntax.binaryCode_rename kind w X Y Q (old 4)).symm
    (ForcingMixedBinary.binary_constructor hZ4 kind (old 4 w) (slot 4 2) (slot 4 3) (old 4 z) (old 4 b) (old 4 b) (old 4 z)
      (old 4 n) (old 4 x) (old 4 y) (old 4 Q) (old 4 X) (old 4 Y) hw4
      (.conjI (of_eq (formulaCode_rename w n z b (old 4)) (HornBinderRules.under_body 4 (.conjL hn) E))
        (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ he))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename kind w x y n (old 4)) (HornBinderRules.under_body 4 hc E))
      (.conjR (.conjR (.conjR hE))) hX hY)

/-- Constant codes survive the actual reification, including falsum. -/
theorem reified_nullary {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (truth : Bool) (w z b n t : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag truth) w Fin.elim0 n))
    (hr : Derives Γ (reified w z b n t)) : Derives Γ (.equal t n) := by
  obtain_objects 4, hE : E := reifyBody w z b n t from (.conjR hr) in Δ : Γ
  exact SyntaxMixedFormulaNullary.unique (HornBinderRules.zf_body 4 hZ E) truth (old 4 w) (slot 4 2) (slot 4 3)
    (old 4 z) (old 4 b) (old 4 b) (old 4 z) (old 4 n) (old 4 t)
    (of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw E))
    (of_eq (SyntaxNodeSyntax.constructor_rename 0 (SyntaxAtomSyntax.nullaryTag truth) w Fin.elim0 n (old 4)) (HornBinderRules.under_body 4 hc E))
    (.conjR (.conjR (.conjR hE)))

/-- Actual independent name reifications preserve literal negation, using
one genuine environment and the existing independent-output uniqueness. -/
theorem reified_negation {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b n x Q X : Fin m)
    (hw : Derives Γ (omega w)) (hc : Derives Γ (SyntaxLogicalSyntax.singleCode 4 w x n))
    (hn : Derives Γ (reified w z b n Q)) (hx : Derives Γ (reified w z b x X)) :
    Derives Γ (SyntaxLogicalSyntax.singleCode 4 w X Q) := by
  obtain_objects 4, hE : E := reifyBody w z b n Q from (.conjR hn) in Δ : Γ
  have hZ4 := HornBinderRules.zf_body 4 hZ E
  have hw4 := of_eq (omega_rename w (old 4)) (HornBinderRules.under_body 4 hw E)
  have he : Derives Δ (SyntaxMixedImageCodeSyntax.encodings (old 4 w) (slot 4 0) (slot 4 1) (old 4 z) (old 4 b) (old 4 b) (old 4 z) (slot 4 2) (slot 4 3)) := .conjL (.conjR (.conjR hE))
  have hx4 := of_eq (reified_rename w z b x X (old 4)) (HornBinderRules.under_body 4 hx E)
  have hX := reified_in_environment hZ4 (old 4 w) (old 4 z) (old 4 b) (old 4 x) (old 4 X) (slot 4 0) (slot 4 1) (slot 4 2) (slot 4 3)
    hw4 (.conjL hE) (.conjL (.conjR hE)) he hx4
  exact of_eq (SyntaxLogicalSyntax.singleCode_rename 4 w X Q (old 4)).symm
    (ForcingMixedUnary.negation_constructor hZ4 (old 4 w) (slot 4 2) (slot 4 3) (old 4 z) (old 4 b) (old 4 b) (old 4 z)
      (old 4 n) (old 4 x) (old 4 Q) (old 4 X) hw4
      (.conjI (of_eq (formulaCode_rename w n z b (old 4)) (HornBinderRules.under_body 4 (.conjL hn) E))
        (SyntaxMixedImageCodePairs.term_lists _ _ _ _ _ _ _ _ _ he))
      (of_eq (SyntaxLogicalSyntax.singleCode_rename 4 w x n (old 4)) (HornBinderRules.under_body 4 hc E))
      (.conjR (.conjR (.conjR hE))) hX)

end PPAC.Migration.ForcingOpenCode
