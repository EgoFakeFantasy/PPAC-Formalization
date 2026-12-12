import PPAC.Migration.Internal.WitnessScope
import PPAC.Migration.ObjectConjunction
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.InternalProofQuantifier
import PPAC.Migration.InternalProofBackground
import PPAC.Migration.Internal.LogicalAbstractNode
import PPAC.Migration.Internal.LogicalRule22Head

/-! Original quantified proof steps needed by force_mono / force_of_dense.
Actual native AbstractFreeTop judgments discharge the original rule21 queries.
All scopes, formulas, abstractions, logical certificates and proof codes are
internal, including nonstandard values. Original forall node and original
27-case logical table are reused, with no new checker or proof kernel. -/
namespace PPAC.Migration.InternalProofUniversal
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax HornExprSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofConjunction (proved proved_rename)
open YesMetaZFC.Automation
open InternalProofBackground (implication_witness)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

private def five {α} (a b c d e : α) : Fin 5 → α := Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))
private def seven {α} (a b c d e f g : α) : Fin 7 → α := Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases f (fun _ => g))))))

private theorem imp_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b F H I : Fin m)
    (hw : Derives Γ (omega w)) (hF : Derives Γ (formulaCode w F z b)) (hH : Derives Γ (formulaCode w H z b))
    (hc : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w F H I)) : Derives Γ (formulaCode w I z b) :=
  .impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b F H I hw hc))
    (.conjI (.conjR (FormulaCodeProperties.guards w F z b hF)) (.conjI hF hH))

private theorem all_type {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b A F U : Fin m)
    (hw : Derives Γ (omega w)) (hctx : Derives Γ (SyntaxTermSyntax.contexts w z b))
    (hA : Derives Γ (successor A z)) (hF : Derives Γ (formulaCode w F A b))
    (hc : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U)) : Derives Γ (formulaCode w U z b) :=
  .impE (.conjR (FormulaCodeKnownLogical.forall_iff hZ w z b F U hw hc))
    (.conjI hctx (.impE (.conjR (FormulaCodeBranchSyntax.at_successor hZ w F z b A hA)) hF))

/-- Reuse an ACTUAL member of the original logical table and original row.
The existing logical Node/header producer supplies the complete proof. -/
private theorem original_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (shape : ObjectLogicalAxiom.Shape) (hshape : shape ∈ ObjectLogicalAxiom.shapes)
    (w z b I c row : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hI : Derives Γ (formulaCode w I z b)) (hc : Derives Γ (.mem c w))
    (hr : Derives Γ (SyntaxNodeSyntax.constructor 3 0 w (SetLanguage.args3 b c I) row))
    (hn : Derives Γ (LogicalOriginalNodeSyntax.node shape w row)) : Derives Γ (proved test w z b I) := by
  have ht : Derives Γ (LogicalOriginalNodeSyntax.table w row) := ProofTreeRootSyntax.disjoin_intro _ _
    (List.mem_map.mpr ⟨shape, hshape, rfl⟩) hn
  have hq : Derives Γ (OriginalLogicalExprQuery.rowQuery 3 0 w (SetLanguage.args3 b c I)) := by
    apply Derives.exI row
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      LogicalTableRenaming.table_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hr ht)
  exact InternalProofTemplates.logical_proof test w z b I c
    (InternalProofOperations.logical hZ test w z b I c hw hz (.conjI hI (.conjI hc hq)))

/-- Original rule21: source free B, target free b; A and B are ACTUAL
successors obtained from the two native abstraction judgments. -/
def distributionData {m} (w z b A B F H G J K X V U L I : Fin m) : Formula m :=
  (SyntaxTopFormulaSyntax.abstracted w z b A B F G).conj
    ((SyntaxTopFormulaSyntax.abstracted w z b A B H J).conj
      ((SyntaxLogicalSyntax.binaryCode 2 w G J K).conj
        ((SyntaxLogicalSyntax.singleCode 9 w K X).conj
          ((SyntaxLogicalSyntax.singleCode 9 w G V).conj
            ((SyntaxLogicalSyntax.singleCode 9 w J U).conj
              ((SyntaxLogicalSyntax.binaryCode 2 w V U L).conj (SyntaxLogicalSyntax.binaryCode 2 w X L I)))))))

derive_rename distributionData {m l} (w z b A B F H G J K X V U L I) with ρ using
  [Formula.rename, SyntaxTopFormulaSyntax.abstracted_rename, SyntaxLogicalSyntax.binaryCode_rename,
   SyntaxLogicalSyntax.singleCode_rename]

private theorem distribution_at_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B F H G J K X V U L I c row : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hd : Derives Γ (distributionData w z b A B F H G J K X V U L I))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 2 21 w (SyntaxAtomSyntax.two F H) c))
    (hr : Derives Γ (SyntaxNodeSyntax.constructor 3 0 w (SetLanguage.args3 b c I) row)) :
    Derives Γ (proved test w z b I) := by
  read_conjunction hd as ⟨hAF, hAH, hK, hX, hV, hU, hL, hI⟩
  have hEnv := SyntaxTopFormulaTyping.abstract_environment w z b A B F G hAF
  read_conjunction hEnv as ⟨hctx, hA, hB⟩
  have hFt := SyntaxTopFormulaTyping.abstract_source_type hZ w z b A B F G hw hAF
  have hHt := SyntaxTopFormulaTyping.abstract_source_type hZ w z b A B H J hw hAH
  have hGt := SyntaxTopFormulaTyping.abstract_target_type w z b A B F G hAF
  have hJt := SyntaxTopFormulaTyping.abstract_target_type w z b A B H J hAH
  have hKt := imp_type hZ w A b G J K hw hGt hJt hK
  have hXt := all_type hZ w z b A K X hw hctx hA hKt hX
  have hVt := all_type hZ w z b A G V hw hctx hA hGt hV
  have hUt := all_type hZ w z b A J U hw hctx hA hJt hU
  have hLt := imp_type hZ w z b V U L hw hVt hUt hL
  have hIt := imp_type hZ w z b X L I hw hXt hLt hI
  let env := five b F H G J
  have hN : Derives Γ (environmentNat 5 w env) := .conjI (.conjR (.conjR (FormulaCodeProperties.guards w G A b hGt)))
    (.conjI (.conjL (FormulaCodeProperties.guards w F z B hFt)) (.conjI (.conjL (FormulaCodeProperties.guards w H z B hHt))
      (.conjI (.conjL (FormulaCodeProperties.guards w G A b hGt)) (.conjI (.conjL (FormulaCodeProperties.guards w J A b hJt)) HornRuleSyntax.truth_proved))))
  have hValues : Derives Γ (LogicalRule21Head.atValues w row env (seven c K X V U L I)) := by
    change Derives Γ ((SyntaxNodeSyntax.constructor 2 21 w (SyntaxAtomSyntax.two F H) c).conj
      ((SyntaxLogicalSyntax.binaryCode 2 w G J K).conj ((SyntaxLogicalSyntax.singleCode 9 w K X).conj
        ((SyntaxLogicalSyntax.singleCode 9 w G V).conj ((SyntaxLogicalSyntax.singleCode 9 w J U).conj
          ((SyntaxLogicalSyntax.binaryCode 2 w V U L).conj ((SyntaxLogicalSyntax.binaryCode 2 w X L I).conj
            (SyntaxNodeSyntax.constructor 3 0 w (SetLanguage.args3 b c I) row))))))))
    exact .conjI hc (.conjI hK (.conjI hX (.conjI hV (.conjI hU (.conjI hL (.conjI hI hr))))))
  have hHead := LogicalRule21Head.intro_normalized w row env (seven c K X V U L I) hValues
  have hSpec := LogicalAbstractSyntax.intro_specification21 w z A env hA
    (LogicalAbstractSyntax.intro_atOneSpecification21 w z A B env hB (.conjI hFt (.conjI hHt (.conjI hAF hAH))))
  have hNormalized : Derives Γ (LogicalAbstractNodeSyntax.normalized21 w z row) := by
    apply HornBinderRules.intro_many 5 _ env
    exact of_eq (by simp only [LogicalAbstractNodeSyntax.normalizedBody21, LogicalAbstractNodeSyntax.normalizedMatrix21,
      Formula.rename, environmentNat_rename, LogicalRule21Head.normalized_rename, LogicalAbstractSyntax.specification21_rename, assign_old, assign_slot])
      (.conjI hN (.conjI hHead hSpec))
  have hNode := Derives.impE (.conjR (LogicalAbstractNode.normalized_node21_iff hZ w z row hw hz)) hNormalized
  have hOriginal := Derives.impE (.conjR (LogicalOriginalNodes.rule21_iff w row)) hNode
  have hShape : ObjectLogicalAxiom.rule21 ∈ ObjectLogicalAxiom.shapes := by
    simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]
  exact original_row hZ test ObjectLogicalAxiom.rule21 hShape w z b I c row hw hz hIt
    (ProofTreeConstructorFacts.range hZ 2 21 w c (SyntaxAtomSyntax.two F H) hw hc) hr hOriginal

private theorem distribution_at_certificate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B F H G J K X V U L I c : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hd : Derives Γ (distributionData w z b A B F H G J K X V U L I))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 2 21 w (SyntaxAtomSyntax.two F H) c)) :
    Derives Γ (proved test w z b I) := by
  have hG := SyntaxTopFormulaTyping.abstract_target_type w z b A B F G (.conjL hd)
  have hb := Derives.conjR (.conjR (FormulaCodeProperties.guards w G A b hG))
  have hIN := ProofTreeConstructorFacts.range hZ 2 7 w I (SyntaxAtomSyntax.two X L) hw (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hd)))))))
  have hcN := ProofTreeConstructorFacts.range hZ 2 21 w c (SyntaxAtomSyntax.two F H) hw hc
  have he := SyntaxConstructors.exists_constructor hZ 3 0 w (SetLanguage.args3 b c I) hw
    (.conjI hb (.conjI hcN (.conjI hIN (.eqRefl w))))
  obtain_object hQ : Q := (Formula.mem (Fin.last m) w.castSucc).conj
    (SyntaxNodeSyntax.constructor 3 0 w.castSucc (SetLanguage.args3 b.castSucc c.castSucc I.castSucc) (Fin.last m)) from he in Δ : Γ
  have hp := distribution_at_row (ZFContext.under hZ Q) test
    w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc F.castSucc H.castSucc G.castSucc J.castSucc K.castSucc X.castSucc V.castSucc U.castSucc L.castSucc I.castSucc c.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw Q)) (of_eq (empty_rename z Fin.castSucc) (under hz Q))
    (of_eq (distributionData_rename w z b A B F H G J K X V U L I Fin.castSucc) (under hd Q))
    (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map] using under hc Q) (.conjR hQ)
  exact of_eq (proved_rename test w z b I Fin.castSucc).symm hp

/-- Build the ORIGINAL rule21 certificate, row and proof internally, using the
ACTUAL two native abstraction judgments. No logical query/certificate/proof is
supplied. The result is the original forall-distribution axiom at real codes. -/
theorem distribution_axiom {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B F H G J K X V U L I : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hd : Derives Γ (distributionData w z b A B F H G J K X V U L I)) :
    Derives Γ (proved test w z b I) := by
  have hFN := SyntaxTopFormulaTyping.abstract_source_natural w z b A B F G (.conjL hd)
  have hHN := SyntaxTopFormulaTyping.abstract_source_natural w z b A B H J (.conjL (.conjR hd))
  have he := SyntaxConstructors.exists_constructor hZ 2 21 w (SyntaxAtomSyntax.two F H) hw (.conjI hFN (.conjI hHN (.eqRefl w)))
  obtain_object hQ : Q := (Formula.mem (Fin.last m) w.castSucc).conj
    (SyntaxNodeSyntax.constructor 2 21 w.castSucc (SyntaxAtomSyntax.two F.castSucc H.castSucc) (Fin.last m)) from he in Δ : Γ
  have hp := distribution_at_certificate (ZFContext.under hZ Q) test
    w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc F.castSucc H.castSucc G.castSucc J.castSucc K.castSucc X.castSucc V.castSucc U.castSucc L.castSucc I.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw Q)) (of_eq (empty_rename z Fin.castSucc) (under hz Q))
    (of_eq (distributionData_rename w z b A B F H G J K X V U L I Fin.castSucc) (under hd Q)) (.conjR hQ)
  exact of_eq (proved_rename test w z b I Fin.castSucc).symm hp

source_relation vacuityData {m l} (w z b A G V I : Fin m) via ρ :=
  ⟪successor(A, z) ∧ formulaCode(w, G, z, b) ∧ formulaCode(w, G, A, b)
    ∧ SyntaxLogicalSyntax.singleCode(9, w, G, V) ∧ SyntaxLogicalSyntax.binaryCode(2, w, G, V, I)⟫

private theorem static_types_rename {m l} (n : Nat) (w z : Fin m) (env : Fin (n+1) → Fin m) (ρ : Fin m → Fin l) :
    (LogicalStaticQueries.types n false w z env).rename ρ =
      LogicalStaticQueries.types n false (ρ w) (ρ z) (fun j => ρ (env j)) := by
  simp only [LogicalStaticQueries.types, LogicalStaticQueries.conjoin_rename, LogicalStaticQueries.typed,
    Bool.false_eq_true, ↓reduceIte, formulaCode_rename]

private theorem vacuity_at_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A G V I c row : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hd : Derives Γ (vacuityData w z b A G V I))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 22 w (fun _ => G) c))
    (hr : Derives Γ (SyntaxNodeSyntax.constructor 3 0 w (SetLanguage.args3 b c I) row)) :
    Derives Γ (proved test w z b I) := by
  read_conjunction hd as ⟨hA, hG0, hGt, hV, hI⟩
  have hVt := all_type hZ w z b A G V hw (.conjR (FormulaCodeProperties.guards w G z b hG0)) hA hGt hV
  have hIt := imp_type hZ w z b G V I hw hG0 hVt hI
  let env := SyntaxAtomSyntax.two b G
  have hN : Derives Γ (environmentNat 2 w env) := .conjI (.conjR (.conjR (FormulaCodeProperties.guards w G z b hG0)))
    (.conjI (.conjL (FormulaCodeProperties.guards w G z b hG0)) HornRuleSyntax.truth_proved)
  have hValues : Derives Γ (LogicalRule22Head.atValues w row env (SetLanguage.args3 c V I)) := by
    change Derives Γ ((SyntaxNodeSyntax.constructor 1 22 w (fun _ => G) c).conj
      ((SyntaxLogicalSyntax.singleCode 9 w G V).conj ((SyntaxLogicalSyntax.binaryCode 2 w G V I).conj
        (SyntaxNodeSyntax.constructor 3 0 w (SetLanguage.args3 b c I) row))))
    exact .conjI hc (.conjI hV (.conjI hI hr))
  have hHead := LogicalRule22Head.intro_normalized w row env (SetLanguage.args3 c V I) hValues
  have hTypes : Derives Γ (LogicalStaticQueries.types 1 false w z env) := .conjI hG0 HornRuleSyntax.truth_proved
  have hNormalized : Derives Γ (LogicalStaticNodeSyntax.normalized 1 false (@LogicalRule22Head.normalized) w z row) := by
    apply HornBinderRules.intro_many 2 _ env
    exact of_eq (by simp only [LogicalStaticNodeSyntax.normalizedBody, LogicalStaticNodeSyntax.normalizedMatrix,
      Formula.rename, environmentNat_rename, LogicalRule22Head.normalized_rename, static_types_rename, assign_old, assign_slot])
      (.conjI hN (.conjI hHead hTypes))
  have hNode := Derives.impE (.conjR (LogicalStaticNode.normalized_node_iff hZ 1 false ObjectLogicalAxiom.rule22.head
    (@LogicalRule22Head.normalized) LogicalStaticPatterns.rule22_head_variables (@LogicalRule22Head.head_iff) w z row hw hz)) hNormalized
  have hOriginal := Derives.impE (.conjR (LogicalOriginalNodes.rule22_iff w row)) hNode
  have hShape : ObjectLogicalAxiom.rule22 ∈ ObjectLogicalAxiom.shapes := by
    simp only [ObjectLogicalAxiom.shapes, List.mem_cons, or_true, true_or]
  exact original_row hZ test ObjectLogicalAxiom.rule22 hShape w z b I c row hw hz hIt
    (ProofTreeConstructorFacts.range hZ 1 22 w c (fun _ => G) hw hc) hr hOriginal

private theorem vacuity_at_certificate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A G V I c : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hd : Derives Γ (vacuityData w z b A G V I))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 1 22 w (fun _ => G) c)) :
    Derives Γ (proved test w z b I) := by
  have hG := Derives.conjL (.conjR hd)
  have hb := Derives.conjR (.conjR (FormulaCodeProperties.guards w G z b hG))
  have hIN := ProofTreeConstructorFacts.range hZ 2 7 w I (SyntaxAtomSyntax.two G V) hw (.conjR (.conjR (.conjR (.conjR hd))))
  have hcN := ProofTreeConstructorFacts.range hZ 1 22 w c (fun _ => G) hw hc
  have he := SyntaxConstructors.exists_constructor hZ 3 0 w (SetLanguage.args3 b c I) hw
    (.conjI hb (.conjI hcN (.conjI hIN (.eqRefl w))))
  obtain_object hQ : Q := (Formula.mem (Fin.last m) w.castSucc).conj
    (SyntaxNodeSyntax.constructor 3 0 w.castSucc (SetLanguage.args3 b.castSucc c.castSucc I.castSucc) (Fin.last m)) from he in Δ : Γ
  have hp := vacuity_at_row (ZFContext.under hZ Q) test
    w.castSucc z.castSucc b.castSucc A.castSucc G.castSucc V.castSucc I.castSucc c.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw Q)) (of_eq (empty_rename z Fin.castSucc) (under hz Q))
    (of_eq (vacuityData_rename w z b A G V I Fin.castSucc) (under hd Q))
    (by simpa only [Formula.raise, SyntaxNodeSyntax.constructor_rename] using under hc Q) (.conjR hQ)
  exact of_eq (proved_rename test w z b I Fin.castSucc).symm hp

/-- ORIGINAL rule22 proof at real formula/forall/implication codes. Both logical
certificate and row are internally generated; no query or proof is supplied. -/
theorem vacuity_axiom {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A G V I : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hd : Derives Γ (vacuityData w z b A G V I)) : Derives Γ (proved test w z b I) := by
  have hGN := Derives.conjL (FormulaCodeProperties.guards w G z b (.conjL (.conjR hd)))
  have he := SyntaxConstructors.exists_constructor hZ 1 22 w (fun _ => G) hw (.conjI hGN (.eqRefl w))
  obtain_object hQ : Q from he in Δ : Γ
  have hp := vacuity_at_certificate (ZFContext.under hZ Q) test
    w.castSucc z.castSucc b.castSucc A.castSucc G.castSucc V.castSucc I.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw Q)) (of_eq (empty_rename z Fin.castSucc) (under hz Q))
    (of_eq (vacuityData_rename w z b A G V I Fin.castSucc) (under hd Q)) (.conjR hQ)
  exact of_eq (proved_rename test w z b I Fin.castSucc).symm hp

private theorem forall_proof {m} {Γ : Context m} (test : Formula 1) (w z b F c : Fin m)
    (h : Derives Γ (InternalProofOperations.existsResult test 3 w z (SetLanguage.args3 b F c))) :
    Derives Γ (InternalProofConjunction.proved test w z b F) := by
  obtain_object ht : T from h in Δ : Γ
  have out : Derives Δ (InternalProofConjunction.proved test w.castSucc z.castSucc b.castSucc F.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, InternalMPProof.annotated_rename,
      empty_rename, ProofTreeEntryFacts.root_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (show Derives Δ ((Formula.mem (Fin.last m) w.castSucc).conj
        ((InternalMPProof.annotated test w.castSucc z.castSucc b.castSucc F.castSucc (Fin.last m)).conj
          ((empty b.castSucc).imp (ProofTreeEntrySyntax.root test w.castSucc (Fin.last m) F.castSucc)))) from
        .conjI (.conjL ht) (.conjR (.conjR ht)))
  exact of_eq (InternalProofConjunction.proved_rename test w z b F Fin.castSucc).symm out

/-- Original forall body and complete original proof/Root package. -/
def allProved {m} (test : Formula 1) (w z b J : Fin m) : Formula m := .ex
  ((SyntaxLogicalSyntax.singleCode 9 w.castSucc J.castSucc (Fin.last m)).conj
    (proved test w.castSucc z.castSucc b.castSucc (Fin.last m)))

derive_rename allProved {m l} (test : Formula 1) (w z b J : Fin m) (ρ : Fin m → Fin l) by
  simp only [allProved, Formula.rename, SyntaxLogicalSyntax.singleCode_rename, proved_rename,
    Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

private theorem generalize_at_child {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B F J p : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B F J))
    (hpn : Derives Γ (.mem p w)) (hp : Derives Γ (InternalMPProof.annotated test w z B F p)) :
    Derives Γ (allProved test w z b J) := by
  have he := InternalProofOperations.forall_produce hZ test w z b A B F J p hw hz (.conjI ha (.conjI hpn hp))
  obtain_object hQ : Q := (SyntaxNodeSyntax.constructor 1 9 w.castSucc (fun _ : Fin 1 => J.castSucc) (Fin.last m)).conj
    (InternalProofOperations.existsResult test 3 w.castSucc z.castSucc (SetLanguage.args3 b.castSucc (Fin.last m) p.castSucc)) from he in Δ : Γ
  have hpU := forall_proof test w.castSucc z.castSucc b.castSucc (Fin.last m) p.castSucc (.conjR hQ)
  have hout : Derives Δ (allProved test w.castSucc z.castSucc b.castSucc J.castSucc) := by
    apply Derives.exI (Fin.last m)
    have hPair : Derives Δ ((SyntaxLogicalSyntax.singleCode 9 w.castSucc J.castSucc (Fin.last m)).conj
      (proved test w.castSucc z.castSucc b.castSucc (Fin.last m))) := .conjI (.conjL hQ) hpU
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxLogicalSyntax.singleCode_rename,
      proved_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hPair
  exact of_eq (allProved_rename test w z b J Fin.castSucc).symm hout

/-- Consume a REAL mode3 abstraction and an existing internal child proof.
The original forall node, forall code, proof and conditional Root are generated
internally; no child code or runtime scope is assumed externally standard. -/
theorem generalize {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B F J : Fin m) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (SyntaxTopFormulaSyntax.abstracted w z b A B F J))
    (hp : Derives Γ (proved test w z B F)) : Derives Γ (allProved test w z b J) := by
  obtain_object hQ : Q := (Formula.mem (Fin.last m) w.castSucc).conj
    ((InternalMPProof.annotated test w.castSucc z.castSucc B.castSucc F.castSucc (Fin.last m)).conj
      ((empty B.castSucc).imp (ProofTreeEntrySyntax.root test w.castSucc (Fin.last m) F.castSucc))) from hp in Δ : Γ
  have hout := generalize_at_child (ZFContext.under hZ Q) test
    w.castSucc z.castSucc b.castSucc A.castSucc B.castSucc F.castSucc J.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw Q)) (of_eq (empty_rename z Fin.castSucc) (under hz Q))
    (of_eq (SyntaxTopFormulaSyntax.abstracted_rename w z b A B F J Fin.castSucc) (under ha Q)) (.conjL hQ) (.conjL (.conjR hQ))
  exact of_eq (allProved_rename test w z b J Fin.castSucc).symm hout

/-- A fixed background is unchanged by the ACTUAL abstraction: W abstracts
back to the SAME G, which has bound scope zero. The child proof has the real
extended free scope B, not an externally fixed numeral scope. -/
def input {m} (test : Formula 1) (w z b A B G W F J I : Fin m) : Formula m :=
  (omega w).conj ((empty z).conj ((formulaCode w G z b).conj
    ((SyntaxTopFormulaSyntax.abstracted w z b A B W G).conj
      ((SyntaxTopFormulaSyntax.abstracted w z b A B F J).conj
        ((SyntaxLogicalSyntax.binaryCode 2 w W F I).conj (proved test w z B I))))))

source_relation guarded {m l} (test : Formula 1) (w z b G J : Fin m) via ρ :=
  ⟪∃ x, SyntaxLogicalSyntax.singleCode(9, w, J, x) ∧ InternalProofBackground.implication(test, w, z, b, G, x)⟫

/-- Full same-background forall introduction. Generate EVERY formula,
certificate, row and proof witness using the ORIGINAL mode3, forall node,
rule21/rule22 and MP/compose producers. Neither G nor the conclusion is assumed
proved. All runtime scopes and codes remain arbitrary internal/nonstandard. -/
theorem guarded_generalize {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1)
    (w z b A B G W F J I : Fin m) (h : Derives Γ (input test w z b A B G W F J I)) :
    Derives Γ (guarded test w z b G J) := by
  read_conjunction h as ⟨hw, hz, hG0, hAW, hAF, hCI, hpI⟩
  have hEnv := SyntaxTopFormulaTyping.abstract_environment w z b A B W G hAW
  read_conjunction hEnv as ⟨hctx, hA, _⟩
  have hWt := SyntaxTopFormulaTyping.abstract_source_type hZ w z b A B W G hw hAW
  have hFt := SyntaxTopFormulaTyping.abstract_source_type hZ w z b A B F J hw hAF
  have hGt := SyntaxTopFormulaTyping.abstract_target_type w z b A B W G hAW
  have hJt := SyntaxTopFormulaTyping.abstract_target_type w z b A B F J hAF
  have hIt := imp_type hZ w z B W F I hw hWt hFt hCI
  -- Abstract the implication, then generalize its actual proof.
  obtain_zf hZ ⟨K, hK⟩ from (implication_witness hZ hw hGt hJt)
    lifting [w z b A B G W F J I] keeping [hw, hz, hG0, hAW, hAF, hCI, hpI, hEnv, hctx, hA, hGt, hJt, hIt]
  read_conjunction hK as ⟨_, hcK, htK⟩
  have hAbsI := Derives.impE (.conjR (SyntaxTopFormulaLogicalEndpoints.abstract_binary_iff hZ 2
    w z b A B I K W F G J hw (.conjI hEnv hIt) hCI hcK)) (.conjI hAW hAF)
  obtain_zf hZ ⟨X, hX⟩ from (generalize hZ test w z b A B I K hw hz hAbsI hpI)
    lifting [w z b A B G W F J K] keeping [hw, hz, hG0, hAW, hAF, hctx, hA, hGt, hJt, hcK, htK]
  read_conjunction hX as ⟨hcX, hpX⟩
  have htX := all_type hZ w z b A K X hw hctx hA htK hcX
  -- V and U are the two quantified codes occurring in the distribution axiom.
  have ng := Derives.conjL (FormulaCodeProperties.guards w G A b hGt)
  obtain_zf hZ ⟨V, hV⟩ from (SyntaxConstructors.exists_constructor hZ 1 9 w (fun _ => G) hw (.conjI ng (.eqRefl w)))
    lifting [w z b A B G W F J K X] keeping [hw, hz, hG0, hAW, hAF, hctx, hA, hGt, hJt, hcK, hcX, hpX, htX]
  have hcV := Derives.conjR hV
  have htV := all_type hZ w z b A G V hw hctx hA hGt hcV
  have nj := Derives.conjL (FormulaCodeProperties.guards w J A b hJt)
  obtain_zf hZ ⟨U, hU⟩ from (SyntaxConstructors.exists_constructor hZ 1 9 w (fun _ => J) hw (.conjI nj (.eqRefl w)))
    lifting [w z b A B G W F J K X V] keeping [hw, hz, hG0, hAW, hAF, hctx, hA, hGt, hJt, hcK, hcX, hpX, htX, hcV, htV]
  have hcU := Derives.conjR hU
  have htU := all_type hZ w z b A J U hw hctx hA hJt hcU
  obtain_zf hZ ⟨L, hL⟩ from (implication_witness hZ hw htV htU)
    lifting [w z b A B G W F J K X V U] keeping [hw, hz, hG0, hAW, hAF, hA, hGt, hcK, hcX, hpX, htX, hcV, htV, hcU, htU]
  read_conjunction hL as ⟨_, hcL, htL⟩
  obtain_zf hZ ⟨Ax, hAx⟩ from (implication_witness hZ hw htX htL)
    lifting [w z b A B G W F J K X V U L] keeping [hw, hz, hG0, hAW, hAF, hA, hGt, hcK, hcX, hpX, htX, hcV, htV, hcU, htU, hcL, htL]
  have hcAx := Derives.conjL (.conjR hAx)
  have hpAx := distribution_axiom hZ test w z b A B W F G J K X V U L Ax hw hz
    (.conjI hAW (.conjI hAF (.conjI hcK (.conjI hcX (.conjI hcV (.conjI hcU (.conjI hcL hcAx)))))))
  have hpL := InternalProofConjunction.modus_ponens hZ test w z b X L Ax hw hz htX htL hcAx hpX hpAx
  -- Vacuity supplies G → V. Composition with V → U gives the requested guard.
  obtain_zf hZ ⟨Vac, hVac⟩ from (implication_witness hZ hw hG0 htV)
    lifting [w z b A G V U L] keeping [hw, hz, hG0, hA, hGt, hcV, htV, hcU, htU, hcL, hpL]
  have hcVac := Derives.conjL (.conjR hVac)
  have hpVac := vacuity_axiom hZ test w z b A G V Vac hw hz (.conjI hA (.conjI hG0 (.conjI hGt (.conjI hcV hcVac))))
  obtain_zf hZ ⟨Out, hOut⟩ from (implication_witness hZ hw hG0 htU)
    lifting [w z b G V U Vac L] keeping [hw, hz, hG0, htV, hcU, htU, hcVac, hcL, hpVac, hpL]
  have hcOut := Derives.conjL (.conjR hOut)
  have hpOut := InternalProofImplication.compose hZ test w z b G V U Vac L Out hw hz hG0 htV htU hcVac hcL hcOut hpVac hpL
  have hImp := InternalProofBackground.implication_of_proved hcOut hpOut
  conv => arg 2; simp only [Formula.raise, guarded_rename]
  apply Derives.exI U
  exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxLogicalSyntax.singleCode_rename,
    InternalProofBackground.implication_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] <;> rfl) (.conjI hcU hImp)

end PPAC.Migration.InternalProofUniversal
