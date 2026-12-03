import PPAC.Migration.InternalProofTemplates
import PPAC.Migration.InternalProofImplication
import PPAC.Migration.ForcingOpenCode
import PPAC.Migration.ForcingCodeBinary
import PPAC.Migration.ForcingCodeUnary
import PPAC.Migration.Internal.LogicalInstantiateNode
import PPAC.Migration.Internal.LogicalOriginalNodes
import PPAC.Migration.Internal.SyntaxTopFormulaTyping
import PPAC.Migration.Internal.SyntaxTopFormulaExistence

/-! Actual original rule20 proof production, consuming original InstantiateTop
correctness and its complete queries. All certificate/axiom/MP witnesses are
internally constructed; arbitrary internal formulas, terms and scopes include
nonstandard values. This is a native proof operation, not forcing MP. -/
namespace PPAC.Migration.InternalProofQuantifier
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open InternalProofConjunction (proved proved_rename)
open YesMetaZFC.Automation
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

private def four {m} (b F t N : Fin m) : Fin 4 → Fin m := Fin.cases b (Fin.cases F (SyntaxAtomSyntax.two t N))
private theorem original20 : ObjectLogicalAxiom.rule20 ∈ ObjectLogicalAxiom.shapes := by
  simp only [ObjectLogicalAxiom.shapes, List.mem_cons, true_or, or_true]

private theorem types {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b A F t N U : Fin m)
    (hw : Derives Γ (omega w))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A t F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U)) :
    Derives Γ ((formulaCode w U z b).conj (formulaCode w N z b)) := by
  have henv := SyntaxTopFormulaTyping.instantiate_environment w z b A t F N hi
  have hF := SyntaxTopFormulaTyping.instantiate_source_type hZ w z b A t F N hw hi
  have hN := SyntaxTopFormulaTyping.instantiate_target_type w z b A t F N hi
  have hs : Derives Γ (FormulaCodeRecursiveSyntax.stepCheck true w F z b) := by
    apply Derives.exI A
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, successor_rename, formulaCode_rename,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (.conjR henv) hF)
  have hU := Derives.impE (.conjR (FormulaCodeKnownLogical.forall_iff hZ w z b F U hw hu)) (.conjI (.conjL (.conjL henv)) hs)
  exact .conjI hU hN

private theorem at_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (w z b A F t N U I c row : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A t F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U))
    (hI : Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two U N) I))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 2 20 w (SyntaxAtomSyntax.two F t) c))
    (hr : Derives Γ (SyntaxNodeSyntax.constructor 3 0 w (SetLanguage.args3 b c I) row)) :
    Derives Γ (proved test w z b I) := by
  let env := four b F t N
  have henv := SyntaxTopFormulaTyping.instantiate_environment w z b A t F N hi
  have hF := SyntaxTopFormulaTyping.instantiate_source_type hZ w z b A t F N hw hi
  have hN := SyntaxTopFormulaTyping.instantiate_target_type w z b A t F N hi
  have hFN := FormulaCodeProperties.guards w F A b hF
  have hNN := FormulaCodeProperties.guards w N z b hN
  have hTN := SyntaxTerms.range hZ w z b t hw (.conjL henv)
  have hn : Derives Γ (environmentNat 4 w env) := .conjI (.conjR (.conjR hFN))
    (.conjI (.conjL hFN) (.conjI hTN (.conjI (.conjL hNN) HornRuleSyntax.truth_proved)))
  have hnorm := LogicalRule20Head.intro_normalized w row env (SetLanguage.args3 c U I) (.conjI hc (.conjI hu (.conjI hI hr)))
  have hh := Derives.impE (.conjR (LogicalRule20Head.head_iff hZ w row env hw hn)) hnorm
  have hs := LogicalInstantiateSyntax.intro_specification4 w z A env (.conjR henv) (.conjI hF (.conjI (.conjL henv) hi))
  have hspec : Derives Γ (LogicalInstantiateNodeSyntax.specification4 true w z row) := by
    apply HornBinderRules.intro_many 4 _ env
    exact of_eq (by simp only [LogicalInstantiateNodeSyntax.specificationBody4, LogicalInstantiateNodeSyntax.specificationMatrix4,
      Formula.rename, environmentNat_rename, graph_rename, LogicalInstantiateSyntax.specification4_rename, assign_old, assign_slot]; rfl) (.conjI hn (.conjI hh hs))
  have hn4 := Derives.impE (.conjR (LogicalInstantiateNode.node4_iff hZ true w z row hw hz)) hspec
  have hn20 := Derives.impE (.conjR (LogicalOriginalNodes.rule20_iff w row)) hn4
  have htable : Derives Γ (LogicalOriginalNodeSyntax.table w row) := ProofTreeRootSyntax.disjoin_intro _ _
    (List.mem_map.mpr ⟨ObjectLogicalAxiom.rule20, original20, rfl⟩) hn20
  have hquery : Derives Γ (OriginalLogicalExprQuery.rowQuery 3 0 w (SetLanguage.args3 b c I)) := by
    apply Derives.exI row
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      LogicalTableRenaming.table_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI hr htable)
  have hT := types hZ w z b A F t N U hw hi hu
  have hIT := Derives.impE (.conjR (FormulaCodeKnownLogical.binary2_iff hZ w z b U N I hw hI))
    (.conjI (.conjR (FormulaCodeProperties.guards w N z b hN)) hT)
  have hcN := ProofTreeConstructorFacts.range hZ 2 20 w c (SyntaxAtomSyntax.two F t) hw hc
  exact InternalProofTemplates.logical_proof test w z b I c
    (InternalProofOperations.logical hZ test w z b I c hw hz (.conjI hIT (.conjI hcN hquery)))

private theorem at_certificate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (w z b A F t N U I c : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A t F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U))
    (hI : Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two U N) I))
    (hc : Derives Γ (SyntaxNodeSyntax.constructor 2 20 w (SyntaxAtomSyntax.two F t) c)) :
    Derives Γ (proved test w z b I) := by
  have hT := types hZ w z b A F t N U hw hi hu
  have hctx := Derives.conjR (FormulaCodeProperties.guards w N z b (.conjR hT))
  have hIN := ProofTreeConstructorFacts.range hZ 2 7 w I (SyntaxAtomSyntax.two U N) hw hI
  have hcN := ProofTreeConstructorFacts.range hZ 2 20 w c (SyntaxAtomSyntax.two F t) hw hc
  have hinputs := SyntaxForestSyntax.intro_inputs 3 w (SetLanguage.args3 b c I)
    (fun i => Fin.cases (.conjR hctx) (fun i => Fin.cases hcN (fun i => Fin.cases hIN (fun e => Fin.elim0 e) i) i) i)
  let E := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor 3 0 w.castSucc (SetLanguage.args3 b.castSucc c.castSucc I.castSucc) (Fin.last m))
  let Δ := Context.add E (Context.image Formula.raise Γ)
  have hex : Derives Γ (.ex E) := of_eq (by simp only [E, SyntaxNodeSyntax.existsConstructor]; rfl) (SyntaxConstructors.exists_constructor hZ 3 0 w (SetLanguage.args3 b c I) hw hinputs)
  apply Derives.exE (p := E) hex
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have out := at_row (ZFContext.under hZ E) test w.castSucc z.castSucc b.castSucc A.castSucc F.castSucc t.castSucc N.castSucc U.castSucc I.castSucc c.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw E)) (of_eq (empty_rename z Fin.castSucc) (under hz E))
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename w z b A t F N Fin.castSucc) (under hi E))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 9 w F U Fin.castSucc) (under hu E))
    (of_eq (by simp only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (under hI E))
    (of_eq (by simp only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (under hc E)) (.conjR hE)
  exact of_eq (proved_rename test w z b I Fin.castSucc).symm out

/-- Generate the ORIGINAL rule20 axiom proof with its complete actual queries.
Neither an axiom certificate nor a proof of the implication is supplied. -/
theorem universal_axiom {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (w z b A F t N U I : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A t F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U))
    (hI : Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two U N) I)) :
    Derives Γ (proved test w z b I) := by
  have hFN := SyntaxTopFormulaTyping.instantiate_source_natural w z b A t F N hi
  have hTN := SyntaxTerms.range hZ w z b t hw (.conjL (SyntaxTopFormulaTyping.instantiate_environment w z b A t F N hi))
  have hinputs := SyntaxForestSyntax.intro_inputs 2 w (SyntaxAtomSyntax.two F t)
    (fun i => Fin.cases hFN (fun i => Fin.cases hTN (fun e => Fin.elim0 e) i) i)
  let E := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor 2 20 w.castSucc (SyntaxAtomSyntax.two F.castSucc t.castSucc) (Fin.last m))
  let Δ := Context.add E (Context.image Formula.raise Γ)
  have hex : Derives Γ (.ex E) := of_eq (by simp only [E, SyntaxNodeSyntax.existsConstructor, SyntaxAtomSyntax.two_map]) (SyntaxConstructors.exists_constructor hZ 2 20 w (SyntaxAtomSyntax.two F t) hw hinputs)
  apply Derives.exE (p := E) hex
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have out := at_certificate (ZFContext.under hZ E) test w.castSucc z.castSucc b.castSucc A.castSucc F.castSucc t.castSucc N.castSucc U.castSucc I.castSucc (Fin.last m)
    (of_eq (omega_rename w Fin.castSucc) (under hw E)) (of_eq (empty_rename z Fin.castSucc) (under hz E))
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename w z b A t F N Fin.castSucc) (under hi E))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 9 w F U Fin.castSucc) (under hu E))
    (of_eq (by simp only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (under hI E)) (.conjR hE)
  exact of_eq (proved_rename test w z b I Fin.castSucc).symm out

/-- Actual universal elimination: construct the rule20 axiom and a genuine MP
parent. Every term, formula, scope and proof code may be internally nonstandard. -/
theorem eliminate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (w z b A F t N U : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A t F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U))
    (hp : Derives Γ (proved test w z b U)) : Derives Γ (proved test w z b N) := by
  have hT := types hZ w z b A F t N U hw hi hu
  have hUN := Derives.conjL (FormulaCodeProperties.guards w U z b (.conjL hT))
  have hNN := Derives.conjL (FormulaCodeProperties.guards w N z b (.conjR hT))
  have hinputs := SyntaxForestSyntax.intro_inputs 2 w (SyntaxAtomSyntax.two U N)
    (fun i => Fin.cases hUN (fun i => Fin.cases hNN (fun e => Fin.elim0 e) i) i)
  let E := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two U.castSucc N.castSucc) (Fin.last m))
  let Δ := Context.add E (Context.image Formula.raise Γ)
  have hex : Derives Γ (.ex E) := of_eq (by simp only [E, SyntaxNodeSyntax.existsConstructor, SyntaxAtomSyntax.two_map]) (SyntaxConstructors.exists_constructor hZ 2 7 w (SyntaxAtomSyntax.two U N) hw hinputs)
  apply Derives.exE (p := E) hex
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  move_facts (under · E) with [hw => hw1, hz => hz1 : empty_rename]
  have hZ1 := ZFContext.under hZ E
  move_facts (under · E) with [hi => hi1, hu => hu1 : SyntaxLogicalSyntax.singleCode_rename]
  have haxiom := universal_axiom hZ1 test w.castSucc z.castSucc b.castSucc A.castSucc F.castSucc t.castSucc N.castSucc U.castSucc (Fin.last m) hw1 hz1 hi1 hu1 (.conjR hE)
  have hout := InternalProofConjunction.modus_ponens hZ1 test w.castSucc z.castSucc b.castSucc U.castSucc N.castSucc (Fin.last m)
    hw1 hz1 (of_eq (formulaCode_rename w U z b Fin.castSucc) (under (.conjL hT) E))
    (of_eq (formulaCode_rename w N z b Fin.castSucc) (under (.conjR hT) E)) (.conjR hE)
    (of_eq (proved_rename test w z b U Fin.castSucc) (under hp E)) haxiom
  exact of_eq (proved_rename test w z b N Fin.castSucc).symm hout

private def instanceData {m} (test : Formula 1) (w z b F t A N : Fin m) : Formula m :=
  (successor A z).conj ((SyntaxTopFormulaSyntax.instantiated w z b A t F N).conj (proved test w z b N))
private theorem instanceData_rename {m l} (test : Formula 1) (w z b F t A N : Fin m) (r : Fin m → Fin l) :
    (instanceData test w z b F t A N).rename r = instanceData test (r w) (r z) (r b) (r F) (r t) (r A) (r N) := by
  simp only [instanceData, Formula.rename, successor_rename, SyntaxTopFormulaSyntax.instantiated_rename, proved_rename]
private def instanceBody {m} (test : Formula 1) (w z b F t : Fin m) : Formula (m+2) :=
  instanceData test (old 2 w) (old 2 z) (old 2 b) (old 2 F) (old 2 t) (slot 2 0) (slot 2 1)

/-- The actual original substitution result AND its actual original proof.
Both the bound-one scope and output code are internally quantified. -/
def instantiatedProof {m} (test : Formula 1) (w z b F t : Fin m) : Formula m := existsMany 2 (instanceBody test w z b F t)

derive_rename instantiatedProof {m l} (test : Formula 1) (w z b F t : Fin m) (r : Fin m → Fin l) by
  simp only [instantiatedProof, existsMany_rename, instanceBody, instanceData_rename, lift_old, lift_slot]

private theorem intro_instance {m} {Γ : Context m} (test : Formula 1) (w z b F t A N : Fin m)
    (hA : Derives Γ (successor A z)) (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A t F N))
    (hp : Derives Γ (proved test w z b N)) : Derives Γ (instantiatedProof test w z b F t) := by
  apply HornBinderRules.intro_many 2 _ (SyntaxAtomSyntax.two A N)
  exact of_eq (by simp only [instanceBody, instanceData_rename, assign_old, assign_slot]; rfl) (.conjI hA (.conjI hi hp))

private theorem at_scope {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (w z b A F t U : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hA : Derives Γ (successor A z))
    (hF : Derives Γ (formulaCode w F A b)) (ht : Derives Γ (SyntaxTermSyntax.term w z b t))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U)) (hp : Derives Γ (proved test w z b U)) :
    Derives Γ (instantiatedProof test w z b F t) := by
  have hin : Derives Γ (SyntaxTopFormulaSyntax.instantiateInput w z b A t F) := .conjI (.conjI ht hA) hF
  obtain_object hE : E := SyntaxTopFormulaSyntax.instantiated w.castSucc z.castSucc b.castSucc A.castSucc t.castSucc F.castSucc (Fin.last m)
    from (SyntaxTopFormulaExistence.instantiate_exists hZ w z b A t F hw hin) in Δ : Γ
  have hproof := eliminate (ZFContext.under hZ E) test w.castSucc z.castSucc b.castSucc A.castSucc F.castSucc t.castSucc (Fin.last m) U.castSucc
    (of_eq (omega_rename w Fin.castSucc) (under hw E)) (of_eq (empty_rename z Fin.castSucc) (under hz E)) hE
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 9 w F U Fin.castSucc) (under hu E))
    (of_eq (proved_rename test w z b U Fin.castSucc) (under hp E))
  exact of_eq (instantiatedProof_rename test w z b F t Fin.castSucc).symm
    (intro_instance test w.castSucc z.castSucc b.castSucc F.castSucc t.castSucc A.castSucc (Fin.last m)
      (of_eq (successor_rename A z Fin.castSucc) (under hA E)) hE hproof)

/-- Construct the instance code as well as its proof from the actual parent
proof and a legal term. No output code, operation judgment or scope witness is
supplied; all are produced internally by the existing original operations. -/
theorem instantiate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (w z b F t U : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hU : Derives Γ (formulaCode w U z b))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U)) (ht : Derives Γ (SyntaxTermSyntax.term w z b t))
    (hp : Derives Γ (proved test w z b U)) : Derives Γ (instantiatedProof test w z b F t) := by
  have htypes := Derives.impE (.conjL (FormulaCodeKnownLogical.forall_iff hZ w z b F U hw hu)) hU
  obtain_object hE : E := (successor (Fin.last m) z.castSucc).conj (formulaCode w.castSucc F.castSucc (Fin.last m) b.castSucc)
    from (.conjR htypes) in Δ : Γ
  have out := at_scope (ZFContext.under hZ E) test w.castSucc z.castSucc b.castSucc (Fin.last m) F.castSucc t.castSucc U.castSucc
    (of_eq (omega_rename w Fin.castSucc) (under hw E)) (of_eq (empty_rename z Fin.castSucc) (under hz E)) (.conjL hE) (.conjR hE)
    (of_eq (SyntaxTermSyntax.term_rename w z b t Fin.castSucc) (under ht E))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 9 w F U Fin.castSucc) (under hu E))
    (of_eq (proved_rename test w z b U Fin.castSucc) (under hp E))
  exact of_eq (instantiatedProof_rename test w z b F t Fin.castSucc).symm out

/-- Preserve a COMMON actual background formula: from a proof of B→forall F
construct B→instance F. No proof or truth of B is assumed. Reuse the existing
original K/S implication composition, not a new deduction backend. -/
theorem guarded_eliminate {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (test : Formula 1) (w z b A F term N U B I K : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hi : Derives Γ (SyntaxTopFormulaSyntax.instantiated w z b A term F N))
    (hu : Derives Γ (SyntaxLogicalSyntax.singleCode 9 w F U)) (hB : Derives Γ (formulaCode w B z b))
    (hI : Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two B U) I))
    (hK : Derives Γ (SyntaxNodeSyntax.constructor 2 7 w (SyntaxAtomSyntax.two B N) K))
    (hp : Derives Γ (proved test w z b I)) : Derives Γ (proved test w z b K) := by
  have hT := types hZ w z b A F term N U hw hi hu
  have hUN := Derives.conjL (FormulaCodeProperties.guards w U z b (.conjL hT))
  have hNN := Derives.conjL (FormulaCodeProperties.guards w N z b (.conjR hT))
  have hinputs := SyntaxForestSyntax.intro_inputs 2 w (SyntaxAtomSyntax.two U N)
    (fun i => Fin.cases hUN (fun i => Fin.cases hNN (fun e => Fin.elim0 e) i) i)
  let E := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor 2 7 w.castSucc (SyntaxAtomSyntax.two U.castSucc N.castSucc) (Fin.last m))
  let Δ := Context.add E (Context.image Formula.raise Γ)
  have hex : Derives Γ (.ex E) := of_eq (by simp only [E, SyntaxNodeSyntax.existsConstructor, SyntaxAtomSyntax.two_map])
    (SyntaxConstructors.exists_constructor hZ 2 7 w (SyntaxAtomSyntax.two U N) hw hinputs)
  apply Derives.exE (p := E) hex
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  move_facts (under · E) with [hw => hw1, hz => hz1 : empty_rename]
  have hZ1 := ZFContext.under hZ E
  have haxiom := universal_axiom hZ1 test w.castSucc z.castSucc b.castSucc A.castSucc F.castSucc term.castSucc N.castSucc U.castSucc (Fin.last m) hw1 hz1
    (of_eq (SyntaxTopFormulaSyntax.instantiated_rename w z b A term F N Fin.castSucc) (under hi E))
    (of_eq (SyntaxLogicalSyntax.singleCode_rename 9 w F U Fin.castSucc) (under hu E)) (.conjR hE)
  have hout := InternalProofImplication.compose hZ1 test w.castSucc z.castSucc b.castSucc B.castSucc U.castSucc N.castSucc I.castSucc (Fin.last m) K.castSucc
    hw1 hz1 (of_eq (formulaCode_rename w B z b Fin.castSucc) (under hB E))
    (of_eq (formulaCode_rename w U z b Fin.castSucc) (under (.conjL hT) E))
    (of_eq (formulaCode_rename w N z b Fin.castSucc) (under (.conjR hT) E))
    (of_eq (by simp only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (under hI E)) (.conjR hE)
    (of_eq (by simp only [Formula.raise, SyntaxNodeSyntax.constructor_rename, SyntaxAtomSyntax.two_map]) (under hK E))
    (of_eq (proved_rename test w z b I Fin.castSucc) (under hp E)) haxiom
  exact of_eq (proved_rename test w z b K Fin.castSucc).symm hout

end PPAC.Migration.InternalProofQuantifier
