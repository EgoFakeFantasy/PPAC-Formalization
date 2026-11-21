import PPAC.Migration.ForcingFilteredSupport
import PPAC.Migration.ForcingSeparationConstructible
import PPAC.Migration.ForcingCollectionReturned

/-! The namehood and hereditary clauses of OpenAI's `separate`.
The filter may use any internal matrix. Only its actual entries, the
original parent, and the symmetry of this particular set are used here. -/
namespace PPAC.Migration.ForcingFilteredDomain
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open ForcingTargetTheory (constructibleNameDomain)
open ForcingConcreteSystem (forcingRho)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 16384
attribute [local irreducible] ForcingTargetTheory.constructibleNameDomain

/-- Every selected pair consists of an original child and a condition. -/
def entries {m} (P parent filtered : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) filtered.castSucc).imp (.ex (.ex
    ((PairSyntax.ordered (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc (Fin.last (m+2))).conj
      ((Formula.mem (Fin.last (m+2)) P.castSucc.castSucc.castSucc).conj
        (.ex (Source.SetLanguage.edge parent.castSucc.castSucc.castSucc.castSucc
          (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3)))))))))

private theorem entries_semantics {M : FirstOrder.Structure.{0,0,0,0} ℒ} {m : Nat}
    (v : Fin m → M.Carrier .set) (P parent filtered : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v (entries P parent filtered) ↔
      ∀ z, (Project.FirstOrderSemantics.reduct M).mem z (v filtered) →
        ∃ child p, PureKuratowski.Code M z child p ∧ (Project.FirstOrderSemantics.reduct M).mem p (v P) ∧
          ∃ oldCond, PureKuratowski.PairMember M child oldCond (v parent) := by
  simp only [entries, KuratowskiZF.source_code (M := M), KuratowskiZF.source_edge (M := M),
    Formula.Realize, Fin.lastCases_last, Fin.lastCases_castSucc] <;> rfl

private def parentSlots : Fin 41 → Fin 42 :=
  Fin.lastCases (Fin.last 41) (fun i : Fin 40 => i.castSucc.castSucc)

private def support : Formula 41 :=
  ForcingFilteredSupport.supported (fun i => (forcingRho i).castSucc) 39 34 35 (Fin.last 40)

def eligible : Formula 41 :=
  (Relativization.domain ConstructibleSource.domain (Fin.last 40)).conj
    ((Relativization.formula ConstructibleSource.domain support).conj (.ex
      ((constructibleNameDomain.rename parentSlots).conj
        (entries (forcingRho 6).castSucc.castSucc (Fin.last 41) (Fin.last 40).castSucc))))

private theorem realizes {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
    (v : Fin 41 → M.Carrier .set) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v eligible →
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem v constructibleNameDomain := by
  rintro ⟨inside, supportL, original, parent, selected⟩
  let params := fun i : Fin 40 => v i.castSucc
  let env : Fin 42 → M.Carrier .set := Fin.lastCases original v
  have names : (fun i => env (parentSlots i)) = Fin.lastCases original params := by
    funext i
    induction i using Fin.lastCases <;> simp only [parentSlots, env, params, Fin.lastCases_castSucc, Fin.lastCases_last]
  have qualified := (DefinableMinimaChoice.realize_rename (Project.FirstOrderSemantics.reduct M).mem
    constructibleNameDomain parentSlots env).mp parent
  rw [names] at qualified
  have ground := ForcingTargetTheory.constructible_name_l_slots hM _ qualified
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at ground
  let L := ConstructibleSource.model hM
  let ps : Fin 40 → L.Carrier .set := fun i => ⟨params i, ground.1 i⟩
  let σ : L.Carrier .set := ⟨original, ground.2⟩
  let τ : L.Carrier .set := ⟨v (Fin.last 40), (ConstructibleSource.domain_at hM v (Fin.last 40)).mp inside⟩
  have insideAll (i : Fin 41) : InnerModel.L_d (M := Project.FirstOrderSemantics.reduct M) (v i) :=
    Fin.lastCases τ.property (fun a => (ps a).property) i
  let values (i : Fin 41) : L.Carrier .set := ⟨v i, insideAll i⟩
  have supportRel := ConstructibleSource.relative_realize hM support values
  have ambient := (entries_semantics (M := M) env _ _ _).mp selected
  obtain ⟨b, slots, core⟩ := ForcingTargetTheory.constructible_name_core hM _ qualified
  have align : b = ps := by
    funext i
    apply Subtype.ext
    simpa only [Fin.lastCases_castSucc, ps, params] using slots i
  rw [align] at core
  obtain ⟨_, _, _, presentation, carrier, filter, omega, mu, _⟩ := core
  have normal := ForcingNormalFilter.is_normal (ConstructibleSource.model_zf hM) omega mu carrier filter
  obtain ⟨group, subgroup, inFilter, stable⟩ := ForcingFilteredSupport.common_support
    (ConstructibleSource.model_zf hM) values (fun i => (forcingRho i).castSucc) 27 14 3 39 34 35
    (Fin.last 40) omega presentation carrier normal (supportRel.mp supportL)
  have parentHS := (ForcingTargetTheory.constructible_name_retarget hM ps σ σ qualified).mp qualified
  let P := ps (forcingRho 6)
  have kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp hM)
  have family (z : L.Carrier .set) (hz : (Project.FirstOrderSemantics.reduct L).mem z τ) :
      ∃ child p, PureKuratowski.Code L z child p ∧ (Project.FirstOrderSemantics.reduct L).mem p P ∧
        ∃ c, PureKuratowski.PairMember L child c σ := by
    obtain ⟨x, p, pair, hp, old, z₀, oldPair, hz₀⟩ := ambient z.val hz
    let oldEntry : L.Carrier .set := ⟨z₀, InnerModel.l_transitive_l kp σ.property hz₀⟩
    obtain ⟨child, c, inL, _, _⟩ := ForcingNames.edges (ForcingHS.isName parentHS) oldEntry hz₀
    have coords := PureKuratowski.code_injective oldPair ((InnerModel.l_kpair_iff_l kp oldEntry child c).mp inL)
    let condition : L.Carrier .set := ⟨p, InnerModel.l_transitive_l kp P.property hp⟩
    have actual : PureKuratowski.Code M z.val child.val condition.val := coords.1 ▸ pair
    exact ⟨child, condition, (InnerModel.l_kpair_iff_l kp z child condition).mpr actual, hp, c, oldEntry, inL, hz₀⟩
  have name := ForcingNames.intro_name (ConstructibleSource.model_zf hM) (ps (forcingRho 6)) τ (by
    intro z hz
    obtain ⟨child, p, pair, condition, oldCond, oldEdge⟩ := family z hz
    exact ⟨child, p, pair, condition, ForcingHS.isName (ForcingHS.child parentHS oldEdge)⟩)
  have hs := ForcingFilteredSupport.hereditary (ConstructibleSource.model_zf hM) (fun i => ps (forcingRho i))
    presentation carrier normal (H := group) subgroup inFilter stable name (by
      rintro child condition ⟨z, code, hz⟩
      obtain ⟨x, p, pair, _, oldCond, edge⟩ := family z hz
      obtain ⟨rfl, rfl⟩ := PureKuratowski.code_injective code pair
      exact ForcingHS.child parentHS edge)
  have target := (ForcingTargetTheory.constructible_name_retarget hM ps σ τ qualified).mpr hs
  have finalEnv : Fin.lastCases τ.val (fun i => (ps i).val) = v := by
    funext i
    induction i using Fin.lastCases <;> simp only [τ, ps, params, Fin.lastCases_last, Fin.lastCases_castSucc]
  rw [← finalEnv]
  exact target

private theorem native_imp {k : Nat} (left right : Formula (k+1))
    (valid : ∀ (N : FirstOrder.Structure.{0,0,0,0} ℒ), FirstOrder.Theory.Models N nativeZF →
      ∀ v : Fin (k+1) → N.Carrier .set, Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v left →
        Formula.Realize (Project.FirstOrderSemantics.reduct N).mem v right) :
    FirstOrder.Derives nativeZF [] (.imp (ForcingExistDomainSource.source left) (ForcingExistDomainSource.source right)) :=
  ForcingSeparationConstructible.source_from_realization (left.imp right) valid

theorem native :
    FirstOrder.Derives nativeZF [] (.imp (ForcingExistDomainSource.source eligible)
      (ForcingExistDomainSource.source constructibleNameDomain)) :=
  native_imp eligible constructibleNameDomain (fun _ hM v => realizes hM v)

section Queries
open Internal SourceAlgebra SourceLogic OmegaSyntax
open Source (Context Derives)
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)

def AtName {m} (Γ : Source.Context m) (w z f j b S name G : Fin m) :=
  ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (K whole graph args nil bare Q : Fin l),
    ZFContext.Evidence Δ → (∀ {F}, Source.Derives Γ F → Source.Derives Δ (F.rename r)) →
    Source.Derives Δ (ForcingExistDomainImages.data 40 (r w) (r f) (r j) (r z) (r b) (r S) K (r name) whole graph args) →
    Source.Derives Δ (PureQuotationSyntax.formula (ForcingExistDomainSource.source eligible) (r w) bare) →
    Source.Derives Δ (substituted (r w) nil args (r z) (r j) (r z) (r b) bare Q) →
    Source.Derives Δ (implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Q)

/-- Replay the name criterion on the exact 41-column substitution used by the parent. -/
theorem domain_at_name {m} {Γ : Source.Context m} {w z f j b S name G : Fin m}
    (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (hj : Source.Derives Γ (SyntaxNumeralSyntax.numeral 41 j)) (guard : Source.Derives Γ (formulaCode w G z b))
    (qualified : AtName Γ w z f j b S name G) : ForcingCollectionGround.DomainAtName Γ w z f j b S name G := by
  intro l Δ r K whole graph args nil bare Q zf move data target targetQ
  let left := ForcingExistDomainSource.source eligible
  let right := ForcingExistDomainSource.source constructibleNameDomain
  let out := implication (OriginalAxiomCodeTest.test false) (r w) (r z) (r b) (r G) Q
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree left)
    (r w) (of_eq (omega_rename _ r) (move hw)) out ?_
  intro k Θ s v zf₁ lift quotes
  let e := s ∘ r
  have pass {F : Formula m} (pr : Source.Derives Γ F) := of_eq (rename_comp F r s) (lift (move pr))
  have code : Source.Derives Θ (PureQuotationSyntax.formula left (e w) (v 0)) := quotes 0
  have size : (Project.fo_bound_context 41).length = 41 := List.length_replicate
  have typed := PureQuotationFormulaTyping.formula_type zf₁ left (e w) (e z) (e j) (v 0)
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (size.symm ▸ of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)) code
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₁ (e w) (s nil) (s args) (e z) (e j)
    (e z) (e b) (v 0) (s bare) (s Q) (of_eq (omega_rename _ e) (pass hw)) typed
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ s) (lift targetQ)) (out.rename s) ?_
  intro h Ξ t sourceResult zf₂ keep sourceQ
  let u := t ∘ e
  let st := t ∘ s
  have fromΓ {F : Formula m} (pr : Source.Derives Γ F) := of_eq (rename_comp F e t) (keep (pass pr))
  have fromΔ {F : Formula l} (pr : Source.Derives Δ F) := of_eq (rename_comp F s t) (keep (lift pr))
  have quoted := of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (keep code)
  have actual := qualified u (st K) (st whole) (st graph) (st args) (st nil) (t (v 0)) sourceResult zf₂ fromΓ
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ st) (fromΔ data)) quoted sourceQ
  apply of_eq (rename_comp out s t).symm
  apply of_eq (implication_rename _ _ _ _ _ _ st).symm
  exact ForcingTargetTheory.selected_at_queries left right native zf₂
    (u w) (u z) (u j) (u b) (st nil) (st args) (u G) sourceResult (st Q) (t (v 0)) (st bare)
    (of_eq (omega_rename _ u) (fromΓ hw)) (of_eq (empty_rename _ u) (fromΓ hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ u) (fromΓ hj)) (of_eq (formulaCode_rename _ _ _ _ u) (fromΓ guard))
    quoted (of_eq (PureQuotationSyntax.formula_rename _ _ _ st) (fromΔ target))
    sourceQ (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ st) (fromΔ targetQ)) actual

end Queries
end PPAC.Migration.ForcingFilteredDomain

