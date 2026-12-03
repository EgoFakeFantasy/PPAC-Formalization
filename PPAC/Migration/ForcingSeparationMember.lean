import PPAC.Migration.ForcingSeparationConstructible
import PPAC.Migration.ForcingCollectionGround

/-! The atomic membership clause in OpenAI's `mem_separate`, on the actual
operand and parameter tables of the internal forcing compiler. -/
namespace PPAC.Migration.ForcingSeparationMember
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Source (Formula)
open ForcingAtomicMonoImages (atomicFlatRename)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 16384

private def clause {k : Nat} (R : Formula (k+2)) : Formula (k+4) :=
  let P := (Fin.last k).castSucc.castSucc.castSucc
  let p := (Fin.last (k+1)).castSucc.castSucc
  (Formula.mem p P).conj (ForcingAtomicRelations.memClause R (fun i => i.castSucc.castSucc.castSucc.castSucc)
    P (Fin.last (k+2)).castSucc (Fin.last (k+3)) p)

def clauseQuote {k : Nat} (R : Formula (k+2)) :=
  ForcingExistDomainSource.source ((clause R).rename (atomicFlatRename k))

private def witnessBody {k : Nat} (R : Formula (k+2)) : Formula (k+7) :=
  let up := fun i : Fin (k+4) => i.castSucc.castSucc.castSucc
  let params := fun i : Fin k => up i.castSucc.castSucc.castSucc.castSucc
  let P := up (Fin.last k).castSucc.castSucc.castSucc
  let p := up (Fin.last (k+1)).castSucc.castSucc
  let x := up (Fin.last (k+2)).castSucc
  let y := up (Fin.last (k+3))
  let s := (Fin.last (k+4)).castSucc.castSucc
  let nu := (Fin.last (k+5)).castSucc
  let r := Fin.last (k+6)
  (Formula.mem s P).conj
    ((ReplacementPredicates.rel R params s p).conj
      ((Formula.mem r P).conj
        ((Source.SetLanguage.edge y nu r).conj
          ((ReplacementPredicates.rel R params s r).conj
            (ForcingAtomicRelations.forces true R params P x nu s)))))

private def witness {k : Nat} (R : Formula (k+2)) : Formula (k+4) :=
  .ex (.ex (.ex (witnessBody R)))

private def diagonal {k : Nat} (R : Formula (k+2)) : Formula (k+4) :=
  let p := (Fin.last (k+1)).castSucc.castSucc
  ReplacementPredicates.rel R (fun i => i.castSucc.castSucc.castSucc.castSucc) p p

private def flatPreorder {k : Nat} (R : Formula (k+2)) : Formula (k+4) :=
  (ForcingPreorderCode.source R).rename (fun i => i.addNat 2)

def witnessQuote {k : Nat} (R : Formula (k+2)) :=
  ForcingExistDomainSource.source ((witness R).rename (atomicFlatRename k))

def diagonalQuote {k : Nat} (R : Formula (k+2)) :=
  ForcingExistDomainSource.source ((diagonal R).rename (atomicFlatRename k))

theorem witness_native {k : Nat} (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF []
      (.imp (clauseQuote R) (.imp (diagonalQuote R) (witnessQuote R))) := by
  let rho := atomicFlatRename k
  apply ForcingSeparationConstructible.source_from_realization
    (((clause R).rename rho).imp (((diagonal R).rename rho).imp ((witness R).rename rho)))
  intro M hM v clauseAt diagonalAt
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ rho
  let P := (Fin.last k).castSucc.castSucc.castSucc
  let p := (Fin.last (k+1)).castSucc.castSucc
  let x := (Fin.last (k+2)).castSucc
  let y := Fin.last (k+3)
  have same := (DefinableMinimaChoice.realize_rename E (diagonal R) rho v).mp diagonalAt
  have atClause := (DefinableMinimaChoice.realize_rename E (clause R) rho v).mp clauseAt
  change E (u p) (u P) ∧
    Formula.Realize E u (ForcingAtomicRelations.memClause R
      (fun i => i.castSucc.castSucc.castSucc.castSucc) P x y p) at atClause
  have hRefl := (ForcingMapConditions.rel_semantics (M := M) u R _ p p).mp same
  have hMem := (ForcingAtomicRelations.memClause_semantics (M := M) u R _ P x y p).mp atClause.2
  apply (DefinableMinimaChoice.realize_rename E (witness R) rho v).mpr
  simp only [E, witness, witnessBody, Formula.Realize,
    ForcingMapConditions.rel_semantics (M := M), KuratowskiZF.source_edge (M := M),
    ForcingAtomicRelations.forces_semantics (M := M), Fin.lastCases_last, Fin.lastCases_castSucc]
  exact hMem (u p) atClause.1 hRefl

private theorem witness_from_preorder_native {k : Nat} (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF []
      (.imp (clauseQuote R) (.imp (ForcingExistDomainSource.source (flatPreorder R)) (witnessQuote R))) := by
  apply ForcingSeparationConstructible.source_from_realization
    (((clause R).rename (atomicFlatRename k)).imp ((flatPreorder R).imp ((witness R).rename (atomicFlatRename k))))
  intro M hM v atClause atPre
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ atomicFlatRename k
  let cols : Fin (k+2) → M.Carrier .set := fun i => v (i.addNat 2)
  have pre := (ForcingAtomicBasic.preorder_semantics (M := M) cols R _ _).mp
    ((DefinableMinimaChoice.realize_rename E (ForcingPreorderCode.source R) _ v).mp atPre)
  have member := (DefinableMinimaChoice.realize_rename E (clause R) _ v).mp atClause
  have same (i : Fin (k+2)) : u i.castSucc.castSucc = cols i :=
    congrArg v (ForcingAtomicMonoImages.atomicFlatRename_base i)
  let P := (Fin.last k).castSucc
  let p := Fin.last (k+1)
  have rawInside : E (u p.castSucc.castSucc) (u P.castSucc.castSucc) := member.1
  have inside : E (cols p) (cols P) := by
    rw [← same p, ← same P]
    exact rawInside
  have diagonalAt : Formula.Realize E u (diagonal R) := by
    apply (ForcingMapConditions.rel_semantics (M := M) u R _ _ _).mpr
    simpa only [same] using pre.1 (cols p) inside
  apply (DefinableMinimaChoice.realize_rename E (witness R) _ v).mpr
  let x := (Fin.last (k+2)).castSucc
  let y := Fin.last (k+3)
  have hm := (ForcingAtomicRelations.memClause_semantics (M := M) u R _ P.castSucc.castSucc x y p.castSucc.castSucc).mp member.2
  have hr := (ForcingMapConditions.rel_semantics (M := M) u R _ _ _).mp diagonalAt
  simp only [E, witness, witnessBody, Formula.Realize, ForcingMapConditions.rel_semantics (M := M),
    KuratowskiZF.source_edge (M := M), ForcingAtomicRelations.forces_semantics (M := M),
    Fin.lastCases_last, Fin.lastCases_castSucc]
  exact hm _ member.1 hr

private def atomQuote {k : Nat} (R : Formula (k+2)) :=
  ForcingExistDomainSource.source ((ForcingAtomicCode.sourceTemplate false R).rename (atomicFlatRename k))

private theorem native {k : Nat} (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF []
      (.conj (.imp (atomQuote R) (clauseQuote R)) (.imp (clauseQuote R) (atomQuote R))) := by
  let ρ := atomicFlatRename k
  apply ForcingSeparationConstructible.source_from_realization
    (((ForcingAtomicCode.sourceTemplate false R).rename ρ).iff ((clause R).rename ρ))
  intro M hM v
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ ρ
  let params := fun i : Fin k => u i.castSucc.castSucc.castSucc.castSucc
  let P := (Fin.last k).castSucc.castSucc.castSucc
  let p := (Fin.last (k+1)).castSucc.castSucc
  let x := (Fin.last (k+2)).castSucc
  let y := Fin.last (k+3)
  have left := (DefinableMinimaChoice.realize_rename E (ForcingAtomicCode.sourceTemplate false R) ρ v).trans
    (ForcingAtomicRelations.forces_semantics (M := M) u false R _ P x y p)
  have right := DefinableMinimaChoice.realize_rename E (clause R) ρ v
  have clauseAt : Formula.Realize E u (clause R) ↔ E (u p) (u P) ∧
      ForcingAtomicRelations.MemClause R params (u P) (u x) (u y) (u p) :=
    and_congr Iff.rfl (ForcingAtomicRelations.memClause_semantics (M := M) u R _ P x y p)
  have law := left.trans ((ForcingAtomicRelations.mem_iff hM R params (u P) (u x) (u y) (u p)).trans
    (right.trans clauseAt).symm)
  exact ⟨law.mp, law.mpr⟩


private def conditionInCarrier {k : Nat} : Formula (k+4) :=
  .mem (Fin.last (k+1)).castSucc.castSucc (Fin.last k).castSucc.castSucc.castSucc

private def rejectedChallenge {k : Nat} (R : Formula (k+2)) : Formula (k+5) :=
  match clause R with
  | .conj _ (.all (.imp carrier (.imp below witness))) =>
    carrier.conj (below.conj (((conditionInCarrier (k := k)).rename Fin.castSucc).conj (witness.imp .bot)))
  | _ => .bot

private def challengeRejection {k : Nat} (R : Formula (k+2)) :=
  (Formula.ex (rejectedChallenge R)).rename (atomicFlatRename k)

private def rejectedQuote {k : Nat} (R : Formula (k+2)) :=
  ForcingExistDomainSource.source (challengeRejection R)

def carrierQuote (k : Nat) :=
  ForcingExistDomainSource.source ((conditionInCarrier (k := k)).rename (atomicFlatRename k))


private def carrierOnBase (k : Nat) : Formula (k+2) :=
  .mem (Fin.last (k+1)) (Fin.last k).castSucc

private theorem carrierQuote_on_suffix (k : Nat) :
    carrierQuote k = ForcingExistDomainSource.source ((carrierOnBase k).rename (fun i => i.addNat 2)) := by
  unfold carrierQuote
  apply congrArg ForcingExistDomainSource.source
  change Formula.mem (atomicFlatRename k (Fin.last (k+1)).castSucc.castSucc)
    (atomicFlatRename k (Fin.last k).castSucc.castSucc.castSucc) =
    Formula.mem ((Fin.last (k+1)).addNat 2) ((Fin.last k).castSucc.addNat 2)
  rw [ForcingAtomicMonoImages.atomicFlatRename_base, ForcingAtomicMonoImages.atomicFlatRename_base]

/-- Membership failure at a condition in P supplies one q in P below p
at which the original witness existential fails. -/
private theorem rejected_native {k : Nat} (R : Formula (k+2)) :
    FirstOrder.Derives nativeZF [] (.imp (.imp (atomQuote R) .falsum)
      (.imp (carrierQuote k) (rejectedQuote R))) := by
  let ρ := atomicFlatRename k
  let atom := (ForcingAtomicCode.sourceTemplate false R).rename ρ
  apply ForcingSeparationConstructible.source_from_realization
    ((atom.imp .bot).imp (((conditionInCarrier (k := k)).rename ρ).imp (challengeRejection R)))
  intro M hM v rejected hp
  let E := (Project.FirstOrderSemantics.reduct M).mem
  let u := v ∘ ρ
  let P := (Fin.last k).castSucc.castSucc.castSucc
  let p := (Fin.last (k+1)).castSucc.castSucc
  let x := (Fin.last (k+2)).castSucc
  let y := Fin.last (k+3)
  let params : Fin k → M.Carrier .set := fun i => u i.castSucc.castSucc.castSucc.castSucc
  have inP : E (u p) (u P) := (DefinableMinimaChoice.realize_rename E conditionInCarrier ρ v).mp hp
  have noMember : ¬ ForcingAtomicRelations.MemClause R params (u P) (u x) (u y) (u p) := by
    intro hc
    apply rejected
    apply (DefinableMinimaChoice.realize_rename E (ForcingAtomicCode.sourceTemplate false R) ρ v).mpr
    apply (ForcingAtomicRelations.forces_semantics (M := M) u false R _ P x y p).mpr
    exact (ForcingAtomicRelations.mem_iff hM R params (u P) (u x) (u y) (u p)).mpr ⟨inP, hc⟩
  apply (DefinableMinimaChoice.realize_rename E (Formula.ex (rejectedChallenge R)) ρ v).mpr
  simp only [E, rejectedChallenge, clause, ForcingAtomicRelations.memClause, Formula.Realize,
    ForcingMapConditions.rel_semantics (M := M), KuratowskiZF.source_edge (M := M),
    ForcingAtomicRelations.forces_semantics (M := M), conditionInCarrier, Source.Formula.rename,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  apply Classical.byContradiction
  intro failure
  apply noMember
  intro q hq below
  apply Classical.byContradiction
  intro witness
  exact failure ⟨q, hq, below, inP, witness⟩

open Internal SourceAlgebra SourceLogic OmegaSyntax
open Source (Context Derives)
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
open InternalProofBackground (implication implication_rename)

private abbrev test := OriginalAxiomCodeTest.test false

/-- The same two evaluated sentences remain interchangeable under the current
proof guard after further witness openings. -/
def ClauseLaw {m} (Γ : Context m) (w z b G F Q : Fin m) : Prop :=
  ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
    (Derives Δ (implication test (r w) (r z) (r b) (r G) (r F)) ↔
     Derives Δ (implication test (r w) (r z) (r b) (r G) (r Q)))

theorem ClauseLaw.map {m l} {Γ : Context m} {Δ : Context l} {w z b G F Q : Fin m}
    (law : ClauseLaw Γ w z b G F Q) (r : Fin m → Fin l)
    (carry : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    ClauseLaw Δ (r w) (r z) (r b) (r G) (r F) (r Q) :=
  fun s zf move => law (s ∘ r) zf (fun pr => of_eq (rename_comp _ r s) (move (carry pr)))

/-- Construct and execute the membership-clause quotation on the exact flat
table already read by the atomic program. Both directions preserve the guard. -/
theorem with_clause {k m : Nat} {Γ : Source.Context m} (zf : ZFContext.Evidence Γ) (R : Formula (k+2))
    {w z b B L width N F G : Fin m} (hw : Source.Derives Γ (omega w)) (hz : Source.Derives Γ (empty z))
    (size : Source.Derives Γ (SyntaxNumeralSyntax.numeral (k+4) width))
    (guard : Source.Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (atom : Source.Derives Γ (PureQuotationSyntax.formula (atomQuote R) w N))
    (query : Source.Derives Γ (substituted w B L z width z b N F)) (out : Formula m)
    (use : ∀ {l} {Δ : Source.Context l} (r : Fin m → Fin l) (raw Q : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Source.Derives Γ J → Source.Derives Δ (J.rename r)) →
      Source.Derives Δ (PureQuotationSyntax.formula (clauseQuote R) (r w) raw) →
      Source.Derives Δ (substituted (r w) (r B) (r L) (r z) (r width) (r z) (r b) raw Q) →
      ClauseLaw Δ (r w) (r z) (r b) (r G) (r F) Q → Source.Derives Δ (out.rename r)) :
    Source.Derives Γ out := by
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree (clauseQuote R))
    w hw out ?_
  intro l Δ r v zf₁ move quotes
  have bare : Source.Derives Δ (PureQuotationSyntax.formula (clauseQuote R) (r w) (v 0)) := quotes 0
  have len : (Project.fo_bound_context (k+4)).length = k+4 := List.length_replicate
  have typed := PureQuotationFormulaTyping.formula_type zf₁ (clauseQuote R) (r w) (r z) (r width) (v 0)
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (len.symm ▸ of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move size)) bare
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₁ (r w) (r B) (r L) (r z) (r width)
    (r z) (r b) (v 0) (r N) (r F) (of_eq (omega_rename _ r) (move hw)) typed
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)) (out.rename r) ?_
  intro h Θ s Q zf₂ step atQ
  let e := s ∘ r
  have carry {J : Formula m} (pr : Source.Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  have raw := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (step bare)
  apply of_eq (rename_comp out r s).symm
  apply use e (s (v 0)) Q zf₂ carry raw atQ
  intro n Ξ t zf₃ lift
  let g := t ∘ e
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (carry pr))
  have old := of_eq (PureQuotationSyntax.formula_rename _ _ _ g) (pass atom)
  have actual := of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (lift raw)
  have fromF := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ g) (pass query)
  have toQ := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift atQ)
  have om := of_eq (omega_rename _ g) (pass hw)
  have zero := of_eq (empty_rename _ g) (pass hz)
  have gt := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ g) (pass guard)
  have width_ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ g) (pass size)
  exact ⟨ForcingTargetTheory.selected_at_queries _ _ (FirstOrder.Derives.conj_elim_left (native R)) zf₃
      _ _ _ _ _ _ _ _ _ _ _ om zero width_ gt old actual fromF toQ,
    ForcingTargetTheory.selected_at_queries _ _ (FirstOrder.Derives.conj_elim_right (native R)) zf₃
      _ _ _ _ _ _ _ _ _ _ _ om zero width_ gt actual old toQ fromF⟩

/-- Normalize the actual atomic compiler row; the condition, both operands
and the 40 forcing parameters are read from its mixed substitution. -/
theorem with_compiled_member {k m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula (k+2))
    {w a f z b D S x y C F B G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (nil : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b B))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (program : Derives Γ (ForcingAtomicCode.compiled false R w a x y C))
    (hx : Derives Γ (SyntaxTermSyntax.term w a z x)) (hy : Derives Γ (SyntaxTermSyntax.term w a z y))
    (atF : Derives Γ (substituted w D S a f z b C F)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (row : Fin 5 → Fin l) (width L atom raw Q : Fin l),
      ZFContext.Evidence Δ → (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (ForcingAtomicMono.directData false R (r w) (r a) (r f) (r z) (r b) (r D) (r S) (r x) (r y) (r F) row) →
      Derives Δ (SyntaxNumeralSyntax.numeral (k+4) width) →
      ForcingAtomicMonoImages.AtomicSuffix Δ k (r w) (r S) L → ForcingAtomicMonoImages.AtomicOperands Δ (r w) (row 4) L →
      Derives Δ (PureQuotationSyntax.formula (atomQuote R) (r w) atom) →
      Derives Δ (substituted (r w) (r B) L (r z) width (r z) (r b) atom (r F)) →
      Derives Δ (PureQuotationSyntax.formula (clauseQuote R) (r w) raw) →
      Derives Δ (substituted (r w) (r B) L (r z) width (r z) (r b) raw Q) →
      ClauseLaw Δ (r w) (r z) (r b) (r G) (r F) Q →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have direct := ForcingAtomicMono.direct_from_compiled zf false R _ _ _ _ _ _ _ _ _ _ _ hw hz hf program hx hy atF
  refine NativeProofQuotation.eliminate_objects zf 5 (fun r row => ForcingAtomicMono.directData false R (r w) (r a)
    (r f) (r z) (r b) (r D) (r S) (r x) (r y) (r F) row) direct out ?_
  intro l Δ r row zf₁ move entry
  refine ForcingAtomicMonoImages.with_flat_atomic_query zf₁ false R (r w) (r a) (r f) (r z) (r b) (r D) (r S)
    (r x) (r y) (r F) (r B) row (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move nil)) entry (out.rename r) ?_
  intro n Θ s width L N zf₂ step size tables suffix operands atom query
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine with_clause zf₂ R (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz)) size
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass guard)) atom query (out.rename e) ?_
  intro h Ξ t raw Q zf₃ lift quoted clauseAt law
  let g := t ∘ e
  let ts := t ∘ s
  have carry {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
  have send {J : Formula l} (pr : Derives Δ J) := of_eq (rename_comp J s t) (lift (step pr))
  apply of_eq (rename_comp out e t).symm
  exact use g (ts ∘ row) (t width) (t L) (t N) raw Q zf₃ carry
    (of_eq (ForcingAtomicMono.directData_rename _ _ _ _ _ _ _ _ _ _ _ _ row ts) (send entry))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ t) (lift size))
    (ForcingAtomicMonoImages.AtomicSuffix.map suffix t lift) (ForcingAtomicMonoImages.AtomicOperands.map operands t lift)
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (lift atom))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (lift query)) quoted clauseAt law

structure Read {k m : Nat} (Γ : Context m) (R : Formula (k+2)) (index : Nat)
    (w z b names free nil G F : Fin m) where
  i : Fin m
  element : Fin m
  container : Fin m
  pair : Fin m
  width : Fin m
  images : Fin m
  atom : Fin m
  raw : Fin m
  result : Fin m
  position : Derives Γ (SyntaxNumeralSyntax.numeral index i)
  first : Derives Γ (StructuralListFieldSyntax.field w names z element)
  selected : Derives Γ (StructuralListFieldSyntax.field w names i container)
  args : Derives Γ (SyntaxForestSyntax.forest 2 w (Source.SetLanguage.args2 container element) pair)
  size : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) width)
  suffix : ForcingAtomicMonoImages.AtomicSuffix Γ k w free images
  operands : ForcingAtomicMonoImages.AtomicOperands Γ w pair images
  atomQuoted : Derives Γ (PureQuotationSyntax.formula (atomQuote R) w atom)
  atomQuery : Derives Γ (substituted w nil images z width z b atom F)
  quoted : Derives Γ (PureQuotationSyntax.formula (clauseQuote R) w raw)
  query : Derives Γ (substituted w nil images z width z b raw result)
  law : ClauseLaw Γ w z b G F result

def Read.map {k m l index : Nat} {Γ : Context m} {Δ : Context l} {R : Formula (k+2)}
    {w z b names free nil G F : Fin m} (c : Read Γ R index w z b names free nil G F)
    (r : Fin m → Fin l) (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    Read Δ R index (r w) (r z) (r b) (r names) (r free) (r nil) (r G) (r F) :=
  ⟨r c.i, r c.element, r c.container, r c.pair, r c.width, r c.images, r c.atom, r c.raw, r c.result,
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move c.position),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move c.first),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move c.selected),
    of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (move c.args),
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move c.size),
    ForcingAtomicMonoImages.AtomicSuffix.map c.suffix r move, ForcingAtomicMonoImages.AtomicOperands.map c.operands r move,
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.atomQuoted),
    of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move c.atomQuery),
    of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.quoted), of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move c.query),
    ClauseLaw.map c.law r move⟩

/-- Keep the atomic query and its clause on the same tables under a
different typed guard. The original native equivalence gives both
directions under that guard. -/
def Read.at_guard {k m index} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G H F : Fin m}
    (c : Read Γ R index w z b names free nil G F)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w H z b)) :
    Read Γ R index w z b names free nil H F := by
  refine ⟨c.i, c.element, c.container, c.pair, c.width, c.images, c.atom, c.raw, c.result, c.position, c.first,
    c.selected, c.args, c.size, c.suffix, c.operands, c.atomQuoted, c.atomQuery, c.quoted, c.query, ?_⟩
  intro l Δ r zf move
  have wt := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have width := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move c.size)
  have typed := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard)
  have atom := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.atomQuoted)
  have clause := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.quoted)
  have atAtom := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move c.atomQuery)
  have atClause := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move c.query)
  exact ⟨ForcingTargetTheory.selected_at_queries _ _ (FirstOrder.Derives.conj_elim_left (native R)) zf
      _ _ _ _ _ _ _ _ _ _ _ wt zero width typed atom clause atAtom atClause,
    ForcingTargetTheory.selected_at_queries _ _ (FirstOrder.Derives.conj_elim_right (native R)) zf
      _ _ _ _ _ _ _ _ _ _ _ wt zero width typed clause atom atClause atAtom⟩

/-- The element at bound slot zero is the second operand of the actual
atomic forest, hence slot one in the flattened membership query. -/
theorem Read.element_route {k m index} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ (ForcingAtomicMonoImages.route 0 1 w names c.images) := by
  refine ForcingAtomicMonoImages.intro_route zf _ _ _ _ _ ?_
  intro l Δ r i j value zf₁ move zero one atName
  have wt := of_eq (omega_rename _ r) (move hw)
  let d := c.map r move
  have hzero := SyntaxNumerals.unique zf₁ 0 _ _ zero (of_eq (empty_rename _ r) (move hz))
  have atElement := StructuralListFieldSyntax.index_subst _ _ _ _ _ (eq_symm hzero) d.first
  have eq := StructuralListFieldValues.unique zf₁ _ _ _ _ _ wt
    (SyntaxNumerals.range zf₁ 0 _ _ wt zero) atElement atName
  have atPair : Derives Δ (StructuralListFieldSyntax.field (r w) d.pair j d.element) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf₁ 2 _ _ _ 1 _ _ wt d.args one)) (.eqRefl _)
  have field := ForcingAtomicMonoImages.use_route 1 1 _ _ _ _ _ _ (d.operands 1) one one atPair
  exact StructuralListFieldSyntax.output_subst _ _ _ _ _ eq field


-- The first flattened operand comes from the actual container slot.
theorem Read.container_route {k m index} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) :
    Derives Γ (ForcingAtomicMonoImages.route index 0 w names c.images) := by
  have atPair : Derives Γ (StructuralListFieldSyntax.field w c.pair z c.container) :=
    .impE (.conjR (SyntaxForestFieldValues.field_at zf 2 _ _ _ 0 _ _ hw c.args hz)) (.eqRefl _)
  have atFlat := ForcingAtomicMonoImages.use_route 0 0 _ _ _ _ _ _ (c.operands 0) hz hz atPair
  exact ForcingCollectionGround.route_known_fields zf hw c.position hz c.selected atFlat

private theorem apply_binary_tail {n m : Nat} {Γ : Context m} {w z b width nil images G inputRaw inputResult : Fin m}
    (inputTemplate premise resultTemplate : PureSyntaxQuotation.Fm [] (Project.fo_bound_context n))
    (certificate : FirstOrder.Derives nativeZF [] (.imp inputTemplate (.imp premise resultTemplate)))
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral n width))
    (quoted : Derives Γ (PureQuotationSyntax.formula inputTemplate w inputRaw))
    (query : Derives Γ (substituted w nil images z width z b inputRaw inputResult))
    (root : Derives Γ (implication test w z b G inputResult)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (d h D H : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (PureQuotationSyntax.formula premise (r w) d) →
      Derives Δ (PureQuotationSyntax.formula resultTemplate (r w) h) →
      Derives Δ (substituted (r w) (r nil) (r images) (r z) (r width) (r z) (r b) d D) →
      Derives Δ (substituted (r w) (r nil) (r images) (r z) (r width) (r z) (r b) h H) →
      (Derives Δ (implication test (r w) (r z) (r b) (r G) D) →
       Derives Δ (implication test (r w) (r z) (r b) (r G) H)) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let tail := FirstOrder.Formula.imp premise resultTemplate
  have typed := PureQuotationTypedFormulas.exists_typed zf tail w z width hw hz
    (of_eq (by rw [List.length_replicate]) size)
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v => PureQuotationTypedSyntax.formulaValue tail (r w) (r z)
    (r width) (v 0)) typed out ?_
  intro l Δ r v zf₁ move value
  have atClause := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)
  refine ForcingSeparationConstructible.with_query_on_same_tables zf₁ (r w) (r nil) (r images) (r z) (r width)
    (r z) (r b) (v 0) (r inputRaw) (r inputResult) (of_eq (omega_rename _ r) (move hw))
    (.conjR value) atClause (out.rename r) ?_
  intro n Θ s Q zf₂ step atQ
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  have impQuote := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (step (.conjL value))
  have om := of_eq (omega_rename _ e) (pass hw)
  have zt := of_eq (empty_rename _ e) (pass hz)
  have gt := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass guard)
  have positive := ForcingTargetTheory.selected_at_queries inputTemplate tail certificate zf₂
    _ _ _ _ _ _ _ _ _ _ _ om zt (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass size)) gt
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass quoted)) impQuote
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query)) atQ (of_eq (implication_rename _ _ _ _ _ _ e) (pass root))
  apply of_eq (rename_comp out r s).symm
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf₂ true premise resultTemplate
    _ _ _ _ _ _ _ _ _ om impQuote atQ (out.rename e) ?_
  intro h Ξ t d h_ D H zf₃ lift dQuote hQuote rows
  let g := t ∘ e
  have carry {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
  have atD := Derives.conjL (.conjR rows)
  have atH := Derives.conjR (.conjR rows)
  apply of_eq (rename_comp out e t).symm
  apply use g d h_ D H zf₃ carry dQuote hQuote atD atH
  intro self
  exact ForcingDensityGuards.apply_under_background zf₃ _ _ _ _ _ _ _ (of_eq (omega_rename _ g) (carry hw))
    (of_eq (empty_rename _ g) (carry hz)) (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ g) (carry guard))
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atD) (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atH)
    (.conjL rows) self (of_eq (implication_rename _ _ _ _ _ _ t) (lift positive))

/-- Specialize the density clause at its current condition. The diagonal
order query and the existential use the very same atomic operand table. -/
private theorem Read.at_witness_rule {k m index : Nat} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F : Fin m} (c : Read Γ R index w z b names free nil G F)
    (premise : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)))
    (certificate : FirstOrder.Derives nativeZF [] (.imp (clauseQuote R) (.imp premise (witnessQuote R))))
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (member : Derives Γ (implication test w z b G c.result)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (d h D H : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (PureQuotationSyntax.formula premise (r w) d) →
      Derives Δ (PureQuotationSyntax.formula (witnessQuote R) (r w) h) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) d D) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) h H) →
      (Derives Δ (implication test (r w) (r z) (r b) (r G) D) →
       Derives Δ (implication test (r w) (r z) (r b) (r G) H)) → Derives Δ (out.rename r)) :
    Derives Γ out :=
  apply_binary_tail (clauseQuote R) premise (witnessQuote R) certificate zf hw hz guard c.size c.quoted c.query member out use

theorem Read.at_diagonal {k m index : Nat} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (member : Derives Γ (implication test w z b G c.result)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (d h D H : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (diagonalQuote R) (r w) d) →
      Derives Δ (PureQuotationSyntax.formula (witnessQuote R) (r w) h) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) d D) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) h H) →
      (Derives Δ (implication test (r w) (r z) (r b) (r G) D) →
       Derives Δ (implication test (r w) (r z) (r b) (r G) H)) → Derives Δ (out.rename r)) :
    Derives Γ out :=
  c.at_witness_rule (diagonalQuote R) (witness_native R) zf hw hz guard member out use

/-- Route the existing preorder on the free table through the exact suffix
of this member read. Use reflexivity at its own condition and return the
actual three-witness query with no separate diagonal proof input. -/
theorem Read.with_witness_from_preorder {k m index : Nat} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F width : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) width)) (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (pre : ForcingCollectionGround.IndexQuery Γ (ForcingRelationSource.source (ForcingPreorderCode.source R))
      w z width b z nil free G)
    (member : Derives Γ (implication test w z b G c.result)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ForcingCollectionGround.IndexQuery Δ (witnessQuote R) (r w) (r z) (r c.width) (r b) (r z)
        (r nil) (r c.images) (r G) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine c.at_witness_rule (ForcingExistDomainSource.source (flatPreorder R)) (witness_from_preorder_native R)
    zf hw hz guard member out ?_
  intro l Δ r d h D H zf₁ move quoted body atD atH next
  have om := of_eq (omega_rename _ r) (move hw)
  let prior := pre.map r move
  have target := ForcingAtomicMonoImages.atomic_suffix_query zf₁ (ForcingPreorderCode.source R)
    _ _ _ _ _ _ _ _ _ _ _ om (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move size)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move c.size))
    (ForcingAtomicMonoImages.AtomicSuffix.map c.suffix r move) prior.quote quoted prior.query
    (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atD))
  have eqAt := SyntaxMixedFormulaOutputInduction.unique zf₁ _ _ _ _ _ _ _ _ _ _ om target atD
  exact use r zf₁ move ⟨h, H, body, atH, next
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ eqAt prior.positive)⟩


open ForcingCollectionGround (IndexQuery andSide allBody impSide)


private theorem with_atomic_denial {k m index} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F Bot : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (bot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (reject : Derives Γ (InternalProofCurry.result test w z b G F Bot)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw denied : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (.imp (atomQuote R) .falsum) (r w) raw) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) raw denied) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) denied) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let neg := FirstOrder.Formula.imp (atomQuote R) .falsum
  let len : (Project.fo_bound_context (k+4)).length = k+4 := List.length_replicate
  have built := PureQuotationTypedFormulas.exists_typed zf neg w z c.width hw hz (len.symm ▸ c.size)
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v =>
    PureQuotationTypedSyntax.formulaValue neg (r w) (r z) (r c.width) (v 0)) built out ?_
  intro l Δ r v zf₁ move code
  have om := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have qbot : Derives Δ (PureQuotationSyntax.formula
      (.falsum : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4))) (r w) (r Bot)) :=
    OriginalQuotationNodeFields.tree_of_constructor 0 [] (r w) (r Bot) Fin.elim0 (.eqRefl _)
      (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bot))
  have qa := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move c.atomQuoted)
  have atA := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move c.atomQuery)
  have node : Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) (r c.atom) (r Bot) (v 0)) :=
    OriginalQuotationNodeFields.tree_to_constructor zf₁ 7
      [PureSyntaxQuotation.formulaTree (atomQuote R), PureSyntaxQuotation.formulaTree
        (.falsum : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4)))] (r w) (v 0)
      (SyntaxAtomSyntax.two (r c.atom) (r Bot)) om (.conjI qa (.conjI qbot (.eqRefl _))) (.conjL code)
  have typing := PureQuotationFormulaTyping.formula_type zf₁
    (.falsum : PureSyntaxQuotation.Fm [] (Project.fo_bound_context (k+4))) (r w) (r z) (r c.width) (r Bot) om zero
    (len.symm ▸ of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move c.size)) qbot
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ atA)
  have atBot := SyntaxMixedFormulaNullary.intro_self zf₁ false (r w) (r nil) (r c.images) (r z) (r c.width)
    (r z) (r b) (r Bot) om (.conjI typing lists) (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bot))
  refine ForcingAtomicMonoImages.with_chain zf₁ (r w) (r z) (r c.width) (r b) (r nil) (r c.images) (r Bot)
    1 (fun _ => r c.atom) (fun _ => r F) (SyntaxAtomSyntax.two (v 0) (r Bot)) om
    (fun i => Fin.cases (.conjI (.conjR code) lists) (fun j => j.elim0) i)
    (fun i => Fin.cases node (fun j => j.elim0) i) (fun _ => atA) atBot (out.rename r) ?_
  intro k Θ s values zf₂ lift endBot nodes atNeg
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  have quot := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift (.conjL code))
  have constructed : Derives Θ (SyntaxLogicalSyntax.binaryCode 2 (e w) (e F) (e Bot) (values 0)) := by
    have step := nodes 0
    change Derives Θ (SyntaxLogicalSyntax.binaryCode 2 (e w) (e F) (values (Fin.last 1)) (values 0)) at step
    rw [endBot] at step
    exact step
  apply of_eq (rename_comp out r s).symm
  refine NativeProofQuotation.eliminate_objects zf₂ 1 (fun t v =>
    (SyntaxLogicalSyntax.binaryCode 2 (t (e w)) (t (e F)) (t (e Bot)) (v 0)).conj
      (implication test (t (e w)) (t (e z)) (t (e b)) (t (e G)) (v 0)))
    (of_eq (InternalProofCurry.result_rename _ _ _ _ _ _ _ e) (pass reject)) (out.rename e) ?_
  intro n Ξ t denied zf₃ step verified
  let g := t ∘ e
  have keep {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (step (pass pr))
  have same := SyntaxLogicalFields.binary_unique zf₃ 2 _ _ _ _ _ (of_eq (omega_rename _ g) (keep hw))
    (.conjL verified) (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ t) (step constructed))
  exact of_eq (rename_comp out e t).symm (use g (t (s (v 0))) (t (values 0)) zf₃ keep
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (step quot))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (step atNeg))
    (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ same (.conjR verified)))

/-- Replay the rejection of the actual compiled member. The quote and
substitution in the result use the same two operands and condition. -/
theorem Read.with_rejected_challenge {k m index} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F Bot : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (reject : Derives Γ (InternalProofCurry.result test w z b G F Bot)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (cv C : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (carrierQuote k) (r w) cv) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) cv C) →
      (Derives Δ (implication test (r w) (r z) (r b) (r G) C) →
        IndexQuery Δ (rejectedQuote R) (r w) (r z) (r c.width) (r b) (r z) (r nil) (r c.images) (r G)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_atomic_denial c zf hw hz bot reject out ?_
  intro l Δ r raw N zf₁ move quote actual negative
  refine apply_binary_tail (.imp (atomQuote R) .falsum) (carrierQuote k) (rejectedQuote R) (rejected_native R)
    zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move gt))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move c.size))
    quote actual negative (out.rename r) ?_
  intro k Θ s cv q C Q zf₂ lift quot body cp qp ready
  let e := s ∘ r
  exact of_eq (rename_comp out r s).symm
    (use e cv C zf₂ (fun pr => of_eq (rename_comp _ r s) (lift (move pr))) quot cp
      (fun carrier => ⟨q, Q, body, qp, ready carrier⟩))


/-- The two atomic reads use different operand prefixes. Their condition
and carrier come from the common free table, so their carrier queries have
the same output code. -/
theorem Read.carrier_from_other {k m i j : Nat} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F F' width cv C : Fin m}
    (c : Read Γ R i w z b names free nil G F) (other : Read Γ R j w z b names free nil G F')
    (source : IndexQuery Γ (carrierQuote k) w z c.width b z nil c.images G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) width))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z width z b nil free))
    (quote : Derives Γ (PureQuotationSyntax.formula (carrierQuote k) w cv))
    (actual : Derives Γ (substituted w nil other.images z other.width z b cv C)) :
    Derives Γ (implication test w z b G C) := by
  let out := implication test w z b G C
  let lit := ForcingRelationSource.source (carrierOnBase k)
  have sourceLen : (Project.fo_bound_context (k+2)).length = k+2 := List.length_replicate
  refine NativeProofQuotation.eliminate_objects zf 1 (fun r v =>
    PureQuotationTypedSyntax.formulaValue lit (r w) (r z) (r width) (v 0))
    (PureQuotationTypedFormulas.exists_typed zf lit w z width hw hz (sourceLen.symm ▸ size)) out ?_
  intro l Δ r v zf₁ move leaf
  have om := of_eq (omega_rename _ r) (move hw)
  have tbl := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move tables)
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s q =>
    substituted (s (r w)) (s (r nil)) (s (r free)) (s (r z)) (s (r width))
      (s (r z)) (s (r b)) (s (v 0)) (q 0))
    (SyntaxMixedFormulaOutputInduction.actual_exists zf₁ _ _ _ _ _ _ _ _ om (.conjI (.conjR leaf) tbl)) (out.rename r) ?_
  intro n Θ s value zf₂ lift base
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  have hω := of_eq (omega_rename _ e) (pass hw)
  have h0 := of_eq (empty_rename _ e) (pass hz)
  have hf := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass size)
  have raw := of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (lift (.conjL leaf))
  have route {ix} (read : Read Γ R ix w z b names free nil G F) := ForcingAtomicMonoImages.AtomicSuffix.map read.suffix e pass
  let old := source.map e pass
  let new := other.map e pass
  have qOld := ForcingAtomicMonoImages.atomic_suffix_query zf₂ (carrierOnBase k)
    _ _ _ _ _ _ _ _ _ _ _ hω h0 hf (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass c.size))
    (route c) raw (of_eq (congrArg (fun tmpl => PureQuotationSyntax.formula tmpl (e w) (e source.raw))
      (carrierQuote_on_suffix k)) old.quote) base
    (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ old.query))
  have actual' := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass actual)
  have qNew := ForcingAtomicMonoImages.atomic_suffix_query zf₂ (carrierOnBase k)
    _ _ _ _ _ _ _ _ _ _ _ hω h0 hf new.size new.suffix raw
    (of_eq (congrArg (fun tmpl => PureQuotationSyntax.formula tmpl (e w) (e cv)) (carrierQuote_on_suffix k))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass quote))) base
    (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ actual'))
  have eqOld := SyntaxMixedFormulaOutputInduction.unique zf₂ _ _ _ _ _ _ _ _ _ _ hω old.query qOld
  have eqNew := SyntaxMixedFormulaOutputInduction.unique zf₂ _ _ _ _ _ _ _ _ _ _ hω qNew actual'
  exact of_eq (rename_comp out r s).symm
    (of_eq (implication_rename _ _ _ _ _ _ e).symm
      (ForcingSeparationConstructible.implication_of_same_query _ _ _ _ _ _ (eq_trans eqOld eqNew) old.positive))

def strongerQuote {k} (R : Formula (k+2)) := andSide (clauseQuote R) true
def challengeCarrier {k} (R : Formula (k+2)) := impSide (allBody (strongerQuote R)) false
def challengeOrder {k} (R : Formula (k+2)) := impSide (impSide (allBody (strongerQuote R)) true) false
def challengeWitness {k} (R : Formula (k+2)) := impSide (impSide (allBody (strongerQuote R)) true) true


/-- Specialize the original density clause to the actual stronger-condition
term q. Both premises and the resulting existential use the same q-cell. -/
theorem with_challenge {k m} (R : Formula (k+2)) {Γ : Context m} {w z j b nil images G q : Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b)) (term : Derives Γ (SyntaxTermSyntax.term w z b q))
    (member : IndexQuery Γ (strongerQuote R) w z j b z nil images G) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (one table c cr o or_ x xr : Fin l),
      ZFContext.Evidence Δ → (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (OmegaSyntax.successor one (r z)) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r q) (r nil) table) →
      Derives Δ (PureQuotationSyntax.formula (challengeCarrier R) (r w) c) →
      Derives Δ (substituted (r w) table (r images) one (r j) (r z) (r b) c cr) →
      Derives Δ (PureQuotationSyntax.formula (challengeOrder R) (r w) o) →
      Derives Δ (substituted (r w) table (r images) one (r j) (r z) (r b) o or_) →
      (∀ {h} {Ξ : Context h} (t : Fin l → Fin h), ZFContext.Evidence Ξ →
       (∀ {J}, Derives Δ J → Derives Ξ (J.rename t)) →
       Derives Ξ (implication test (t (r w)) (t (r z)) (t (r b)) (t (r G)) (t cr)) →
       Derives Ξ (implication test (t (r w)) (t (r z)) (t (r b)) (t (r G)) (t or_)) →
       IndexQuery Ξ (challengeWitness R) (t (r w)) (t (r z)) (t (r j)) (t (r b)) (t one) (t table)
         (t (r images)) (t (r G))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine ForcingCollectionGround.with_orbit_clause (challengeCarrier R)
    (.imp (challengeOrder R) (challengeWitness R)) zf hw hz gt term member.quote member.query member.positive out ?_
  intro l Δ r zf₁ move atQ
  refine ForcingSeparationConstructible.with_quoted_binary_fields zf₁ true (challengeOrder R) (challengeWitness R)
    _ _ _ _ _ _ _ _ _ (of_eq (omega_rename _ r) (move hw)) atQ.right (.conjR (.conjR atQ.parts)) (out.rename r) ?_
  intro n Θ s o x or_ xr zf₂ lift order witness row
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  let opened := atQ.map s lift
  have hω := of_eq (omega_rename _ e) (pass hw)
  have h0 := of_eq (empty_rename _ e) (pass hz)
  have guard := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass gt)
  have oq := Derives.conjL (.conjR row)
  have xq := Derives.conjR (.conjR row)
  apply of_eq (rename_comp out r s).symm
  refine use e opened.next opened.table opened.rawA opened.ante o or_ x xr zf₂ pass opened.succ_ opened.cons
    opened.left (.conjL (.conjR opened.parts)) order oq ?_
  intro l Λ t zf₃ step valid below
  have wt := of_eq (omega_rename _ t) (step hω)
  have zt := of_eq (empty_rename _ t) (step h0)
  have gt := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ t) (step guard)
  have atO := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (step oq)
  have atX := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ t) (step xq)
  refine ⟨t x, t xr, of_eq (PureQuotationSyntax.formula_rename _ _ _ t) (step witness), atX, ?_⟩
  exact ForcingDensityGuards.apply_under_background zf₃ _ _ _ _ _ _ _ wt zt gt
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atO)
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ atX)
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ t) (step (.conjL row)))
    below ((opened.map t step).apply_at zf₃ wt zt gt valid)

open ForcingCollectionGround (QuotedWitness exBody)


private def rejectedBody {k} (R : Formula (k+2)) := exBody (rejectedQuote R)

abbrev rejectionClause {k} (R : Formula (k+2)) := rejectedBody R

def rejectedPriorCarrier (k : Nat) :=
  Syntax.formula (Syntax.lift (bound := []) (fun i : Fin (k+4) => .fvar (Project.fo_bound_variable i)))
    (((conditionInCarrier (k := k)).rename Fin.castSucc).rename (Formula.liftRen (atomicFlatRename k)))

structure RejectedEntry {k m} (R : Formula (k+2)) (Γ : Context m) (w z j b nil images raw Q G : Fin m) where
  opened : QuotedWitness (rejectedBody R) Γ w z j b z nil images raw Q G

/-- Preserve the carrier and order premises along with the rejected witness. -/
def RejectedEntry.clause_query {k m} {R : Formula (k+2)} {Γ : Context m} {w z j b nil images raw Q G : Fin m}
    (entry : RejectedEntry R Γ w z j b nil images raw Q G) :
    IndexQuery Γ (rejectedBody R) w z j entry.opened.scope entry.opened.next
      (entry.opened.outputs 7) (entry.opened.images 9) entry.opened.guard.localGuard :=
  let v := entry.opened
  let read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  ⟨v.matrix, v.outputs 8, v.quote, read.query, v.guard.propertyProof⟩

structure RejectionFields {k m} (R : Formula (k+2)) (Γ : Context m) (w z j b a T S G : Fin m) where
  carrier : IndexQuery Γ (challengeCarrier R) w z j b a T S G
  below : IndexQuery Γ (challengeOrder R) w z j b a T S G
  prior : IndexQuery Γ (rejectedPriorCarrier k) w z j b a T S G
  denied : IndexQuery Γ (.imp (challengeWitness R) .falsum) w z j b a T S G

def RejectionFields.map {k m l} {R : Formula (k+2)} {Γ : Context m} {Δ : Context l}
    {w z j b a T S G : Fin m} (row : RejectionFields R Γ w z j b a T S G) (r : Fin m → Fin l)
    (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    RejectionFields R Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) :=
  ⟨row.carrier.map r move, row.below.map r move, row.prior.map r move, row.denied.map r move⟩

/-- Read the two conditions' carrier premises, the order premise, and
the failed target witness on the given substitution of the rejected clause. -/
theorem with_rejection_fields {k m} {R : Formula (k+2)} {Γ : Context m}
    {w z j b a T S G : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (typed : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (row : IndexQuery Γ (rejectionClause R) w z j b a T S G) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      RejectionFields R Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r G) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  let actual : IndexQuery Γ (.conj (challengeCarrier R) (.conj (challengeOrder R)
      (.conj (rejectedPriorCarrier k) (.imp (challengeWitness R) .falsum)))) w z j b a T S G := row
  refine actual.split zf hw hz typed out ?_
  intro l Δ r zf₁ move carrier tail
  refine tail.split zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move typed)) (out.rename r) ?_
  intro n Θ s zf₂ step below last
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine last.split zf₂ (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass typed)) (out.rename e) ?_
  intro d Ξ t zf₃ lift prior denied
  have send {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J e t) (lift (pass pr))
  exact of_eq (rename_comp out e t).symm (use (t ∘ e) zf₃ send
    ⟨(carrier.map s step).map t lift, below.map t lift, prior, denied⟩)

theorem RejectedEntry.with_fields {k m} {R : Formula (k+2)} {Γ : Context m} {w z j b nil images raw Q G : Fin m}
    (entry : RejectedEntry R Γ w z j b nil images raw Q G) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r entry.opened.scope) (r entry.opened.term)) →
      IndexQuery Δ (challengeCarrier R) (r w) (r z) (r j) (r entry.opened.scope) (r entry.opened.next)
        (r (entry.opened.outputs 7)) (r (entry.opened.images 9)) (r entry.opened.guard.localGuard) →
      IndexQuery Δ (challengeOrder R) (r w) (r z) (r j) (r entry.opened.scope) (r entry.opened.next)
        (r (entry.opened.outputs 7)) (r (entry.opened.images 9)) (r entry.opened.guard.localGuard) →
      IndexQuery Δ (.imp (challengeWitness R) .falsum) (r w) (r z) (r j) (r entry.opened.scope) (r entry.opened.next)
        (r (entry.opened.outputs 7)) (r (entry.opened.images 9)) (r entry.opened.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let v := entry.opened
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL v.opened)))))))
  refine with_rejection_fields zf hw hz v.guard.typed entry.clause_query out ?_
  intro l Δ r zf₁ move fields
  exact use r zf₁ move (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move term))
    fields.carrier fields.below fields.denied


/-- The positive source clause specialized to the counterexample's actual
condition term, with both geometry queries in that same local guard. -/
structure SourceAtChallenge {k m} (R : Formula (k+2)) (Γ : Context m)
    (w z width b B nil args G q : Fin m) (opposite : Fin 10 → Fin m) where
  raised : Fin 10 → Fin m
  boundMap : raised 2 = opposite 2
  freeMap : raised 3 = opposite 3
  shifted : Derives Γ (ForcingWeakenedImages.data w z width z b B nil args raised)
  one : Fin m
  table : Fin m
  carrierCode : Fin m
  carrierResult : Fin m
  orderCode : Fin m
  orderResult : Fin m
  next : Derives Γ (OmegaSyntax.successor one z)
  cons : Derives Γ (StructuralListSyntax.consCode w q (raised 8) table)
  carrier : Derives Γ (PureQuotationSyntax.formula (challengeCarrier R) w carrierCode)
  atCarrier : Derives Γ (substituted w table (raised 9) one width z B carrierCode carrierResult)
  below : Derives Γ (PureQuotationSyntax.formula (challengeOrder R) w orderCode)
  atOrder : Derives Γ (substituted w table (raised 9) one width z B orderCode orderResult)
  witnesses : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
    (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
    Derives Δ (implication test (r w) (r z) (r B) (r G) (r carrierResult)) →
    Derives Δ (implication test (r w) (r z) (r B) (r G) (r orderResult)) →
    IndexQuery Δ (challengeWitness R) (r w) (r z) (r width) (r B) (r one) (r table) (r (raised 9)) (r G)

/-- The strengthened local guard comes from the actual negative opening.
Pass the positive universal through those maps and instantiate it at the
very term introduced by that opening. -/
theorem RejectedEntry.with_source_at_q {k m} {R : Formula (k+2)} {Γ : Context m}
    {w z j j' b nil images args raw Q G : Fin m}
    (entry : RejectedEntry R Γ w z j b nil images raw Q G)
    (source : IndexQuery Γ (strongerQuote R) w z j' b z nil args G)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      SourceAtChallenge R Δ (r w) (r z) (r j') (r b) (r entry.opened.scope) (r nil) (r args)
        (r entry.opened.guard.localGuard) (r entry.opened.term) (r ∘ entry.opened.images) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let v := entry.opened
  have runtime := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL v.opened)))))))
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf source.query source.positive
    (.conjL (.conjR v.opened)) v.guard hz
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ runtime.query) out ?_
  intro l Δ r lifted named zf₁ move bm fm shifted queried positive
  let current : IndexQuery Δ (strongerQuote R) (r w) (r z) (r j') (r v.scope) (r z)
      (lifted 8) (lifted 9) (r v.guard.localGuard) :=
    ⟨r source.raw, named, of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move source.quote), queried, positive⟩
  refine with_challenge R zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move v.guard.typed))
    (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move term)) current (out.rename r) ?_
  intro n Θ s one table c C d D _ _ zf₂ lift next cons carrier atCarrier order atOrder witness
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  exact of_eq (rename_comp out r s).symm (use e zf₂ pass
    ⟨s ∘ lifted, congrArg s bm, congrArg s fm,
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ _ s) (lift shifted),
      one, table, c, C, d, D, next, cons, carrier, atCarrier, order, atOrder, witness⟩)

/-- Introduce the actual counterexample q into the local guard before
contradicting the rejected existential. -/
theorem Read.refute_at_rejected_challenge {k m index} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F Bot : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (bot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (reject : Derives Γ (InternalProofCurry.result test w z b G F Bot))
    (atCarrier : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (v C : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (carrierQuote k) (r w) v) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) v C) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) C))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw Q : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ∀ v : RejectedEntry R Δ (r w) (r z) (r c.width) (r b) (r nil) (r c.images) raw Q (r G),
        Derives Δ (implication test (r w) (r z) v.opened.scope v.opened.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z b G Bot) := by
  refine c.with_rejected_challenge zf hw hz gt bot reject _ ?_
  intro l Δ r v C zf₁ move qv atV ready
  let row := ready (atCarrier r v C zf₁ move qv atV)
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine ForcingCollectionGround.with_quoted_witness (rejectedBody R) zf₁
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move gt))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bot)) row.quote row.query row.positive ?_
  intro n Θ s zf₂ lift selected
  exact use (s ∘ r) (s row.raw) (s row.result) zf₂
    (fun pr => of_eq (rename_comp _ r s) (lift (move pr))) ⟨selected⟩

/-- Keep the three actual binder openings over the supplied starting table. -/
structure EntryAt {bs fs : PureSyntaxQuotation.Ctx} {m}
    (body : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs)
    (Γ : Context m) (w z width b a table images raw Q G : Fin m) where
  stronger : QuotedWitness (.existsE .set (.existsE .set body)) Γ w z width b a table images raw Q G
  child : QuotedWitness (.existsE .set body) Γ w z width stronger.scope stronger.next
    (stronger.outputs 7) (stronger.images 9) stronger.matrix (stronger.outputs 8) stronger.guard.localGuard
  label : QuotedWitness body Γ w z width child.scope child.next
    (child.outputs 7) (child.images 9) child.matrix (child.outputs 8) child.guard.localGuard


def EntryAt.map {bs fs : PureSyntaxQuotation.Ctx} {m l}
    {body : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs}
    {Γ : Context m} {Δ : Context l} {w z j b a T S raw Q G : Fin m}
    (v : EntryAt body Γ w z j b a T S raw Q G) (r : Fin m → Fin l)
    (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    EntryAt body Δ (r w) (r z) (r j) (r b) (r a) (r T) (r S) (r raw) (r Q) (r G) :=
  ⟨v.stronger.map r move, v.child.map r move, v.label.map r move⟩

abbrev Entry {k m} (R : Formula (k+2)) (Γ : Context m) (w z width b nil images raw Q G : Fin m) :=
  EntryAt (exBody (exBody (exBody (witnessQuote R)))) Γ w z width b z nil images raw Q G

private abbrev challengeMatrix {k} (R : Formula (k+2)) := exBody (exBody (exBody (challengeWitness R)))

abbrev ChallengeEntry {k m} (R : Formula (k+2)) (Γ : Context m)
    (w z width b a table images raw Q G : Fin m) :=
  EntryAt (challengeMatrix R) Γ w z width b a table images raw Q G

open ForcingCollectionGround (IndexQuery andSide)

private def chain {bs fs : PureSyntaxQuotation.Ctx} : (n : Nat) →
    (Fin (n+1) → PureSyntaxQuotation.Fm bs fs) → PureSyntaxQuotation.Fm bs fs
  | 0, f => f 0
  | n+1, f => .conj (f 0) (chain n (fun i => f i.succ))

private theorem with_chain_fields {bs fs : PureSyntaxQuotation.Ctx} (n : Nat)
    (f : Fin (n+1) → PureSyntaxQuotation.Fm bs fs)
    {m} {Γ : Context m} {w z width b a T S G : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (all_ : IndexQuery Γ (chain n f) w z width b a T S G) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      (∀ i, IndexQuery Δ (f i) (r w) (r z) (r width) (r b) (r a) (r T) (r S) (r G)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  induction n generalizing m with
  | zero =>
    apply of_eq (Reverse.source_rename_id out)
    exact use id zf (fun pr => of_eq (Reverse.source_rename_id _).symm pr) (Fin.cases all_ (fun i => Fin.elim0 i))
  | succ n ih =>
    refine all_.split zf hw hz gt out ?_
    intro l Δ r zf₁ move head tail
    refine ih (fun i => f i.succ) zf₁ (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move gt)) tail (out.rename r) ?_
    intro k Θ s zf₂ lift facts
    apply of_eq (rename_comp out r s).symm
    exact use (s ∘ r) zf₂ (fun pr => of_eq (rename_comp _ r s) (lift (move pr))) (Fin.cases (head.map s lift) facts)

private def memberField {bs fs : PureSyntaxQuotation.Ctx} (all_ : PureSyntaxQuotation.Fm bs fs) :=
  let tail := andSide all_ true
  let tail₂ := andSide tail true
  let tail₃ := andSide tail₂ true
  let tail₄ := andSide tail₃ true
  let fields : Fin 6 → PureSyntaxQuotation.Fm _ _ := Fin.cases (andSide all_ false) (Fin.cases (andSide tail false)
    (Fin.cases (andSide tail₂ false) (Fin.cases (andSide tail₃ false)
      (Fin.cases (andSide tail₄ false) (fun _ => andSide tail₄ true)))))
  fields

/-- In source order: strengthening in P, below the challenged condition,
label in P, the literal edge, below the label, and forced equality. -/
def entryField {k} (R : Formula (k+2)) := memberField (exBody (exBody (exBody (witnessQuote R))))

private theorem with_member_fields {bs fs : PureSyntaxQuotation.Ctx} {m} {Γ : Context m}
    {body : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs} {w z j b a table images raw Q G : Fin m}
    (entry : EntryAt body Γ w z j b a table images raw Q G) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (out : Formula m)
    (shaped : body = chain 5 (memberField body))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      (∀ i, IndexQuery Δ (memberField body i) (r w) (r z) (r j) (r entry.label.scope) (r entry.label.next)
        (r (entry.label.outputs 7)) (r (entry.label.images 9)) (r entry.label.guard.localGuard)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  let v := entry.label
  have opened := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  exact with_chain_fields 5 (memberField body) zf hw hz v.guard.typed
    ⟨v.matrix, v.outputs 8, shaped ▸ v.quote, opened.query, v.guard.propertyProof⟩ out use

theorem Entry.with_fields {k m} {R : Formula (k+2)} {Γ : Context m} {w z j b nil images raw Q G : Fin m}
    (entry : Entry R Γ w z j b nil images raw Q G) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      (∀ i, IndexQuery Δ (entryField R i) (r w) (r z) (r j) (r entry.label.scope) (r entry.label.next)
        (r (entry.label.outputs 7)) (r (entry.label.images 9)) (r entry.label.guard.localGuard)) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  with_member_fields entry zf hw hz out rfl use


/-- These six fields are read from the original witness body at the
arbitrary challenge q, with q still bound underneath the three witnesses. -/
def challengeField {k} (R : Formula (k+2)) := memberField (challengeMatrix R)

set_option maxHeartbeats 1200000 in
private theorem challenge_shape {k} (R : Formula (k+2)) :
    challengeMatrix R = chain 5 (challengeField R) := by
  rfl

theorem ChallengeEntry.with_fields {k m} {R : Formula (k+2)} {Γ : Context m} {w z j b a table images raw Q G : Fin m}
    (entry : ChallengeEntry R Γ w z j b a table images raw Q G) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      (∀ i, IndexQuery Δ (challengeField R i) (r w) (r z) (r j) (r entry.label.scope) (r entry.label.next)
        (r (entry.label.outputs 7)) (r (entry.label.images 9)) (r entry.label.guard.localGuard)) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  with_member_fields (body := challengeMatrix R) entry zf hw hz out (challenge_shape R) use

/-- The actual terms in the opened source witness, all in the final scope. -/
structure ChallengeOperands {m} (Γ : Context m) (w z b T one two three : Fin m) where
  challenge : Fin m
  stronger : Fin m
  child : Fin m
  challengeAt : Derives Γ (StructuralListFieldSyntax.field w T three challenge)
  strongerAt : Derives Γ (StructuralListFieldSyntax.field w T two stronger)
  childAt : Derives Γ (StructuralListFieldSyntax.field w T one child)
  challengeType : Derives Γ (SyntaxTermSyntax.term w z b challenge)
  strongerType : Derives Γ (SyntaxTermSyntax.term w z b stronger)
  childType : Derives Γ (SyntaxTermSyntax.term w z b child)

def ChallengeOperands.map {m l} {Γ : Context m} {Δ : Context l} {w z b T one two three : Fin m}
    (v : ChallengeOperands Γ w z b T one two three) (r : Fin m → Fin l)
    (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    ChallengeOperands Δ (r w) (r z) (r b) (r T) (r one) (r two) (r three) :=
  ⟨r v.challenge, r v.stronger, r v.child,
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move v.challengeAt),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move v.strongerAt),
    of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ r) (move v.childAt),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move v.challengeType),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move v.strongerType),
    of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move v.childType)⟩

theorem ChallengeEntry.with_operands {k m} {R : Formula (k+2)} {Γ : Context m} {w z j b a T S raw Q G : Fin m}
    (entry : ChallengeEntry R Γ w z j b a T S raw Q G) (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (SyntaxNumeralSyntax.numeral 1 a)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ChallengeOperands Δ (r w) (r z) (r entry.label.scope) (r (entry.label.outputs 7))
        (r a) (r entry.stronger.next) (r entry.child.next) → Derives Δ (out.rename r)) : Derives Γ out := by
  let v := entry.label
  have h2 := SyntaxNumeralSyntax.intro_succ 1 _ _ ha entry.stronger.nextAt
  have h3 := SyntaxNumeralSyntax.intro_succ 2 _ _ h2 entry.child.nextAt
  have h4 := SyntaxNumeralSyntax.intro_succ 3 _ _ h3 v.nextAt
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v.opened
  have args := Derives.conjL (.conjR (SyntaxMixedFormulaOutput.input_of_substituted zf _ _ _ _ _ _ _ _ _ hw read.query))
  refine ForcingCollectionGround.with_typed_table_field zf hw args (SyntaxNumerals.less zf 3 4 (by decide) _ _ h3 h4) out ?_
  intro l Δ r challenge zf₁ move challengeAt challengeType
  have wt := of_eq (omega_rename _ r) (move hw)
  have tab := of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move args)
  refine ForcingCollectionGround.with_typed_table_field zf₁ wt tab
    (move (SyntaxNumerals.less zf 2 4 (by decide) _ _ h2 h4)) (out.rename r) ?_
  intro d Θ s stronger zf₂ step strongerAt strongerType
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  apply of_eq (rename_comp out r s).symm
  refine ForcingCollectionGround.with_typed_table_field zf₂ (of_eq (omega_rename _ e) (pass hw))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ e) (pass args))
    (pass (SyntaxNumerals.less zf 1 4 (by decide) _ _ ha h4)) (out.rename e) ?_
  intro d₁ Ξ t child zf₃ lift childAt childType
  let f := t ∘ e
  have carry {J : Formula l} (pr : Derives Δ J) := of_eq (rename_comp J s t) (lift (step pr))
  exact of_eq (rename_comp out e t).symm (use f zf₃ (fun pr => of_eq (rename_comp _ e t) (lift (pass pr)))
    ⟨t (s challenge), t stronger, child,
      of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ (t ∘ s)) (carry challengeAt),
      of_eq (StructuralListFieldSyntax.field_rename _ _ _ _ t) (lift strongerAt), childAt,
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ (t ∘ s)) (carry challengeType),
      of_eq (SyntaxTermSyntax.term_rename _ _ _ _ t) (lift strongerType), childType⟩)

/-- A proved substitution of the actual internal code. The source code
may have nonstandard size and need not come from a fixed quotation. -/
structure PositiveSubstitution {m} (Γ : Context m) (w z width b depth T S code G : Fin m) where
  result : Fin m
  query : Derives Γ (substituted w T S depth width z b code result)
  positive : Derives Γ (implication test w z b G result)

def PositiveSubstitution.map {m l} {Γ : Context m} {Δ : Context l} {w z width b depth T S code G : Fin m}
    (row : PositiveSubstitution Γ w z width b depth T S code G) (r : Fin m → Fin l)
    (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    PositiveSubstitution Δ (r w) (r z) (r width) (r b) (r depth) (r T) (r S) (r code) (r G) :=
  ⟨r row.result, of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move row.query),
    of_eq (implication_rename _ _ _ _ _ _ r) (move row.positive)⟩

abbrev PreorderAt {k m} (R : Formula (k+2)) (Γ : Context m) (w z width b T S G : Fin m) :=
  IndexQuery Γ (ForcingRelationSource.source (ForcingPreorderCode.source R)) w z width b z T S G

theorem with_positive_substitution_at_witness {bs fs : PureSyntaxQuotation.Ctx}
    {body : PureSyntaxQuotation.Fm (.set :: bs) fs}
    {m} {Γ : Context m} {w z j b a table args raw Q G width depth T S code : Fin m}
    (entry : QuotedWitness body Γ w z j b a table args raw Q G)
    (row : PositiveSubstitution Γ w z width b depth T S code G) (zf : ZFContext.Evidence Γ)
    (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (images : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      images 2 = r (entry.images 2) → images 3 = r (entry.images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r depth) (r width) (r z) (r b)
        (r entry.scope) (r T) (r S) images) →
      PositiveSubstitution Δ (r w) (r z) (r width) (r entry.scope) (r depth)
        (images 8) (images 9) (r code) (r entry.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ entry.opened
  refine ForcingCollectionFamilyOpening.with_raised_positive_query zf row.query row.positive
    (.conjL (.conjR entry.opened)) entry.guard hz
    (SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ read.query) out ?_
  intro l Δ r images result zf₁ move boundMap freeMap raised query root
  exact use r images zf₁ move boundMap freeMap raised ⟨result, query, root⟩

/-- Carry a query from q's guard through exactly the three source member
openings. Its final proof and the witness fields then share one guard. -/
theorem EntryAt.with_positive_substitution {bs fs : PureSyntaxQuotation.Ctx}
    {body : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs}
    {m} {Γ : Context m} {w z j b a table images raw Q G width depth T S code : Fin m}
    (entry : EntryAt body Γ w z j b a table images raw Q G)
    (row : PositiveSubstitution Γ w z width b depth T S code G) (zf : ZFContext.Evidence Γ)
    (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (T' S' : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      PositiveSubstitution Δ (r w) (r z) (r width) (r entry.label.scope) (r depth) T' S' (r code) (r entry.label.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_positive_substitution_at_witness entry.stronger row zf hz out ?_
  intro l Δ r _ zf₁ move _ _ _ atStronger
  refine with_positive_substitution_at_witness (entry.child.map r move) atStronger zf₁
    (of_eq (empty_rename _ r) (move hz)) (out.rename r) ?_
  intro n Θ s _ zf₂ lift _ _ _ atChild
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  apply of_eq (rename_comp out r s).symm
  refine with_positive_substitution_at_witness (entry.label.map e pass) atChild zf₂
    (of_eq (empty_rename _ e) (pass hz)) (out.rename e) ?_
  intro h Ξ t images zf₃ step _ _ _ atLabel
  exact of_eq (rename_comp out e t).symm (use (t ∘ e) (images 8) (images 9) zf₃
    (fun pr => of_eq (rename_comp _ e t) (step (pass pr))) atLabel)

/-- Keep the preorder on the exact condition table used by the moved matrix. -/
theorem with_preorder_substitution_at_witness {k} {R : Formula (k+2)}
    {bs fs : PureSyntaxQuotation.Ctx} {body : PureSyntaxQuotation.Fm (.set :: bs) fs}
    {m} {Γ : Context m} {w z j b a table args raw Q G width depth T S code base : Fin m}
    (entry : QuotedWitness body Γ w z j b a table args raw Q G)
    (row : PositiveSubstitution Γ w z width b depth T S code G)
    (preorder : PreorderAt R Γ w z width b base S G) (zf : ZFContext.Evidence Γ)
    (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (images : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      images 2 = r (entry.images 2) → images 3 = r (entry.images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r depth) (r width) (r z) (r b)
        (r entry.scope) (r T) (r S) images) →
      PositiveSubstitution Δ (r w) (r z) (r width) (r entry.scope) (r depth)
        (images 8) (images 9) (r code) (r entry.guard.localGuard) →
      ∀ emptyTable : Fin l, PreorderAt R Δ (r w) (r z) (r width) (r entry.scope)
        emptyTable (images 9) (r entry.guard.localGuard) → Derives Δ (out.rename r)) :
    Derives Γ out := by
  refine with_positive_substitution_at_witness entry row zf hz out ?_
  intro l Δ r images zf₁ move boundMap freeMap raised matrix
  let opened := entry.map r move
  let p := preorder.map r move
  have hw := Derives.conjL (.conjL raised)
  have zero := of_eq (empty_rename _ r) (move hz)
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened.opened
  have bodyType := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ read.query
  have extraType := SyntaxWeakenFreeOutput.target_type _ _ _ _ _ _ opened.guard.weakened
  have support := ForcingRelationGuardProof.project zf₁ test false _ _ _ _ _ _
    hw zero extraType bodyType opened.guard.typed opened.guard.joined
  refine ForcingCollectionFamilyOpening.with_raised_at_same_free zf₁ p.query p.positive
    raised opened.guard.weakened zero opened.guard.typed support (out.rename r) ?_
  intro n Θ s fields result _ zf₂ step _ query _ positive
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  exact of_eq (rename_comp out r s).symm (use e (s ∘ images) zf₂ pass
    (congrArg s boundMap) (congrArg s freeMap)
    (of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ images s) (step raised))
    (matrix.map s step) (fields 2)
    ⟨s p.raw, result, of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (step p.quote), query, positive⟩)

/-- The tested element and the filtered container have separate routes
from the real matrix name table to the rejected membership. -/
structure RejectionOperands {m} (Γ : Context m) (w names free : Fin m) where
  element : Derives Γ (ForcingAtomicMonoImages.route 0 1 w names free)
  filter : Derives Γ (ForcingAtomicMonoImages.route 1 0 w names free)

def RejectionOperands.map {m l} {Γ : Context m} {Δ : Context l} {w names free : Fin m}
    (operands : RejectionOperands Γ w names free) (r : Fin m → Fin l)
    (move : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) :
    RejectionOperands Δ (r w) (r names) (r free) :=
  ⟨of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move operands.element),
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move operands.filter)⟩

theorem RejectionOperands.raise {k m} {Γ : Context m} {w z b B a f n j T S D V one : Fin m}
    {matrix reject : Fin 10 → Fin m} (operands : RejectionOperands Γ w T V)
    (zf : ZFContext.Evidence Γ)
    (ground : Derives Γ (ForcingWeakenedImages.data w a f z b B T S matrix))
    (opened : Derives Γ (ForcingWeakenedImages.data w n j z b B D V reject))
    (boundMap : Derives Γ (.equal (matrix 2) (reject 2))) (freeMap : Derives Γ (.equal (matrix 3) (reject 3)))
    (width : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j))
    (zero : Derives Γ (empty z)) (atZero : Derives Γ (.mem z a))
    (atOne : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (oneIn : Derives Γ (.mem one a)) :
    RejectionOperands Γ w (matrix 8) (reject 9) :=
  ⟨ForcingCollectionGround.bound_operand_after_opening zf (⟨1, by omega⟩ : Fin (k+4)) ground opened
      boundMap freeMap width zero atZero operands.element,
    ForcingCollectionGround.bound_operand_after_opening zf (⟨0, by omega⟩ : Fin (k+4)) ground opened
      boundMap freeMap width atOne oneIn operands.filter⟩

/-- Keep the rejected query, the common challenge term and the original
condition parameters on the same substitutions while opening a witness. -/
structure AlignedRejection {k m} (R : Formula (k+2)) (Γ : Context m)
    (w z j b one sourceNames matrixNames matrixFree G : Fin m) (offset : Nat) where
  table : Fin m
  free : Fin m
  clause : IndexQuery Γ (rejectionClause R) w z j b one table free G
  boundRoute : Derives Γ (ForcingAtomicMonoImages.route 0 offset w table sourceNames)
  freeRoutes : ForcingAtomicMonoImages.AtomicSuffix Γ k w matrixFree free
  operands : RejectionOperands Γ w matrixNames free

def AlignedRejection.map {k m l} {R : Formula (k+2)} {Γ : Context m} {Δ : Context l}
    {w z j b one N T S G : Fin m} {offset : Nat}
    (view : AlignedRejection R Γ w z j b one N T S G offset) (r : Fin m → Fin l)
    (move : ∀ {J}, Derives Γ J → Derives Δ (J.rename r)) :
    AlignedRejection R Δ (r w) (r z) (r j) (r b) (r one) (r N) (r T) (r S) (r G) offset :=
  ⟨r view.table, r view.free, view.clause.map r move,
    of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ r) (move view.boundRoute),
    ForcingAtomicMonoImages.AtomicSuffix.map view.freeRoutes r move, view.operands.map r move⟩

set_option maxHeartbeats 1500000 in
private theorem with_routed_substitution_at_witness {k} {R : Formula (k+2)} {bs fs : PureSyntaxQuotation.Ctx}
    {body : PureSyntaxQuotation.Fm (.set :: bs) fs}
    {m} {Γ : Context m} {w z j j' b a table args raw Q G width depth T S code base one pos : Fin m}
    {offset containerSlot : Nat} {containerIndex : Fin m}
    (entry : QuotedWitness body Γ w z j b a table args raw Q G)
    (row : PositiveSubstitution Γ w z width b depth T S code G)
    (preorder : PreorderAt R Γ w z width b base S G)
    (rejection : AlignedRejection R Γ w z j' b one table T S G offset) (zf : ZFContext.Evidence Γ)
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) width))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j)) (hj' : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j'))
    (hOne : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (hPos : Derives Γ (SyntaxNumeralSyntax.numeral offset pos))
    (hSize : Derives Γ (SyntaxNumeralSyntax.numeral (offset+1) a))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ k w S args)
    (nameIndex : Derives Γ (.mem z depth))
    (filterIndex : Derives Γ (.mem one depth))
    (nameRoute : Derives Γ (ForcingAtomicMonoImages.route 0 1 w T args))
    (containerNum : Derives Γ (SyntaxNumeralSyntax.numeral containerSlot containerIndex))
    (containerIn : Derives Γ (.mem containerIndex depth))
    (containerRoute : Derives Γ (ForcingAtomicMonoImages.route containerSlot 0 w T args)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (shifted : Fin 10 → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      shifted 2 = r (entry.images 2) → shifted 3 = r (entry.images 3) →
      Derives Δ (ForcingWeakenedImages.data (r w) (r depth) (r width) (r z) (r b) (r entry.scope)
        (r T) (r S) shifted) →
      PositiveSubstitution Δ (r w) (r z) (r width) (r entry.scope) (r depth)
        (shifted 8) (shifted 9) (r code) (r entry.guard.localGuard) →
      ForcingAtomicMonoImages.AtomicSuffix Δ k (r w) (shifted 9) (r (entry.images 9)) →
      Derives Δ (ForcingAtomicMonoImages.route 0 1 (r w) (shifted 8) (r (entry.images 9))) →
      Derives Δ (ForcingAtomicMonoImages.route containerSlot 0 (r w) (shifted 8) (r (entry.images 9))) →
      (∀ emptyTable : Fin l, PreorderAt R Δ (r w) (r z) (r width) (r entry.scope)
        emptyTable (shifted 9) (r entry.guard.localGuard) →
      AlignedRejection R Δ (r w) (r z) (r j') (r entry.scope) (r one) (r (entry.outputs 7)) (shifted 8) (shifted 9)
        (r entry.guard.localGuard) (offset+1) → Derives Δ (out.rename r))) : Derives Γ out := by
  refine with_preorder_substitution_at_witness entry row preorder zf hz out ?_
  intro l Δ r shifted zf₁ move boundMap freeMap raised bodyRow emptyTable pre
  let opened := entry.map r move
  let previous := rejection.map r move
  refine with_positive_substitution_at_witness opened ⟨previous.clause.result, previous.clause.query,
    previous.clause.positive⟩ zf₁ (of_eq (empty_rename _ r) (move hz)) (out.rename r) ?_
  intro n Θ s rejectMap zf₂ step rejectBound rejectFree rejectMoved rejectRow
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  let opened' := entry.map e pass
  let bodyMap := s ∘ shifted
  let openingMap := e ∘ entry.images
  have moved := of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ shifted s) (step raised)
  have prior := Derives.conjL (.conjR opened'.opened)
  have bodyBound : bodyMap 2 = openingMap 2 := congrArg s boundMap
  have bodyFree : bodyMap 3 = openingMap 3 := congrArg s freeMap
  have db : rejectMap 2 = openingMap 2 := rejectBound
  have df : rejectMap 3 = openingMap 3 := rejectFree
  have hf₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf)
  have hj₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj)
  have hj₂ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj')
  have before := ForcingAtomicMonoImages.AtomicSuffix.map routes e pass
  have rejectBefore := ForcingAtomicMonoImages.AtomicSuffix.map rejection.freeRoutes e pass
  have zero := of_eq (empty_rename _ e) (pass hz)
  have hOne₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hOne)
  have hPos₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hPos)
  have hSize₁ := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hSize)
  have tail := ForcingCollectionGround.bound_route_after_opening (src := 0) (dst := offset)
    (i := e z) (k := e pos) zf₂ rejectMoved prior db.symm df.symm zero hPos₁ (SyntaxNumerals.less zf₂ 0 1 (by decide) _ _ zero hOne₁)
    (SyntaxNumerals.less zf₂ offset (offset+1) (Nat.lt_succ_self _) _ _ hPos₁ hSize₁)
    (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass rejection.boundRoute))
  have read := ForcingExistentialTransfer.read_opened false _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ opened'.opened
  have hw := Derives.conjL (.conjL prior)
  have term := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjL opened'.opened)))))))
  have bound := ForcingCollectionGround.target_route_after_cons zf₂ hw
    (SyntaxTerms.range zf₂ _ _ _ _ hw term) read.tailNatural hPos₁ read.prefixed tail
  let rejected := previous.map s step
  have aligned : AlignedRejection R Θ (e w) (e z) (e j') (e entry.scope) (e one)
      (e (entry.outputs 7)) (bodyMap 8) (bodyMap 9) (e entry.guard.localGuard) (offset+1) :=
    ⟨rejectMap 8, rejectMap 9, ⟨rejected.clause.raw, rejectRow.result, rejected.clause.quote, rejectRow.query, rejectRow.positive⟩,
      bound, fun i => ForcingCollectionGround.background_after_opening_at_maps zf₂ moved rejectMoved
        ((bodyBound.trans db.symm) ▸ Derives.eqRefl _) ((bodyFree.trans df.symm) ▸ Derives.eqRefl _) hf₁ hj₂ i
        ⟨i.val+2, Nat.add_lt_add_right i.isLt 2⟩ (rejectBefore i),
      rejected.operands.raise zf₂ moved rejectMoved ((bodyBound.trans db.symm) ▸ Derives.eqRefl _)
        ((bodyFree.trans df.symm) ▸ Derives.eqRefl _) hj₂ zero (pass nameIndex) hOne₁ (pass filterIndex)⟩
  have sameBound : Derives Θ (.equal (bodyMap 2) (openingMap 2)) := by rw [bodyBound]; exact .eqRefl _
  have sameFree : Derives Θ (.equal (bodyMap 3) (openingMap 3)) := by rw [bodyFree]; exact .eqRefl _
  have nameAtOpening : Derives Θ (ForcingAtomicMonoImages.route 0 1 (e w) (bodyMap 8) (openingMap 9)) :=
    ForcingCollectionGround.bound_operand_after_opening (u := 0) (index := e z)
      (w := e w) (z := e z) (b := e b) (B := e entry.scope) (a := e depth) (f := e width)
      (n := e a) (j := e j) (T := e T) (base := e S) (U := e table) (S := e args)
      (left := bodyMap) (right := openingMap) zf₂ (⟨1, by omega⟩ : Fin (k+4)) moved prior sameBound sameFree
      hj₁ zero (pass nameIndex) (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass nameRoute))
  have containerAtOpening : Derives Θ (ForcingAtomicMonoImages.route containerSlot 0 (e w) (bodyMap 8) (openingMap 9)) :=
    ForcingCollectionGround.bound_operand_after_opening
      (u := containerSlot) (index := e containerIndex) (left := bodyMap) (right := openingMap)
      zf₂ (0 : Fin (k+4)) moved prior sameBound sameFree hj₁
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass containerNum)) (pass containerIn)
      (of_eq (ForcingAtomicMonoImages.route_rename _ _ _ _ _ e) (pass containerRoute))
  exact of_eq (rename_comp out r s).symm (use e bodyMap zf₂ pass bodyBound bodyFree moved (bodyRow.map s step)
    (fun i => ForcingCollectionGround.background_after_opening_at_maps zf₂ moved prior
      sameBound sameFree hf₁ hj₁ i
      ⟨i.val+2, Nat.add_lt_add_right i.isLt 2⟩ (before i))
    nameAtOpening containerAtOpening (s emptyTable) (pre.map s step) aligned)

/-- Open the same three witnesses for the matrix, its preorder and the
rejected query, keeping the challenge in the last bound slot. -/
theorem EntryAt.with_routed_substitution {k} {R : Formula (k+2)} {bs fs : PureSyntaxQuotation.Ctx}
    {body : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs}
    {m} {Γ : Context m} {w z j j' b a table images raw Q G width depth T S code base one containerIndex : Fin m}
    {containerSlot : Nat}
    (entry : EntryAt body Γ w z j b a table images raw Q G)
    (row : PositiveSubstitution Γ w z width b depth T S code G)
    (preorder : PreorderAt R Γ w z width b base S G)
    (rejection : AlignedRejection R Γ w z j' b one table T S G 0) (zf : ZFContext.Evidence Γ)
    (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) width))
    (hj : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j)) (hj' : Derives Γ (SyntaxNumeralSyntax.numeral (k+4) j'))
    (hOne : Derives Γ (SyntaxNumeralSyntax.numeral 1 one)) (hStart : Derives Γ (SyntaxNumeralSyntax.numeral 1 a))
    (routes : ForcingAtomicMonoImages.AtomicSuffix Γ k w S images)
    (nameIndex : Derives Γ (.mem z depth))
    (filterIndex : Derives Γ (.mem one depth))
    (nameRoute : Derives Γ (ForcingAtomicMonoImages.route 0 1 w T images))
    (containerNum : Derives Γ (SyntaxNumeralSyntax.numeral containerSlot containerIndex))
    (containerIn : Derives Γ (.mem containerIndex depth))
    (containerRoute : Derives Γ (ForcingAtomicMonoImages.route containerSlot 0 w T images)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ∀ trace : ForcingCollectionGround.ProductTableTrace Δ (r w) (r z) (r width) (r b)
        (r entry.stronger.scope) (r entry.child.scope) (r entry.label.scope) (r depth) (r T) (r S)
        (r (entry.stronger.images 2)) (r (entry.stronger.images 3))
        (r (entry.child.images 2)) (r (entry.child.images 3)) (r (entry.label.images 2)) (r (entry.label.images 3)),
      PositiveSubstitution Δ (r w) (r z) (r width) (r entry.label.scope) (r depth)
        (trace.i 8) (trace.i 9) (r code) (r entry.label.guard.localGuard) →
      ForcingAtomicMonoImages.AtomicSuffix Δ k (r w) (trace.i 9) (r (entry.label.images 9)) →
      Derives Δ (ForcingAtomicMonoImages.route 0 1 (r w) (trace.i 8) (r (entry.label.images 9))) →
      Derives Δ (ForcingAtomicMonoImages.route containerSlot 0 (r w) (trace.i 8) (r (entry.label.images 9))) →
      (∀ emptyTable : Fin l, PreorderAt R Δ (r w) (r z) (r width) (r entry.label.scope)
        emptyTable (trace.i 9) (r entry.label.guard.localGuard) →
      AlignedRejection R Δ (r w) (r z) (r j') (r entry.label.scope) (r one) (r (entry.label.outputs 7)) (trace.i 8) (trace.i 9)
        (r entry.label.guard.localGuard) 3 → Derives Δ (out.rename r))) : Derives Γ out := by
  have hSecond := SyntaxNumeralSyntax.intro_succ 1 _ _ hStart entry.stronger.nextAt
  have hThird := SyntaxNumeralSyntax.intro_succ 2 _ _ hSecond entry.child.nextAt
  refine with_routed_substitution_at_witness entry.stronger row preorder rejection zf hz hf hj hj' hOne hz hStart routes nameIndex filterIndex nameRoute
    containerNum containerIn containerRoute out ?_
  intro l Δ r V zf₁ move vb vf vData atStronger firstRoutes firstName firstContainer _ preStronger rejected₁
  refine with_routed_substitution_at_witness (entry.child.map r move) atStronger preStronger rejected₁ zf₁
    (of_eq (empty_rename _ r) (move hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hj'))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hOne))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hStart))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hSecond)) firstRoutes (move nameIndex) (move filterIndex) firstName
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move containerNum))
    (move containerIn) firstContainer (out.rename r) ?_
  intro n Θ s Y zf₂ lift yb yf yData atChild nextRoutes nextName nextContainer _ preChild rejected₂
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  apply of_eq (rename_comp out r s).symm
  refine with_routed_substitution_at_witness (entry.label.map e pass) atChild preChild rejected₂ zf₂
    (of_eq (empty_rename _ e) (pass hz)) (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hf))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hj'))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hOne))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hSecond))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass hThird)) nextRoutes (pass nameIndex) (pass filterIndex) nextName
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ e) (pass containerNum))
    (pass containerIn) nextContainer (out.rename e) ?_
  intro h Ξ t I zf₃ step ib jf iData atLabel finalRoutes finalName finalContainer emptyTable finalPre rejected₃
  let f := t ∘ e
  let g := t ∘ s
  have send {F : Formula l} (pr : Derives Δ F) := of_eq (rename_comp F s t) (step (lift pr))
  exact of_eq (rename_comp out e t).symm (use f zf₃
    (fun pr => of_eq (rename_comp _ e t) (step (pass pr)))
    ⟨g ∘ V, t ∘ Y, I, congrArg g vb, congrArg g vf, congrArg t yb, congrArg t yf, ib, jf,
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ V g) (send vData),
      of_eq (ForcingWeakenedImages.data_rename _ _ _ _ _ _ _ _ Y t) (step yData), iData⟩
    atLabel finalRoutes finalName finalContainer emptyTable finalPre rejected₃)

theorem EntryAt.with_raised_query {bs fs bs' fs' : PureSyntaxQuotation.Ctx}
    {body : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs} {F : PureSyntaxQuotation.Fm bs' fs'}
    {m} {Γ : Context m} {w z j b a table images raw Q G width depth T S : Fin m}
    (entry : EntryAt body Γ w z j b a table images raw Q G)
    (row : IndexQuery Γ F w z width b depth T S G) (zf : ZFContext.Evidence Γ)
    (hz : Derives Γ (empty z)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (T' S' : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      IndexQuery Δ F (r w) (r z) (r width) (r entry.label.scope) (r depth) T' S' (r entry.label.guard.localGuard) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine entry.with_positive_substitution ⟨row.result, row.query, row.positive⟩ zf hz out ?_
  intro l Δ r D V zf₁ move raised
  exact use r D V zf₁ move
    ⟨r row.raw, raised.result, of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (move row.quote),
      raised.query, raised.positive⟩

private theorem refute_entries {bs fs : PureSyntaxQuotation.Ctx} {m} {Γ : Context m}
    (body : PureSyntaxQuotation.Fm (.set :: .set :: .set :: bs) fs)
    {w z j b a table images G Bot : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b)) (bot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (witness : IndexQuery Γ (.existsE .set (.existsE .set (.existsE .set body))) w z j b a table images G)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ∀ v : EntryAt body Δ (r w) (r z) (r j) (r b) (r a) (r table) (r images) (r witness.raw) (r witness.result) (r G),
        Derives Δ (implication test (r w) (r z) v.label.scope v.label.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z b G Bot) := by
  refine ForcingCollectionGround.with_quoted_witness (.existsE .set (.existsE .set body))
    zf hw hz gt bot witness.quote witness.query witness.positive ?_
  intro l Δ r zf₁ move strong
  refine QuotedWitness.refute_next (body := .existsE .set body) strong zf₁
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bot)) ?_
  intro k Θ s zf₂ lift child
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (lift (move pr))
  refine QuotedWitness.refute_next (body := body) child zf₂
    (of_eq (omega_rename _ e) (pass hw)) (of_eq (empty_rename _ e) (pass hz))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ e) (pass bot)) ?_
  intro n Ξ t zf₃ step label
  exact use (t ∘ e) zf₃ (fun pr => of_eq (rename_comp _ e t) (step (pass pr)))
    ⟨(strong.map s lift).map t step, child.map t step, label⟩

/-- Open all three witnesses after specializing the original member clause
at a challenge term and proving its carrier and order premises. -/
theorem refute_challenge {k m} {R : Formula (k+2)} {Γ : Context m}
    {w z j b a table images G Bot : Fin m} (zf : ZFContext.Evidence Γ)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (gt : Derives Γ (FormulaCodeSyntax.formulaCode w G z b)) (bot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (witness : IndexQuery Γ (challengeWitness R) w z j b a table images G)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ∀ v : ChallengeEntry R Δ (r w) (r z) (r j) (r b) (r a) (r table) (r images) (r witness.raw) (r witness.result) (r G),
        Derives Δ (implication test (r w) (r z) v.label.scope v.label.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z b G Bot) :=
  refute_entries (challengeMatrix R) zf hw hz gt bot witness use

-- Use the current condition of the actual member query. Its reflexivity
-- proof follows the same free table as the three opened witnesses.
theorem Read.refute_from_preorder {k m index : Nat} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F Bot width : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (size : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) width))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b)) (bot : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (pre : IndexQuery Γ (ForcingRelationSource.source (ForcingPreorderCode.source R))
      w z width b z nil free G)
    (member : Derives Γ (implication test w z b G c.result))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw Q : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ∀ v : Entry R Δ (r w) (r z) (r c.width) (r b) (r nil) (r c.images) raw Q (r G),
        Derives Δ (implication test (r w) (r z) v.label.scope v.label.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z b G Bot) := by
  let out := implication test w z b G Bot
  refine c.with_witness_from_preorder zf hw hz size guard pre member out ?_
  intro l Δ r zf₁ move checked
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine refute_entries (exBody (exBody (exBody (witnessQuote R)))) zf₁
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bot)) checked ?_
  intro n Θ s zf₂ lift opened
  exact use (s ∘ r) (s checked.raw) (s checked.result) zf₂
    (fun pr => of_eq (rename_comp _ r s) (lift (move pr))) opened

theorem Read.refute_at_diagonal {k m index : Nat} {Γ : Context m} {R : Formula (k+2)}
    {w z b names free nil G F Bot : Fin m} (c : Read Γ R index w z b names free nil G F)
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b)) (bottom : Derives Γ (SyntaxAtomSyntax.zeroScalar w Bot))
    (member : Derives Γ (implication test w z b G c.result))
    (diagonal : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (d D : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (PureQuotationSyntax.formula (diagonalQuote R) (r w) d) →
      Derives Δ (substituted (r w) (r nil) (r c.images) (r z) (r c.width) (r z) (r b) d D) →
      Derives Δ (implication test (r w) (r z) (r b) (r G) D))
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (raw Q : Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ∀ v : Entry R Δ (r w) (r z) (r c.width) (r b) (r nil) (r c.images) raw Q (r G),
        Derives Δ (implication test (r w) (r z) v.label.scope v.label.guard.localGuard (r Bot))) :
    Derives Γ (implication test w z b G Bot) := by
  let out := implication test w z b G Bot
  refine c.at_diagonal zf hw hz guard member out ?_
  intro l Δ r d h D H zf₁ move qd qh atD atH actual
  apply of_eq (implication_rename _ _ _ _ _ _ r).symm
  refine refute_entries (exBody (exBody (exBody (witnessQuote R)))) zf₁
    (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard))
    (of_eq (SyntaxAtomSyntax.zeroScalar_rename _ _ r) (move bottom))
    ⟨h, H, qh, atH, actual (diagonal r d D zf₁ move qd atD)⟩ ?_
  intro k Θ s zf₂ lift entry
  exact use (s ∘ r) (s h) (s H) zf₂ (fun pr => of_eq (rename_comp _ r s) (lift (move pr))) entry

/-- On the original bound-member program, identify the two terms of the
flattened clause with the challenged name and the requested source slot. -/
theorem at_program {k m index : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula (k+2))
    {w z a f b names free nil C F G : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (SyntaxNumeralSyntax.numeral (k+2) f))
    (emptyTable : Derives Γ (SyntaxMixedImageCodeSyntax.termList w z z b nil))
    (guard : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (program : Derives Γ (ForcingCollectionFamilyCompiler.memberProgram R w z a C index))
    (query : Derives Γ (substituted w names free a f z b C F)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {J}, Derives Γ J → Derives Δ (J.rename r)) →
      ∀ read : Read Δ R index (r w) (r z) (r b) (r names) (r free) (r nil) (r G) (r F),
      Derives Δ (.mem (r z) (r a)) → Derives Δ (.mem read.i (r a)) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine NativeProofQuotation.eliminate_objects zf 3 (fun r v => ForcingCollectionFamilyCompiler.memberOperands R
    (r w) (r z) (r a) (r C) v index) program out ?_
  intro l Δ r v zf₁ move fields
  have types := Derives.conjR (.conjR (.conjR fields))
  have atF := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move query)
  refine with_compiled_member zf₁ R (of_eq (omega_rename _ r) (move hw)) (of_eq (empty_rename _ r) (move hz))
    (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf))
    (of_eq (SyntaxMixedImageCodeSyntax.termList_rename _ _ _ _ _ r) (move emptyTable))
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (move guard))
    (.conjR (.conjR types)) (.conjL types) (.conjL (.conjR types)) atF (out.rename r) ?_
  intro n Θ s row width L atom raw Q zf₂ step entry size suffix operands atomQuote atomAt bare atQ law
  let e := s ∘ r
  have pass {J : Formula m} (pr : Derives Γ J) := of_eq (rename_comp J r s) (step (move pr))
  have om := of_eq (omega_rename _ e) (pass hw)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (pass query)))
  have read {i src value : Fin n} (varCode : Derives Θ (SyntaxVariableSyntax.code true (e w) i src))
      (sub : Derives Θ (SyntaxCodedMixedTermSyntax.substituted (e w) (e names) (e free) (e a) (e f) (e z) (e b) src value)) :=
    Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field zf₂ true _ _ _ _ _ _ _ src value i om lists varCode)) sub
  have x := read (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (step (.conjL (.conjR fields)))) (.conjL (.conjR (.conjR entry)))
  have y := read (of_eq (SyntaxVariableSyntax.code_rename _ _ _ _ s) (step (.conjL (.conjR (.conjR fields)))))
    (.conjL (.conjR (.conjR (.conjR entry))))
  apply of_eq (rename_comp out r s).symm
  exact use e zf₂ pass ⟨s (v 0), row 2, row 3, row 4, width, L, atom, raw, Q,
    of_eq (SyntaxNumeralSyntax.numeral_rename _ _ s) (step (.conjL fields)), .conjR x, .conjR y,
    .conjL (.conjR (.conjR (.conjR (.conjR entry)))), size, suffix, operands, atomQuote, atomAt, bare, atQ, law⟩ (.conjL x) (.conjL y)

end PPAC.Migration.ForcingSeparationMember
