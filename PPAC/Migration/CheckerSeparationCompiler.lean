import PPAC.Migration.CheckerGroundInstance
import PPAC.Migration.HenkinAssignment
import PPAC.Migration.ForcingTargetTheory
import PPAC.Migration.ForcingSeparationConstructible
import PPAC.Migration.ForcingSeparationPoint
import PPAC.Migration.HenkinBinary
import PPAC.Migration.HenkinExistential

namespace PPAC.Migration.CheckerSeparationCompiler
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open Source Internal ForcingSchemaSeparation HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
local infixr:65 " ::: " => HenkinAtoms.cons
set_option maxRecDepth 16384

/-- The two mixed tables exactly as selected by the forcing compiler. -/
def column {m} (w z b a f B selected condition input output : Fin m) (x : Fin 4 → Fin m) : Formula m :=
  (SyntaxIdentityMapSyntax.graph b (x 0)).conj <|
  (RelationGraphSyntax.edgeLaw freeMatrix (freeInputs w a selected condition) f (x 1)).conj <|
  (IndexTermImageCodeSyntax.atGraph true w (x 0) (x 2) b B z).conj <|
  (IndexTermImageCodeSyntax.atGraph true w (x 1) (x 3) f B z).conj <|
  SyntaxMixedFormulaJudgmentSyntax.substituted w (x 2) (x 3) b f B z input output

private theorem column_map {m l} (w z b a f B s c i o : Fin m) (x : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (column w z b a f B s c i o x).rename r = column (r w) (r z) (r b) (r a) (r f) (r B) (r s) (r c)
      (r i) (r o) (r ∘ x) := by
  simp only [column,Formula.rename,SyntaxIdentityMapSyntax.graph_rename,RelationGraphSyntax.edgeLaw_rename,
    IndexTermImageCodeSyntax.atGraph_rename,SyntaxMixedFormulaJudgmentSyntax.substituted_rename,freeInputs_map,Function.comp_apply]
  rfl

def relocated {m} (w z b a f B s c i o : Fin m) : Formula m :=
  let u := @old m 4
  existsMany 4 (column (u w) (u z) (u b) (u a) (u f) (u B) (u s) (u c) (u i) (u o) (slot 4))

theorem relocated_map {m l} (w z b a f B s c i o : Fin m) (r : Fin m → Fin l) :
    (relocated w z b a f B s c i o).rename r = relocated (r w) (r z) (r b) (r a) (r f) (r B) (r s) (r c) (r i) (r o) := by
  simp only [relocated,existsMany_rename,column_map,lift_old,Function.comp_def,lift_slot]

private theorem encode_column {m} {Γ : Context m} {w z b a f B s c i : Fin m} (p : Relocated Γ w z b a f B s c i) :
    Derives Γ (relocated w z b a f B s c i p.code) := by
  let v : Fin 4 → Fin m := p.identity ::: p.free ::: p.left ::: p.right ::: Fin.elim0
  have fields : Derives Γ (column w z b a f B s c i p.code v) :=
    .conjI p.identityGraph (.conjI p.freeLaw (.conjI p.leftAt (.conjI p.rightAt p.substituted)))
  apply HornBinderRules.intro_many 4 _ v
  rw [column_map]
  simpa only [assign_old,Function.comp_def,assign_slot] using fields

/-- The predicate on pairs has the two original existential binders, with
the relocated pair guard and the relocated forcing matrix as their body. -/
def filterFields {m} (R : Formula 42) (w z a f j forced : Fin m) (x : Fin 12 → Fin m) : Formula m :=
  (Formula.mem (x 0) w).conj <| (OmegaSyntax.successor (x 1) (x 0)).conj <|
  (OmegaSyntax.successor (x 2) (x 1)).conj <| (OmegaSyntax.successor (x 3) (x 2)).conj <|
  (NaturalAdditionSyntax.sum w a f (x 3)).conj <|
  (SyntaxNumeralSyntax.numeral 3 (x 4)).conj <| (SyntaxNumeralSyntax.numeral 1 (x 5)).conj <|
  (PureQuotationSyntax.formula (guardQuote R) w (x 6)).conj <|
  (relocated w z (x 4) a f (x 3) f (x 5) (x 6) (x 7)).conj <|
  (relocated w z a a f (x 3) j (x 5) forced (x 8)).conj <|
  (SyntaxLogicalSyntax.binaryCode 0 w (x 7) (x 8) (x 9)).conj <|
  (SyntaxLogicalSyntax.singleCode 10 w (x 9) (x 10)).conj <|
  (SyntaxLogicalSyntax.singleCode 10 w (x 10) (x 11)).conj <|
  FormulaCodeSyntax.formulaCode w (x 11) (x 1) z

private theorem filter_map {m l} (R : Formula 42) (w z a f j p : Fin m) (x : Fin 12 → Fin m) (r : Fin m → Fin l) :
    (filterFields R w z a f j p x).rename r = filterFields R (r w) (r z) (r a) (r f) (r j) (r p) (r ∘ x) := by
  simp only [filterFields,Formula.rename,OmegaSyntax.successor_rename,NaturalAdditionSyntax.sum_rename,
    SyntaxNumeralSyntax.numeral_rename,PureQuotationSyntax.formula_rename,relocated_map,
    SyntaxLogicalSyntax.binaryCode_rename,SyntaxLogicalSyntax.singleCode_rename,FormulaCodeSyntax.formulaCode_rename,Function.comp_apply]

def filter {m} (R : Formula 42) (w z a f j p : Fin m) : Formula m :=
  let u := @old m 12
  existsMany 12 (filterFields R (u w) (u z) (u a) (u f) (u j) (u p) (slot 12))

private theorem filter_rename {m l} (R : Formula 42) (w z a f j p : Fin m) (r : Fin m → Fin l) :
    (filter R w z a f j p).rename r = filter R (r w) (r z) (r a) (r f) (r j) (r p) := by
  simp only [filter,existsMany_rename,filter_map,lift_old,Function.comp_def,lift_slot]

private theorem encode_filter {m} {Γ : Context m} {R w z a f j p} (row : Filter Γ R w z a f j p) :
    Derives Γ (filter R w z a f j p) := by
  let v : Fin 12 → Fin m := row.count ::: row.outerScope ::: row.innerScope ::: row.matrixScope ::: row.guardBound :::
    row.condition ::: row.rawGuard ::: row.guard.code ::: row.matrix.code ::: row.conjunction ::: row.quantified ::: row.predicate ::: Fin.elim0
  have h : Derives Γ (filterFields R w z a f j p v) :=
    .conjI row.countNat (.conjI row.outerSuccessor (.conjI row.innerSuccessor (.conjI row.matrixSuccessor
    (.conjI row.width (.conjI row.atGuardBound (.conjI row.atCondition (.conjI row.guardQuotation
    (.conjI (encode_column row.guard) (.conjI (encode_column row.matrix) (.conjI row.andCode
    (.conjI row.childExists (.conjI row.conditionExists row.predicateType))))))))))))
  apply HornBinderRules.intro_many 12 _ v
  rw [filter_map]
  simpa only [assign_old,Function.comp_def,assign_slot] using h

def scopes {m} (x : Fin 11 → Fin m) : Fin 4 → Fin m := fun i => x i.succ.succ.succ.succ.succ.succ.succ

def schemaFields {m} (R : Formula 42) (H : Formula 41) (w z f j n : Fin m) (x : Fin 11 → Fin m) : Formula m :=
  let s := scopes x
  (Formula.mem (x 0) w).conj <| (OmegaSyntax.empty (x 2)).conj <| (SchemaIndexSyntax.chain (x 0) s).conj <|
  (SchemaAxiomCompilation.compiledMatrix 0 w (x 0) (x 2) (x 1) (x 3) s).conj <|
  (Formula.equal (x 4) (x 3)).conj <|
  (HornExprSyntax.graph (SchemaAxiomAssembly.coreProgram false) w (ParentInputs (x 3) (x 4)) (x 5)).conj <|
  (SyntaxUnaryIterationSyntax.forallClosure w (x 5) (x 0) n).conj <|
  (ForcingCodeRecursion.compiled R H w z f j (s 2) (x 3) (x 6)).conj <|
  filter R w z (s 2) f j (x 6)

private theorem schema_map {m l} (R : Formula 42) (H : Formula 41) (w z f j n : Fin m) (x : Fin 11 → Fin m) (r : Fin m → Fin l) :
    (schemaFields R H w z f j n x).rename r = schemaFields R H (r w) (r z) (r f) (r j) (r n) (r ∘ x) := by
  simp only [schemaFields,Formula.rename,OmegaSyntax.empty_rename,SchemaIndexSyntax.chain_rename,
    SchemaAxiomCompilation.compiledMatrix_rename,HornExprSyntax.graph_rename,SyntaxUnaryIterationSyntax.forallClosure_rename,
    ForcingCodeRecursion.compiled_rename,filter_rename,Function.comp_apply,← parentInputs_map]
  rfl

def compiledFilter {m} (R : Formula 42) (H : Formula 41) (w z f j n : Fin m) : Formula m :=
  let u := @old m 11
  existsMany 11 (schemaFields R H (u w) (u z) (u f) (u j) (u n) (slot 11))

/-- Every separation entry of the actual target checker generates its own
ground filter, including the guard, both term maps and the forced child. -/
theorem produce {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) (R : Formula 42) (H : Formula 41)
    (w z f j c n : Fin m) (hw : Derives Γ (OmegaSyntax.omega w)) (hz : Derives Γ (OmegaSyntax.empty z))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral 42 f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral 41 j))
    (row : Derives Γ (OriginalAxiomCodeTest.schemaBranch false w c n)) :
    Derives Γ (compiledFilter R H w z f j n) := by
  refine SchemaBodyReification.with_forced_schema_matrix zf R H false w z f j c n hw hz hf hj row _ ?_
  intro l Δ r count raw zero x y shell F sc zf₁ move hn ez chain src eq origin closure _ _ forced
  have typ := ForcingCodeRecursion.target_type R H _ _ _ _ _ _ _ forced
  have get : Derives Δ (filter R (r w) (r z) (sc 2) (r f) (r j) F) := by
    refine with_filter_from_matrix zf₁ R (r w) (r z) (r f) (r j) count F sc
      (of_eq (OmegaSyntax.omega_rename _ r) (move hw)) (of_eq (OmegaSyntax.empty_rename _ r) (move hz))
      (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move hf)) hn chain typ _ ?_
    intro k Θ s _ _ result
    exact of_eq (filter_rename R _ _ _ _ _ _ s).symm (encode_filter result)
  let v : Fin 11 → Fin l := count ::: raw ::: zero ::: x ::: y ::: shell ::: F ::: sc
  have fields : Derives Δ (schemaFields R H (r w) (r z) (r f) (r j) (r n) v) :=
    .conjI hn (.conjI ez (.conjI chain (.conjI src (.conjI eq (.conjI origin (.conjI closure (.conjI forced get)))))))
  simp only [compiledFilter,existsMany_rename,schema_map]
  apply HornBinderRules.intro_many 11 _ v
  rw [schema_map]
  simpa only [assign_old,assign_slot,lift_old,lift_slot,Function.comp_def] using fields

open SetTheory.Definitional HenkinAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M

def Entry (w cert n : (V).Domain) := Formula.Realize (V).mem (w ::: cert ::: n ::: Fin.elim0)
  (OriginalAxiomCodeTest.schemaBranch false 0 1 2)

include hM in
private theorem filter_type {m} (v : Fin m → (V).Domain) (R : Formula 42) (w z a f j forced : Fin m)
    (y : Fin 12 → Fin m) (row : Formula.Realize (V).mem v (filterFields R w z a f j forced y)) :
    (V).mem (v (y 0)) (v w) ∧ (V).SuccessorOf (v (y 1)) (v (y 0)) ∧
    HenkinRebase.Typed (M := M) (v w) (v (y 1)) (v z) (v (y 11)) :=
  ⟨row.1,(HenkinRebase.succ_at hM v (y 1) (y 0)).mp row.2.1,
    (HenkinRebase.typed_at v w (y 1) z (y 11)).mp row.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem source_filter {m} (v : Fin m → (V).Domain) (R : Formula 42) (H : Formula 41)
    (w z f j n : Fin m) (x : Fin 11 → Fin m) (row : Formula.Realize (V).mem v (schemaFields R H w z f j n x)) :
    Formula.Realize (V).mem v (filter R w z (scopes x 2) f j (x 6)) := row.2.2.2.2.2.2.2.2

def Layout (w width pred : (V).Domain) (nodes : Fin 12 → (V).Domain) :=
  (V).SuccessorOf (nodes 2) width ∧ (V).SuccessorOf (nodes 3) (nodes 2) ∧
  HenkinExistential.Head (M := M) w (nodes 10) pred ∧ HenkinExistential.Head (M := M) w (nodes 9) (nodes 10) ∧
  HenkinBinary.Head (M := M) 0 w (nodes 7) (nodes 8) (nodes 9)

include hM in
private theorem layout_at {m} (v : Fin m → (V).Domain) (R : Formula 42) (w z a f j forced : Fin m)
    (y : Fin 12 → Fin m) (row : Formula.Realize (V).mem v (filterFields R w z a f j forced y)) :
    Layout (M := M) (v w) (v (y 1)) (v (y 11)) (v ∘ y) :=
  ⟨(HenkinRebase.succ_at hM v _ _).mp row.2.2.1,(HenkinRebase.succ_at hM v _ _).mp row.2.2.2.1,
    (HenkinExistential.head_at v _ _ _).mp row.2.2.2.2.2.2.2.2.2.2.2.2.1,
    (HenkinExistential.head_at v _ _ _).mp row.2.2.2.2.2.2.2.2.2.2.2.1,
    (HenkinBinary.head_at v 0 _ _ _ _).mp row.2.2.2.2.2.2.2.2.2.2.1⟩

def Program (w z filterArity matrix scope guard body : (V).Domain) :=
  Formula.Realize (V).mem (w ::: z ::: filterArity ::: matrix ::: scope ::: guard ::: body ::: Fin.elim0)
    (ForcingSeparationPoint.filterWitnessProgram 0 1 2 3 4 5 6)

private theorem program_at {m} (v : Fin m → (V).Domain) (w z ar p sc g b : Fin m) :
    Formula.Realize (V).mem v (ForcingSeparationPoint.filterWitnessProgram w z ar p sc g b) ↔
    Program (M := M) (v w) (v z) (v ar) (v p) (v sc) (v g) (v b) := by
  let r : Fin 7 → Fin m := w ::: z ::: ar ::: p ::: sc ::: g ::: b ::: Fin.elim0
  have eq := ForcingSeparationPoint.filterWitnessProgram_rename (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = ForcingSeparationPoint.filterWitnessProgram w z ar p sc g b at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [Program,r,HenkinAtoms.map_cons,HenkinAtoms.map_nil]

include hM in
/-- Replay both witness binders and the conjunction of the generated filter
at this ground application's actual renamed matrix and its actual two leaves. -/
theorem ground_program {m} (v : Fin m → (V).Domain) (a : CheckerGroundInstance.Input m) (x : Fin 6 → Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v a.w)) (ez : ∀ q, ¬ (V).mem q (v a.z))
    (first : (V).SuccessorOf (v (a.scopes 0)) (v a.count))
    (second : (V).SuccessorOf (v (a.scopes 1)) (v (a.scopes 0)))
    (row : Formula.Realize (V).mem v (CheckerGroundInstance.fields a x))
    {nodes} (layout : Layout (M := M) (v a.w) (v (a.scopes 0)) (v a.predicate) nodes) :
    Program (M := M) (v a.w) (v a.z) (v (a.scopes 1)) (v (x 2)) (nodes 3) (nodes 7) (nodes 8) := by
  let u : Fin (m+12) → (V).Domain := Fin.addCases (motive := fun _ => (V).Domain) v nodes
  let r : Fin m → Fin (m+12) := Fin.castAdd 12
  let s : Fin 12 → Fin (m+12) := Fin.natAdd m
  have past (i : Fin m) : u (r i) = v i := Fin.addCases_left ..
  have extra (i : Fin 12) : u (s i) = nodes i := Fin.addCases_right ..
  have comp := CheckerAtomReading.move r past row.1
  have mat := CheckerAtomReading.move r past row.2.1
  rw [ProjectCompilerCodeSyntax.compiled_rename] at comp
  rw [SchemaAxiomCompilation.compiledMatrix_rename] at mat
  have ω : Derives (SourceInterpretation.valuation (V).mem u) (OmegaSyntax.omega (r a.w)) :=
    .hyp ((ConstructibleParameters.omega_at _ u _).mpr ((past _).symm ▸ ow))
  have zero : Derives (SourceInterpretation.valuation (V).mem u) (OmegaSyntax.empty (r a.z)) := by
    apply Derives.hyp
    simpa only [SourceInterpretation.valuation,OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,
      Fin.lastCases_last,Fin.lastCases_castSucc,past] using ez
  have su (i j : Fin (m+12)) (h : (V).SuccessorOf (u i) (u j)) :
      Derives (SourceInterpretation.valuation (V).mem u) (OmegaSyntax.successor i j) :=
    .hyp ((HenkinRebase.succ_at hM u i j).mpr h)
  have one := su (r (a.scopes 0)) (r a.count) (by simpa only [past] using first)
  have two := su (r (a.scopes 1)) (r (a.scopes 0)) (by simpa only [past] using second)
  have out := ForcingSeparationPoint.ground_filter_witness_program (SourceInterpretation.zf hM u)
    ω zero one two one (su (s 2) (r (a.scopes 0)) (by simpa only [extra,past] using layout.1))
    (su (s 3) (s 2) (by simpa only [extra] using layout.2.1)) (.hyp comp) (.hyp mat)
    (.hyp ((HenkinExistential.head_at u (r a.w) (s 10) (r a.predicate)).mpr (by simpa only [extra,past] using layout.2.2.1)))
    (.hyp ((HenkinExistential.head_at u (r a.w) (s 9) (s 10)).mpr (by simpa only [extra,past] using layout.2.2.2.1)))
    (.hyp ((HenkinBinary.head_at u 0 (r a.w) (s 7) (s 8) (s 9)).mpr (by simpa only [extra,past] using layout.2.2.2.2)))
  simpa only [extra,past] using (program_at u _ _ _ _ _ _ _).mp (SourceInterpretation.read u out)

def Generated (order : Formula 42) (names : Formula 41) (w z cert n sourceCount sourceWidth sourceMatrix count arity pred : (V).Domain)
    (nodes : Fin 12 → (V).Domain) :=
  ∃ F J, Num (M := M) 42 F ∧ Num (M := M) 41 J ∧
  let v : Fin 6 → (V).Domain := F ::: J ::: w ::: z ::: cert ::: n ::: Fin.elim0
  let r := @old 6 11
  let x := @slot 6 11
  ∃ e : Fin 17 → (V).Domain, (∀ i, e (r i) = v i) ∧ e (x 0) = sourceCount ∧
    e (scopes x 2) = sourceWidth ∧ e (x 3) = sourceMatrix ∧
    Formula.Realize (V).mem e (schemaFields order names (r 2) (r 3) (r 0) (r 1) (r 5) x) ∧
    let s := @old 17 12
    let y := @slot 17 12
    ∃ u : Fin 29 → (V).Domain, (∀ i, u (s i) = e i) ∧
      Formula.Realize (V).mem u (filterFields order (s (r 2)) (s (r 3)) (s (scopes x 2)) (s (r 0)) (s (r 1)) (s (x 6)) y) ∧
      u (y 0) = count ∧ u (y 1) = arity ∧ u (y 11) = pred ∧ u ∘ y = nodes

private theorem parameter_count {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (R : Formula 42) (H : Formula 41) (w z f j n : Fin m) (x : Fin 11 → Fin m) (y : Fin 12 → Fin m)
    (omega : Derives Γ (OmegaSyntax.omega w)) (fw : Derives Γ (.mem f w))
    (src : Derives Γ (schemaFields R H w z f j n x))
    (row : Derives Γ (filterFields R w z (scopes x 2) f j (x 6) y)) :
    Derives Γ ((Formula.mem (x 0) w).conj (NaturalAdditionSyntax.sum w (x 0) f (y 0))) := by
  have count := Derives.conjL src
  have chain := Derives.conjL (.conjR (.conjR src))
  have sn := Derives.conjL chain
  have sm := Derives.conjL (.conjR chain)
  have sb := Derives.conjL (.conjR (.conjR chain))
  have sw := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality omega count sn
  have mw := OmegaStructureAlgebra.successor_member _ _ _ (ZFContext.arithmetic zf).base.extensionality omega sw sm
  have sum := Derives.conjL (.conjR (.conjR (.conjR (.conjR row))))
  have mid := ForcingSeparationConstructible.width_before_opening zf omega mw fw sb
    (Derives.conjL (.conjR (.conjR (.conjR row)))) sum
  have outer := ForcingSeparationConstructible.width_before_opening zf omega sw fw sm
    (Derives.conjL (.conjR (.conjR row))) mid
  exact .conjI count (ForcingSeparationConstructible.width_before_opening zf omega count fw sn
    (Derives.conjL (.conjR row)) outer)

include hM in
private theorem source_type {m} (v : Fin m → (V).Domain) (order : Formula 42) (names : Formula 41)
    (w z f j n : Fin m) (x : Fin 11 → Fin m) (ez : ∀ t, ¬ (V).mem t (v z))
    (row : Formula.Realize (V).mem v (schemaFields order names w z f j n x)) :
    HenkinRebase.Typed (M := M) (v w) (v (scopes x 2)) (v z) (v (x 3)) := by
  have empty : ∀ t, ¬ (V).mem t (v (x 2)) := by
    simpa only [OmegaSyntax.empty,Source.Formula.neg,Source.Formula.Realize,
      Fin.lastCases_last,Fin.lastCases_castSucc] using row.2.1
  have zero := (ModelTransfer.extensionality hM).eq_of_same_members (v (x 2)) (v z)
    (fun t => ⟨fun h => False.elim (empty t h),fun h => False.elim (ez t h)⟩)
  rw [← zero]
  exact (HenkinRebase.typed_at v w (scopes x 2) (x 2) (x 3)).mp (SourceInterpretation.read v
    (SchemaAxiomCompilation.compiled_target_type 0 w (x 0) (x 2) (x 1) (x 3) (scopes x)
      (Source.Derives.hyp (Γ := SourceInterpretation.valuation (V).mem v) row.2.2.2.1)))

include hM in
theorem read (order : Formula 42) (names : Formula 41) {w z cert n} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ t, ¬ (V).mem t z) (entry : Entry (M := M) w cert n) :
    ∃ sourceCount sourceWidth sourceMatrix count arity pred nodes,
      Generated (M := M) order names w z cert n sourceCount sourceWidth sourceMatrix count arity pred nodes ∧
      HenkinRebase.Typed (M := M) w sourceWidth z sourceMatrix ∧
      Layout (M := M) w arity pred nodes ∧ (V).mem sourceCount w ∧
      (∃ f, Num (M := M) 42 f ∧ HenkinIndex.Sum (M := M) w sourceCount f count) ∧
      (V).mem count w ∧ (V).SuccessorOf arity count ∧ HenkinRebase.Typed (M := M) w arity z pred := by
  obtain ⟨F,fw,nf⟩ := numeral hM 42 ow
  obtain ⟨J,_,nj⟩ := numeral hM 41 ow
  let v : Fin 6 → (V).Domain := F ::: J ::: w ::: z ::: cert ::: n ::: Fin.elim0
  let r := @old 6 11
  let x := @slot 6 11
  let s := @old 17 12
  let y := @slot 17 12
  let indices : Fin 3 → Fin 6 := 2 ::: 4 ::: 5 ::: Fin.elim0
  have atEntry : Formula.Realize (V).mem v (OriginalAxiomCodeTest.schemaBranch false 2 4 5) := by
    have ren := OriginalAxiomCodeTest.schemaBranch_rename false (0 : Fin 3) 1 2 indices
    change _ = OriginalAxiomCodeTest.schemaBranch false 2 4 5 at ren
    rw [← ren,DefinableMinimaChoice.realize_rename]
    simp only [indices,HenkinAtoms.map_cons,HenkinAtoms.map_nil]
    exact entry
  have input := SourceInterpretation.read v (produce (SourceInterpretation.zf hM v) order names 2 3 0 1 4 5
    (.hyp ((ConstructibleParameters.omega_at _ v 2).mpr ow)) (.hyp ez)
    (.hyp ((num_at v 42 0).mpr nf)) (.hyp ((num_at v 41 1).mpr nj)) (.hyp atEntry))
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 11 input
  obtain ⟨u,past,checked⟩ := CheckerAtomReading.unpack 12 (source_filter e order names (r 2) (r 3) (r 0) (r 1) (r 5) x row)
  have ew : e (r 2) = w := keep _
  have ze : e (r 3) = z := keep _
  have sourceTy := source_type hM e order names _ _ _ _ _ x (ze.symm ▸ ez) row
  rw [ew,ze] at sourceTy
  refine ⟨e (x 0),e (scopes x 2),e (x 3),u (y 0),u (y 1),u (y 11),u ∘ y,
    ⟨F,J,nf,nj,e,keep,rfl,rfl,rfl,row,u,past,checked,rfl,rfl,rfl,rfl⟩,sourceTy,?_⟩
  have hw : u (s (r 2)) = w := (past _).trans (keep _)
  have hz : u (s (r 3)) = z := (past _).trans (keep _)
  have atF : u (s (r 0)) = F := (past _).trans (keep _)
  have lifted := CheckerAtomReading.move s past row
  rw [schema_map] at lifted
  have memberF : (V).mem (u (s (r 0))) (u (s (r 2))) := by rwa [atF,hw]
  have sizes := SourceInterpretation.read u (parameter_count (SourceInterpretation.zf hM u) order names
    (s (r 2)) (s (r 3)) (s (r 0)) (s (r 1)) (s (r 5)) (s ∘ x) y
    (.hyp ((ConstructibleParameters.omega_at _ u (s (r 2))).mpr (hw.symm ▸ ow))) (.hyp memberF)
    (.hyp lifted) (.hyp checked))
  have sum := (HenkinIndex.sum_at u (s (r 2)) (s (x 0)) (s (r 0)) (y 0)).mp sizes.2
  have initial : (V).mem (u (s (x 0))) (u (s (r 2))) := sizes.1
  rw [past,hw] at initial
  rw [hw,atF,past] at sum
  have layout := layout_at hM u order _ _ _ _ _ _ y checked
  rw [hw] at layout
  refine ⟨layout,initial,⟨F,nf,sum⟩,?_⟩
  have facts := filter_type hM u order (s (r 2)) (s (r 3)) (s (scopes x 2)) (s (r 0)) (s (r 1)) (s (x 6)) y checked
  rwa [hw,hz] at facts

end PPAC.Migration.CheckerSeparationCompiler
