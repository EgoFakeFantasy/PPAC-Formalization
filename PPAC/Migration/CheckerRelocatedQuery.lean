import PPAC.Migration.CheckerFilterProjection

namespace PPAC.Migration.CheckerRelocatedQuery
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal Source HornBinderSyntax HenkinAtoms HenkinAssignment
open CheckerNamedOpening (Direct)
open CheckerFilterProjection (Edge Reads)
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

private def data {m} (w z a f A b idg fg T raw out : Fin m) (xs : Fin 8 → Fin m) : Formula m :=
  (ForcingSchemaSeparation.projectedColumn w a A z b idg T (xs 0) (xs 1) (xs 2) (xs 3)).conj <|
  (ForcingSchemaSeparation.projectedColumn w f A z b fg T (xs 4) (xs 5) (xs 6) (xs 7)).conj <|
  substituted w (xs 0) (xs 4) a f z b raw out

private theorem data_map {m l} (w z a f A b idg fg T raw out : Fin m) (xs : Fin 8 → Fin m) (r : Fin m → Fin l) :
    (data w z a f A b idg fg T raw out xs).rename r =
      data (r w) (r z) (r a) (r f) (r A) (r b) (r idg) (r fg) (r T) (r raw) (r out) (r ∘ xs) := by
  simp only [data,Source.Formula.rename,ForcingSchemaSeparation.projectedColumn_rename,substituted_rename,Function.comp_apply]

private theorem project {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w z a names f A selected cond raw}
    (row : ForcingSchemaSeparation.Relocated Γ w z a names f A selected cond raw) (b T S out : Fin m)
    (hw : Derives Γ (OmegaSyntax.omega w)) (mix : Derives Γ (substituted w T S A z z b row.code out)) :
    Derives Γ (existsMany 8 (data (old 8 w) (old 8 z) (old 8 a) (old 8 f) (old 8 A) (old 8 b)
      (old 8 row.identity) (old 8 row.free) (old 8 T) (old 8 raw) (old 8 out) (slot 8))) := by
  have table := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ mix))
  refine ForcingSchemaSeparation.with_relocated_columns zf row b T hw table _ ?_
  intro l Δ r zf₁ move bd fr
  let original := row.map r move
  have query := ForcingQueryComposition.separation_direct_filter_query zf₁ original (r b) (r T) (r S) (r raw)
    (r row.code) (r out) bd fr (of_eq (OmegaSyntax.omega_rename _ r) (move hw)) original.substituted
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (move mix))
  simp only [existsMany_rename,data_map,lift_old,Function.comp_def,lift_slot]
  let xs := bd.direct ::: bd.top ::: bd.assigned ::: bd.graph ::: fr.direct ::: fr.top ::: fr.assigned ::: fr.graph ::: Fin.elim0
  apply HornBinderRules.intro_many 8 _ xs
  rw [data_map]
  simp only [assign_old,Function.comp_def,assign_slot]
  exact .conjI bd.data (.conjI fr.data query)

include hM in
private theorem at_table {m} (v : Fin m → (V).Domain) {w z a names f A selected cond raw}
    (row : ForcingSchemaSeparation.Relocated (SourceInterpretation.valuation (V).mem v) w z a names f A selected cond raw)
    (b T S out : Fin m) (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (run : Mixed (M := M) (v w) (v T) (v S) (v A) (v z) (v z) (v b) (v row.code) (v out)) :
    ∃ D J, Mixed (M := M) (v w) D J (v a) (v f) (v z) (v b) (v raw) (v out) ∧
      Reads (M := M) (v w) (v a) (v A) (v row.identity) (v T) D ∧ Reads (M := M) (v w) (v f) (v A) (v row.free) (v T) J := by
  let r := @old m 8
  let x := @slot m 8
  let zf := SourceInterpretation.zf hM v
  obtain ⟨e,keep,fields⟩ := CheckerAtomReading.unpack 8 (SourceInterpretation.read v (project zf row b T S out
    (.hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)) (.hyp ((mixed_at v w T S A z z b row.code out).mpr run))))
  have kept (i : Fin m) : e (r i) = v i := keep i
  let bd : ForcingSchemaSeparation.Column (SourceInterpretation.valuation (V).mem e) (r w) (r a) (r A) (r z) (r b) (r row.identity) (r T) :=
    ⟨x 0,x 1,x 2,x 3,.hyp fields.1⟩
  let fr : ForcingSchemaSeparation.Column (SourceInterpretation.valuation (V).mem e) (r w) (r f) (r A) (r z) (r b) (r row.free) (r T) :=
    ⟨x 4,x 5,x 6,x 7,.hyp fields.2.1⟩
  have indices {i g L : Fin m} (atG : Derives (SourceInterpretation.valuation (V).mem v) (IndexTermImageCodeSyntax.atGraph true w g L i A z)) :
      Formula.Realize (V).mem e (SyntaxIndexMapSyntax.indexMap (r w) (r g) (r i) (r A)) := by
    rw [← SyntaxIndexMapSyntax.indexMap_rename]
    exact CheckerAtomReading.move r kept (SourceInterpretation.read v (ForcingSchemaSeparation.relocation_index_map zf w i A z g L atG))
  have o : ConstructibleParameters.omegaValue (V).mem (e (r w)) := kept w ▸ ow
  have left := CheckerFilterProjection.column_reads hM e (r w) (r a) (r A) (r z) (r b) (r row.identity) (r T) bd o (indices row.leftAt)
  have right := CheckerFilterProjection.column_reads hM e (r w) (r f) (r A) (r z) (r b) (r row.free) (r T) fr o (indices row.rightAt)
  have query := (mixed_at e (r w) (x 0) (x 4) (r a) (r f) (r z) (r b) (r raw) (r out)).mp fields.2.2
  simp only [kept] at query left right
  exact ⟨e (x 0),e (x 4),query,left,right⟩

/-- The forcing compiler routes a selected free variable to the condition.
Every other free variable is offset by the original source width. -/
def FreeNames (w offset selected condition : (V).Domain) (bound : (V).Domain → (V).Domain → Prop) (i c : (V).Domain) :=
  ∃ j, (i = selected → j = condition) ∧ (i ≠ selected → HenkinIndex.Sum (M := M) w offset i j) ∧ bound j c

include hM in
private theorem at_row {m} (v : Fin m → (V).Domain) {w z a offset f A select cond raw}
    (row : ForcingSchemaSeparation.Relocated (SourceInterpretation.valuation (V).mem v) w z a offset f A select cond raw)
    {b out bound free} (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (query : Direct (M := M) (v w) (v z) (v A) (v z) b (v row.code) out bound free) :
    Direct (M := M) (v w) (v z) (v a) (v f) b (v raw) out bound
      (FreeNames (M := M) (v w) (v offset) (v select) (v cond) bound) := by
  obtain ⟨T,S,run,boundCol,_⟩ := query
  let e := b ::: T ::: S ::: out ::: v
  let r := fun j : Fin m => j.succ.succ.succ.succ
  let lifted := row.map r (fun h => .hyp (CheckerAtomReading.move (e := e) r (fun _ => rfl) (SourceInterpretation.read v h)))
  obtain ⟨D,J,mix,bd,fr⟩ := at_table hM e lifted 0 1 2 3 ow run
  refine ⟨D,J,mix,?_,?_⟩
  · intro i hi c hc name
    let en := i ::: v
    let s := @Fin.succ m
    let tmp := row.map s (fun h => .hyp (CheckerAtomReading.move (e := en) s (fun _ => rfl) (SourceInterpretation.read v h)))
    have edge := (CheckerFilterProjection.edge_at en (s row.identity) 0 0).mp (SourceInterpretation.read en
      (.impE (.conjR (SyntaxIdentityGraph.edge_iff (s a) (s row.identity) 0 0 tmp.identityGraph)) (.conjI (.hyp hi) (.eqRefl _))))
    obtain ⟨t,field,nt⟩ := boundCol i (bd i i (v z) edge).2.1 c hc name
    exact ⟨t,(bd i i t edge).2.2.mpr field,nt⟩
  · intro i hi c hc route
    obtain ⟨j,fixed,add,name⟩ := route
    let en := i ::: j ::: v
    let s := fun n : Fin m => n.succ.succ
    let tmp := row.map s (fun h => .hyp (CheckerAtomReading.move (e := en) s (fun _ => rfl) (SourceInterpretation.read v h)))
    have val : Formula.Realize (V).mem en (ForcingSchemaSeparation.freeValue (s w) (s offset) (s select) (s cond) 0 1) :=
      ⟨fixed,fun ne => (HenkinIndex.sum_at en (s w) (s offset) 0 1).mpr (add ne)⟩
    have edge := (CheckerFilterProjection.edge_at en (s row.free) 0 1).mp (SourceInterpretation.read en
      (ForcingSchemaSeparation.free_graph_edge tmp.freeLaw (.hyp hi) (.hyp val)))
    obtain ⟨t,field,nt⟩ := boundCol j (fr i j (v z) edge).2.1 c hc name
    exact ⟨t,(fr i j t edge).2.2.mpr field,nt⟩

def Move (w z a offset f A select cond raw placed : (V).Domain) :=
  Formula.Realize (V).mem (w ::: z ::: a ::: offset ::: f ::: A ::: select ::: cond ::: raw ::: placed ::: Fin.elim0)
    (CheckerSeparationCompiler.relocated 0 1 2 3 4 5 6 7 8 9)

theorem move_at {m} (v : Fin m → (V).Domain) (w z a off f A s c raw placed : Fin m) :
    Formula.Realize (V).mem v (CheckerSeparationCompiler.relocated w z a off f A s c raw placed) ↔
    Move (M := M) (v w) (v z) (v a) (v off) (v f) (v A) (v s) (v c) (v raw) (v placed) := by
  let r : Fin 10 → Fin m := w ::: z ::: a ::: off ::: f ::: A ::: s ::: c ::: raw ::: placed ::: Fin.elim0
  have eq := CheckerSeparationCompiler.relocated_map (0 : Fin 10) 1 2 3 4 5 6 7 8 9 r
  change _ = CheckerSeparationCompiler.relocated w z a off f A s c raw placed at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [Move,r,map_cons,map_nil]

include hM in
theorem original {w z a offset f A selected cond raw placed b out bound free}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (moved : Move (M := M) w z a offset f A selected cond raw placed)
    (query : Direct (M := M) w z A z b placed out bound free) :
    Direct (M := M) w z a f b raw out bound (FreeNames (M := M) w offset selected cond bound) := by
  let v := w ::: z ::: a ::: offset ::: f ::: A ::: selected ::: cond ::: raw ::: placed ::: Fin.elim0
  let r := @old 10 4
  let x := @slot 10 4
  obtain ⟨e,keep,fields⟩ := CheckerAtomReading.unpack 4 moved
  have kept (i : Fin 10) : e (r i) = v i := keep i
  let Γ := SourceInterpretation.valuation (V).mem e
  have subst : Derives Γ (substituted (r 0) (x 2) (x 3) (r 2) (r 4) (r 5) (r 1) (r 8) (r 9)) := .hyp fields.2.2.2.2
  let row : ForcingSchemaSeparation.Relocated Γ (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) :=
    ⟨x 0,x 1,x 2,x 3,r 9,.hyp fields.1,.hyp fields.2.1,.hyp fields.2.2.1,.hyp fields.2.2.2.1,subst,
      SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ subst⟩
  have atWide : Direct (M := M) (e (r 0)) (e (r 1)) (e (r 5)) (e (r 1)) b (e (r 9)) out bound free := by
    simp only [kept]
    exact query
  have result := at_row hM e row (by rw [kept]; exact ow) atWide
  simp only [kept] at result
  exact result

def Compiled (order : Formula 42) (names : Formula 41) (w z f j a raw out : (V).Domain) :=
  Formula.Realize (V).mem (w ::: z ::: f ::: j ::: a ::: raw ::: out ::: Fin.elim0)
    (ForcingCodeRecursion.compiled order names 0 1 2 3 4 5 6)

theorem compiled_at {m} (v : Fin m → (V).Domain) (order : Formula 42) (names : Formula 41)
    (w z f j a raw out : Fin m) :
    Formula.Realize (V).mem v (ForcingCodeRecursion.compiled order names w z f j a raw out) ↔
    Compiled (M := M) order names (v w) (v z) (v f) (v j) (v a) (v raw) (v out) := by
  let r : Fin 7 → Fin m := w ::: z ::: f ::: j ::: a ::: raw ::: out ::: Fin.elim0
  have eq := ForcingCodeRecursion.compiled_rename order names (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = ForcingCodeRecursion.compiled order names w z f j a raw out at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [Compiled,r,map_cons,map_nil]

include hM in
/-- Recover both actual pre-relocation formulas and their two maps from the
particular target axiom entry, including its original matrix compilation. -/
theorem generated {order names w z cert n src sw mat count width pred nodes}
    (origin : CheckerSeparationCompiler.Generated (M := M) order names w z cert n src sw mat count width pred nodes) :
    ∃ f j forced s₁ s₂, Num (M := M) 42 f ∧ Num (M := M) 41 j ∧ Num (M := M) 1 (nodes 5) ∧
      (V).SuccessorOf s₁ src ∧ (V).SuccessorOf s₂ s₁ ∧ (V).SuccessorOf sw s₂ ∧
      Compiled (M := M) order names w z f j sw mat forced ∧
      Move (M := M) w z (nodes 4) sw f (nodes 3) f (nodes 5) (nodes 6) (nodes 7) ∧
      Move (M := M) w z sw sw f (nodes 3) j (nodes 5) forced (nodes 8) := by
  obtain ⟨f,j,nf,nj,e,keep,en,ew,em,sch,u,past,row,_,_,_,layout⟩ := origin
  let r := @old 6 11
  let x := @slot 6 11
  let s := @old 17 12
  let y := @slot 17 12
  let sc := CheckerSeparationCompiler.scopes x
  have w₀ : e (r 2) = w := keep 2
  have z₀ : e (r 3) = z := keep 3
  have f₀ : e (r 0) = f := keep 0
  have j₀ : e (r 1) = j := keep 1
  have size : e (sc 2) = sw := ew
  have base : e (x 0) = src := en
  have matrix : e (x 3) = mat := em
  have original := (compiled_at e order names (r 2) (r 3) (r 0) (r 1) (sc 2) (x 3) (x 6)).mp sch.2.2.2.2.2.2.2.1
  rw [w₀,z₀,f₀,j₀,size,matrix] at original
  have steps := sch.2.2.1
  have a₁ := (HenkinRebase.succ_at hM e (sc 0) (x 0)).mp steps.1
  have a₂ := (HenkinRebase.succ_at hM e (sc 1) (sc 0)).mp steps.2.1
  have a₃ := (HenkinRebase.succ_at hM e (sc 2) (sc 1)).mp steps.2.2.1
  rw [base] at a₁
  rw [size] at a₃
  have below (i : Fin 17) : u (s i) = e i := past i
  have vals (i : Fin 12) : u (y i) = nodes i := congrFun layout i
  obtain ⟨_,_,_,_,_,_,one,_,left,right,_⟩ := row
  have one' := (num_at u 1 (y 5)).mp one
  have boundMove := (move_at u (s (r 2)) (s (r 3)) (y 4) (s (sc 2)) (s (r 0)) (y 3) (s (r 0)) (y 5) (y 6) (y 7)).mp left
  have bodyMove := (move_at u (s (r 2)) (s (r 3)) (s (sc 2)) (s (sc 2)) (s (r 0)) (y 3) (s (r 1)) (y 5) (s (x 6)) (y 8)).mp right
  simp only [vals] at one'
  simp only [vals,below,w₀,z₀,f₀,size] at boundMove
  simp only [vals,below,w₀,z₀,f₀,j₀,size] at bodyMove
  exact ⟨f,j,e (x 6),e (sc 0),e (sc 1),nf,nj,one',a₁,a₂,a₃,original,boundMove,bodyMove⟩

end PPAC.Migration.CheckerRelocatedQuery
