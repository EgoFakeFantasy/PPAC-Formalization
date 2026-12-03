import PPAC.Migration.ForcingQueryComposition
import PPAC.Migration.CheckerSeparationCompiler
import PPAC.Migration.CheckerNamedOpening

namespace PPAC.Migration.CheckerFilterProjection
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment
open Source HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def Edge (graph i j : (V).Domain) := Formula.Realize (V).mem (graph ::: i ::: j ::: Fin.elim0) (GraphSyntax.edge 0 1 2)

theorem edge_at {m} (v : Fin m → (V).Domain) (g i j : Fin m) :
    Formula.Realize (V).mem v (GraphSyntax.edge g i j) ↔ Edge (M := M) (v g) (v i) (v j) := by
  let r : Fin 3 → Fin m := g ::: i ::: j ::: Fin.elim0
  have eq := GraphSyntax.edge_rename (0 : Fin 3) 1 2 r
  change _ = GraphSyntax.edge g i j at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Edge,map_cons,map_nil]

/-- Every edge of the actual numerical index map preserves the term field. -/
def Reads (w a A graph wide narrow : (V).Domain) :=
  ∀ i j t, Edge (M := M) graph i j → (V).mem i a ∧ (V).mem j A ∧
    (Field (M := M) w narrow i t ↔ Field (M := M) w wide j t)

include hM in
theorem column_reads {m} (v : Fin m → (V).Domain) (w a A z b graph T : Fin m)
    (col : ForcingSchemaSeparation.Column (SourceInterpretation.valuation (V).mem v) w a A z b graph T)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (ix : Formula.Realize (V).mem v (SyntaxIndexMapSyntax.indexMap w graph a A)) :
    Reads (M := M) (v w) (v a) (v A) (v graph) (v T) (v col.direct) := by
  intro i j t edge
  let e := i ::: j ::: t ::: v
  let r := fun k : Fin m => k.succ.succ.succ
  let Γ := SourceInterpretation.valuation (V).mem e
  let zf := SourceInterpretation.zf hM e
  have move {p : Formula m} (pr : Derives (SourceInterpretation.valuation (V).mem v) p) : Derives Γ (p.rename r) :=
    .hyp (CheckerAtomReading.move r (fun _ => rfl) (SourceInterpretation.read v pr))
  have atMap : Derives Γ (SyntaxIndexMapSyntax.indexMap (r w) (r graph) (r a) (r A)) :=
    of_eq (SyntaxIndexMapSyntax.indexMap_rename _ _ _ _ r) (move (.hyp ix))
  have atEdge : Derives Γ (GraphSyntax.edge (r graph) 0 1) := .hyp ((edge_at e (r graph) 0 1).mpr edge)
  have hw : Derives Γ (OmegaSyntax.omega (r w)) := .hyp ((ConstructibleParameters.omega_at _ e (r w)).mpr ow)
  have src := SyntaxIndexMapSyntax.edge_source zf (r w) (r graph) (r a) (r A) 0 1 atMap atEdge
  have dst := SyntaxIndexMapSyntax.edge_target (r w) (r graph) (r a) (r A) 0 1 atMap atEdge
  have eq := (col.map r move).field_iff zf 0 1 2 hw
    (StructuralListTraceOrder.member_member zf _ _ _ hw (.conjL (.conjL atMap)) src)
    (StructuralListTraceOrder.member_member zf _ _ _ hw (.conjR (.conjL atMap)) dst) atEdge
  have sides := SourceInterpretation.read e eq
  exact ⟨SourceInterpretation.read e src,SourceInterpretation.read e dst,
    fun h => (field_at e (r w) (r T) 1 2).mp (sides.1 ((field_at e (r w) (r col.direct) 0 2).mpr h)),
    fun h => (field_at e (r w) (r col.direct) 0 2).mp (sides.2 ((field_at e (r w) (r T) 1 2).mpr h))⟩

private def groundData {m} (w z a A f b graph T S raw out : Fin m) (x : Fin 4 → Fin m) : Formula m :=
  (ForcingSchemaSeparation.projectedColumn w a A z b graph T (x 0) (x 1) (x 2) (x 3)).conj
    (substituted w (x 0) S a f z b raw out)

private theorem ground_map {m l} (w z a A f b graph T S raw out : Fin m) (x : Fin 4 → Fin m) (r : Fin m → Fin l) :
    (groundData w z a A f b graph T S raw out x).rename r =
      groundData (r w) (r z) (r a) (r A) (r f) (r b) (r graph) (r T) (r S) (r raw) (r out) (r ∘ x) := by
  simp only [groundData,Source.Formula.rename,ForcingSchemaSeparation.projectedColumn_rename,substituted_rename,Function.comp_apply]

private theorem ground_data {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (w z a A f b graph J I T S raw wide out : Fin m) (hw : Derives Γ (OmegaSyntax.omega w))
    (enc : Derives Γ (SyntaxMapCodeSyntax.encoded w graph a A J)) (idc : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f I))
    (ren : Derives Γ (SyntaxRenameJudgmentSyntax.renamed w J I a f A f raw wide))
    (run : Derives Γ (substituted w T S A f z b wide out)) :
    Derives Γ (existsMany 4 (groundData (old 4 w) (old 4 z) (old 4 a) (old 4 A) (old 4 f) (old 4 b) (old 4 graph)
      (old 4 T) (old 4 S) (old 4 raw) (old 4 out) (slot 4))) := by
  have table := Derives.conjL (.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ run))
  refine ForcingSchemaSeparation.with_projected_column zf w a A z b graph T hw (.conjR enc) table _ ?_
  intro l Δ r compact top assigned g zf₁ move projection
  let col : ForcingSchemaSeparation.Column Δ (r w) (r a) (r A) (r z) (r b) (r graph) (r T) :=
    ⟨compact,top,assigned,g,projection⟩
  have identity := of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ r) (move idc)
  refine NativeProofQuotation.eliminate_objects zf₁ 1 (fun s y =>
    (SyntaxMapCodeSyntax.encoded (s (r w)) (y 0) (s (r f)) (s (r f)) (s (r I))).conj
      (SyntaxRenameTermIdentity.diagonal (y 0))) identity _ ?_
  intro k Θ s y zf₂ lift bg
  let e := s ∘ r
  have keep {p : Formula m} (pr : Derives Γ p) := of_eq (SourceAlgebra.rename_comp p r s) (lift (move pr))
  have column := col.map s lift
  have direct := ForcingQueryComposition.separation_direct_schema_query zf₂ (e w) (e z) (e a) (e A) (e f) (e b)
    (e graph) (e J) (e I) (y 0) (e T) (e S) (e raw) (e wide) (e out) column
    (of_eq (OmegaSyntax.omega_rename _ e) (keep hw)) (of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ e) (keep enc))
    (.conjL bg) (.conjR bg) (of_eq (SyntaxRenameJudgmentSyntax.renamed_rename _ _ _ _ _ _ _ _ _ e) (keep ren))
    (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ e) (keep run))
  rw [SourceAlgebra.rename_comp]
  change Derives Θ ((existsMany 4 _).rename e)
  simp only [existsMany_rename,ground_map,lift_old,Function.comp_def,lift_slot]
  let coords : Fin 4 → Fin k := column.direct ::: column.top ::: column.assigned ::: column.graph ::: Fin.elim0
  apply HornBinderRules.intro_many 4 _ coords
  rw [ground_map]
  simp only [assign_old,Function.comp_def,assign_slot]
  exact .conjI column.data direct

include hM in
/-- Undo the actual bound renaming of either leaf at a separation candidate.
The output code and the entire free column are the ones used at that candidate. -/
theorem at_free_scope {m} (v : Fin m → (V).Domain) (w z a A f b graph J I T S raw wide out : Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (enc : Formula.Realize (V).mem v (SyntaxMapCodeSyntax.encoded w graph a A J))
    (idc : Formula.Realize (V).mem v (SyntaxIdentityMapSyntax.identityCode w f I))
    (ren : Formula.Realize (V).mem v (SyntaxRenameJudgmentSyntax.renamed w J I a f A f raw wide))
    (query : Mixed (M := M) (v w) (v T) (v S) (v A) (v f) (v z) (v b) (v wide) (v out)) :
    ∃ U, Mixed (M := M) (v w) U (v S) (v a) (v f) (v z) (v b) (v raw) (v out) ∧
      Reads (M := M) (v w) (v a) (v A) (v graph) (v T) U := by
  let r := @old m 4
  let x := @slot m 4
  obtain ⟨e,keep,data⟩ := CheckerAtomReading.unpack 4 (SourceInterpretation.read v (ground_data (SourceInterpretation.zf hM v)
    w z a A f b graph J I T S raw wide out (.hyp ((ConstructibleParameters.omega_at _ v w).mpr ow))
    (.hyp enc) (.hyp idc) (.hyp ren) (.hyp ((mixed_at v w T S A f z b wide out).mpr query))))
  let col : ForcingSchemaSeparation.Column (SourceInterpretation.valuation (V).mem e) (r w) (r a) (r A) (r z) (r b) (r graph) (r T) :=
    ⟨x 0,x 1,x 2,x 3,.hyp data.1⟩
  have kept (j : Fin m) : e (r j) = v j := keep j
  have ix := CheckerAtomReading.move (e := e) r kept enc
  rw [SyntaxMapCodeSyntax.encoded_rename] at ix
  have fields := column_reads hM e (r w) (r a) (r A) (r z) (r b) (r graph) (r T) col (by rw [kept]; exact ow) ix.2
  have run := (mixed_at e (r w) (x 0) (r S) (r a) (r f) (r z) (r b) (r raw) (r out)).mp data.2
  simp only [kept] at fields run
  exact ⟨e (x 0),run,fields⟩

include hM in
/-- Undo the actual bound renaming of either leaf at a separation candidate.
The output code and the entire free column are the ones used at that candidate. -/
theorem ground {m} (v : Fin m → (V).Domain) (w z a A b graph J I T S raw wide out : Fin m)
    (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (enc : Formula.Realize (V).mem v (SyntaxMapCodeSyntax.encoded w graph a A J))
    (idc : Formula.Realize (V).mem v (SyntaxIdentityMapSyntax.identityCode w z I))
    (ren : Formula.Realize (V).mem v (SyntaxRenameJudgmentSyntax.renamed w J I a z A z raw wide))
    (query : Mixed (M := M) (v w) (v T) (v S) (v A) (v z) (v z) (v b) (v wide) (v out)) :
    ∃ U, Mixed (M := M) (v w) U (v S) (v a) (v z) (v z) (v b) (v raw) (v out) ∧
      Reads (M := M) (v w) (v a) (v A) (v graph) (v T) U :=
  at_free_scope hM v w z a A z b graph J I T S raw wide out ow enc idc ren query

open ForcingSeparationPoint
open CheckerNamedOpening (Direct prefixNames)

include hM in
private theorem prefix_edges {m} (v : Fin m → (V).Domain) (z g : Fin m)
    (layout : Formula.Realize (V).mem v (FilterWitness.fixedPrefix z g)) :
    ∃ one two, (V).SuccessorOf one (v z) ∧ (V).SuccessorOf two one ∧
      Edge (M := M) (v g) (v z) (v z) ∧ Edge (M := M) (v g) one one ∧ Edge (M := M) (v g) two two := by
  let r := @old m 2
  let x := @slot m 2
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 2 layout
  have kept (i : Fin m) : e (r i) = v i := keep i
  have s₁ := (HenkinRebase.succ_at hM e (x 0) (r z)).mp row.1
  have s₂ := (HenkinRebase.succ_at hM e (x 1) (x 0)).mp row.2.1
  have at0 := (edge_at e (r g) (r z) (r z)).mp row.2.2.1
  have at1 := (edge_at e (r g) (x 0) (x 0)).mp row.2.2.2.1
  have at2 := (edge_at e (r g) (x 1) (x 1)).mp row.2.2.2.2
  simp only [kept] at s₁ at0 at1 at2
  exact ⟨e (x 0),e (x 1),s₁,s₂,at0,at1,at2⟩

include hM in
private theorem tail_edge {m} (v : Fin m → (V).Domain) (scope g : Fin m)
    (layout : Formula.Realize (V).mem v (FilterWitness.tailLayout scope g))
    {i₀ i₁ i₂ i₃ i₄ i₅} (member : (V).mem i₃ (v scope)) (s₁ : (V).SuccessorOf i₁ i₀) (s₂ : (V).SuccessorOf i₂ i₁)
    (s₃ : (V).SuccessorOf i₃ i₂) (s₄ : (V).SuccessorOf i₄ i₃) (s₅ : (V).SuccessorOf i₅ i₄) :
    Edge (M := M) (v g) i₃ i₅ := by
  let e := i₀ ::: i₁ ::: i₂ ::: i₃ ::: i₄ ::: i₅ ::: v
  let r := fun j : Fin m => j.succ.succ.succ.succ.succ.succ
  let ix : Fin 6 → Fin (m+6) := 0 ::: 1 ::: 2 ::: 3 ::: 4 ::: 5 ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem e
  have carry := CheckerAtomReading.move (e := e) r (fun _ => rfl) layout
  rw [FilterWitness.tailLayout_rename] at carry
  have chain : Derives Γ (SchemaIndexSyntax.chain (ix 0) (fun i : Fin 4 => ix i.succ.castSucc)) :=
    .hyp ⟨(HenkinRebase.succ_at hM e 1 0).mpr s₁,(HenkinRebase.succ_at hM e 2 1).mpr s₂,
      (HenkinRebase.succ_at hM e 3 2).mpr s₃,(HenkinRebase.succ_at hM e 4 3).mpr s₄⟩
  exact (edge_at e (r g) 3 5).mp (SourceInterpretation.read e (FilterWitness.tail_edge_at ix
    (Γ := Γ) (.hyp carry) (.hyp member) chain (.hyp ((HenkinRebase.succ_at hM e 5 4).mpr s₅))))

include hM in
private theorem name_edge {m} (v : Fin m → (V).Domain) (z scope g : Fin m)
    (fixed : Formula.Realize (V).mem v (FilterWitness.fixedPrefix z g))
    (tail : Formula.Realize (V).mem v (FilterWitness.tailLayout scope g))
    {child cond pair set prod seed i c} (hi : (V).mem i (v scope))
    (short : prefixNames (M := M) (v z) seed [child,cond,pair] i c) :
    ∃ j, Edge (M := M) (v g) i j ∧ prefixNames (M := M) (v z) seed [child,cond,pair,set,prod] j c := by
  obtain ⟨one,two,s₁,s₂,e₀,e₁,e₂⟩ := prefix_edges hM v z g fixed
  have uniq {a u t : (V).Domain} (sa : (V).SuccessorOf u a) (sb : (V).SuccessorOf t a) : u = t :=
    (ModelTransfer.extensionality hM).eq_of_same_members _ _ (fun x => (sa x).trans (sb x).symm)
  rcases short with ⟨eq,hc⟩ | ⟨j,sj,atJ⟩
  · subst i
    exact ⟨v z,e₀,Or.inl ⟨rfl,hc⟩⟩
  rcases atJ with ⟨eq,hc⟩ | ⟨k,sk,atK⟩
  · subst j
    obtain rfl := uniq sj s₁
    exact ⟨i,e₁,Or.inr ⟨v z,sj,Or.inl ⟨rfl,hc⟩⟩⟩
  rcases atK with ⟨eq,hc⟩ | ⟨l,sl,atL⟩
  · subst k
    obtain rfl := uniq sk s₁
    obtain rfl := uniq sj s₂
    exact ⟨i,e₂,Or.inr ⟨j,sj,Or.inr ⟨v z,sk,Or.inl ⟨rfl,hc⟩⟩⟩⟩
  obtain ⟨next,s₄⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) i
  obtain ⟨last,s₅⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) next
  exact ⟨last,tail_edge hM v scope g tail hi sl sk sj s₄ s₅,
    Or.inr ⟨next,s₅,Or.inr ⟨i,s₄,Or.inr ⟨j,sj,Or.inr ⟨k,sk,Or.inr ⟨l,sl,atL⟩⟩⟩⟩⟩⟩

include hM in
/-- The two extra schema cells for the filter and product disappear under
the actual ground map. The child, condition, pair and every internal
parameter stay at the positions of the original filter, for either leaf. -/
theorem leaf {m} (v : Fin m → (V).Domain) (w z ar pred scope guard body : Fin m) (x : Fin 11 → Fin m)
    (force : Bool) {b out child cond pair set prod seed free} (ow : ConstructibleParameters.omegaValue (V).mem (v w))
    (prog : Formula.Realize (V).mem v (FilterWitness.program w z ar pred scope guard body x))
    (query : Direct (M := M) (v w) (v z) (v (x 6)) (v z) b (v (x (if force then 3 else 2))) out
      (prefixNames (M := M) (v z) seed [child,cond,pair,set,prod]) free) :
    Direct (M := M) (v w) (v z) (v scope) (v z) b (v (if force then body else guard)) out
      (prefixNames (M := M) (v z) seed [child,cond,pair]) free := by
  obtain ⟨D,S,mix,wide,freeCol⟩ := query
  let e := b ::: D ::: S ::: out ::: v
  let r := fun j : Fin m => j.succ.succ.succ.succ
  let y := r ∘ x
  have program := CheckerAtomReading.move (e := e) r (fun _ => rfl) prog
  rw [FilterWitness.program_rename] at program
  have data := program.2.2.2.2
  have ren : Formula.Realize (V).mem e (SyntaxRenameJudgmentSyntax.renamed (r w) (y 9) (y 10) (y 7) (r z) (y 6) (r z)
      (r (if force then body else guard)) (y (if force then 3 else 2))) := by
    cases force
    · exact data.2.2.1
    · exact data.2.2.2.1
  obtain ⟨U,direct,reads⟩ := ground hM e (r w) (r z) (y 7) (y 6) 0 (y 8) (y 9) (y 10) 1 2
    (r (if force then body else guard)) (y (if force then 3 else 2)) 3 ow data.1 data.2.1 ren mix
  have layout := prog.2.2.2.2.2.2.2.2
  have eq : v (x 7) = v scope := layout.2.1
  change Mixed (M := M) (v w) U S (v (x 7)) (v z) (v z) b (v (if force then body else guard)) out at direct
  rw [eq] at direct
  refine ⟨U,S,direct,?_,freeCol⟩
  intro i hi c cw name
  obtain ⟨j,atEdge,oldName⟩ := name_edge hM v z (x 7) (x 8) layout.1 layout.2.2 (eq.symm ▸ hi) name
  have inside := (reads i j (v z) atEdge).2.1
  obtain ⟨t,field,nt⟩ := wide j inside c cw oldName
  exact ⟨t,(reads i j t atEdge).2.2.mpr field,nt⟩

end PPAC.Migration.CheckerFilterProjection
