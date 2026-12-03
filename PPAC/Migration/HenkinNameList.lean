import PPAC.Migration.HenkinGroundTruth
import PPAC.Migration.Internal.SyntaxMixedImageCodeExistence
import PPAC.Migration.ForcingConditionGraphs

namespace PPAC.Migration.HenkinNameList
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private theorem scope {w z f K} (hw : (V).IsOmega w) (zw : (V).mem z w)
    (names : ∀ a, (V).mem a K → (V).mem a w) (fn : (V).IsSetFunctionFromTo I f w K) :
    ∀ n, (V).mem n w → ∃ b, (V).mem b w ∧ ∀ i, (V).mem i n → ∀ a, (V).PairMember I i a f → (V).mem a b := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let prop (n : (V).Domain) := ∃ b, (V).mem b w ∧ ∀ i, (V).mem i n → ∀ a, (V).PairMember I i a f → (V).mem a b
  let env : Env V 2 := (⟨fun _ => w,fun _ => w⟩ : Env V 1).push f
  let test : Project.UnarySchema 2 := ⟨.existsMem (.bound 2) (.forallMem (.bound 1) (.forallE
    (.imp (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound 4))
      (.mem .newest (.bound 2))))),by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  apply hw.induction prop
  · obtain ⟨S,cut⟩ := ZF.separation_exists_d zf test env w
    refine ⟨S,fun i => (cut i).trans (and_congr Iff.rfl ?_)⟩
    simp only [test,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_forallMem_iff,
      Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_orderedPairMem_iff I,
      Project.Formula.satisfies_mem_iff]
    rfl
  · intro e empty
    exact ⟨z,zw,fun i hi => False.elim (empty i hi)⟩
  · rintro i iw ⟨bound,bw,old⟩ j sj
    obtain ⟨a,ak,edge⟩ := fn.2.2 i iw
    let aw := names a ak
    obtain ⟨s,sa,sw⟩ := hw.1.2 a aw
    have self : (V).mem a s := (sa a).mpr (Or.inr fun _ => Iff.rfl)
    have merge {b} (hb : (V).mem b w) (past : ∀ x, (V).mem x bound → (V).mem x b) (last_ : (V).mem a b) : prop j := by
      refine ⟨b,hb,?_⟩
      intro k hk x ex
      rcases (sj k).mp hk with lt | eq
      · exact past _ (old k lt x ex)
      · obtain rfl := zf.1.eq_of_same_members k i eq
        exact (fn.1.2 _ _ _ ex edge).symm ▸ last_
    rcases (hw.isOrdinal zf).wellOrder.linear.compare bound bw s sw with eq | lt | gt
    · exact merge sw (fun x hx => (eq x).mp hx) self
    · exact merge sw (fun x hx => (hw.members_areOrdinals zf s sw).transitive bound lt x hx) self
    · exact merge bw (fun _ h => h) ((hw.members_areOrdinals zf bound bw).transitive s gt a self)

def Terms (w z b n list : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: z ::: b ::: n ::: list ::: Fin.elim0) (SyntaxMixedImageCodeSyntax.termList 0 3 1 2 4)

def Field (w list i t : (V).Domain) := Source.Formula.Realize (V).mem (w ::: list ::: i ::: t ::: Fin.elim0)
  (StructuralListFieldSyntax.field 0 1 2 3)

theorem terms_at {m} (v : Fin m → (V).Domain) (w z b n list : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxMixedImageCodeSyntax.termList w n z b list) ↔
      Terms (M := M) (v w) (v z) (v b) (v n) (v list) := by
  let r : Fin 5 → Fin m := w ::: z ::: b ::: n ::: list ::: Fin.elim0
  have e := SyntaxMixedImageCodeSyntax.termList_rename (0 : Fin 5) 3 1 2 4 r
  change _ = SyntaxMixedImageCodeSyntax.termList w n z b list at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Terms,map_cons,map_nil]

set_option maxHeartbeats 900000 in
private theorem encode {w z b n f K} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (zw : (V).mem z w) (bw : (V).mem b w) (nw : (V).mem n w) (hw : (V).IsOmega w)
    (fn : (V).IsSetFunctionFromTo I f w K) (bound : ∀ i, (V).mem i n → ∀ a, (V).PairMember I i a f → (V).mem a b) :
    ∃ list, Terms (M := M) w z b n list ∧ ∀ i, (V).mem i n → ∀ t, Field (M := M) w list i t ↔
      ∃ a, (V).PairMember I i a f ∧ NameTerm (M := M) w a b t := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let env : Env V 3 := ((⟨fun _ => w,fun _ => w⟩ : Env V 1).push b).push f
  let φ : Project.BinarySchema 3 := ⟨.existsE (.conj
    (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 2) .newest (.bound 3))
    (HenkinAtoms.name_m 5 0 4 1)),by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  have read (i t : (V).Domain) : φ.denote env i t ↔ ∃ a, (V).PairMember I i a f ∧ NameTerm (M := M) w a b t := by
    simp only [φ,Project.BinarySchema.denote,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_orderedPairMem_iff I,name_at hM]
    rfl
  have inside {i a} (hi : (V).mem i n) (edge : (V).PairMember I i a f) := (hw.isOrdinal zf).transitive b bw a (bound i hi a edge)
  have typeOf {i t} (hi : (V).mem i n) (h : φ.denote env i t) : Term (M := M) w z b t := by
    obtain ⟨a,edge,named⟩ := (read i t).mp h
    exact name_typed hM ow zw bw (inside hi edge) named
  obtain ⟨G,hf,edges⟩ := ZF.exists_setFunctionFromTo_of_denote (target := w) zf I φ env (source := n) (by
    intro i hi
    obtain ⟨a,_,edge⟩ := fn.2.2 i ((hw.isOrdinal zf).transitive n nw i hi)
    obtain ⟨t,nt⟩ := name_exists hM ow bw (bound i hi a edge)
    exact ⟨t,(read i t).mpr ⟨a,edge,nt⟩⟩) (by
    intro i hi t u ht hu
    obtain ⟨a,ea,nt⟩ := (read i t).mp ht
    obtain ⟨a',ea',nu⟩ := (read i u).mp hu
    obtain rfl := fn.1.2 _ _ _ ea ea'
    exact name_unique hM ow (inside hi ea) nt nu) (by
    intro i t hi ht
    let v : Fin 4 → (V).Domain := w ::: z ::: b ::: t ::: Fin.elim0
    exact SourceInterpretation.read v (SyntaxTerms.range (SourceInterpretation.zf hM v) 0 1 2 3
      (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((term_at v 0 1 2 3).mpr (typeOf hi ht)))))
  let v : Fin 5 → (V).Domain := w ::: z ::: b ::: n ::: G ::: Fin.elim0
  have funAt : ForcingConditionGraphs.FunctionOn (M := M) n G := by
    constructor
    · intro pair h
      obtain ⟨i,t,code⟩ := hf.1.1 pair h
      exact ⟨i,t,hf.input_mem_of_pairMember ⟨pair,code,h⟩,code⟩
    · intro i hi
      obtain ⟨t,_,hit⟩ := hf.2.2 i hi
      exact ⟨t,hit,fun y hy => hf.1.2 i y t hy hit⟩
  have mapAt : Source.Formula.Realize (V).mem v (SyntaxTermImageSyntax.imageMap 0 4 3 1 2) := by
    refine ⟨nw,⟨zw,bw⟩,⟨?_,?_⟩,?_⟩
    · rw [← GraphSyntax.functionOn_original]
      exact (ForcingConditionGraphs.functionOn_semantics (M := M) v 3 4).mpr funAt
    · intro i t edge
      let u : Fin 7 → (V).Domain := Fin.lastCases t (Fin.lastCases (motive := fun _ => (V).Domain) i v)
      exact hf.output_mem_of_pairMember ((KuratowskiZF.source_edge (M := M) u (4 : Fin 5).castSucc.castSucc (Fin.last 5).castSucc (Fin.last 6)).mp edge)
    · intro i t edge
      let u : Fin 7 → (V).Domain := Fin.lastCases t (Fin.lastCases (motive := fun _ => (V).Domain) i v)
      have h := (edges i t).mp ((KuratowskiZF.source_edge (M := M) u (4 : Fin 5).castSucc.castSucc (Fin.last 5).castSucc (Fin.last 6)).mp edge)
      let up := fun j : Fin 5 => j.castSucc.castSucc
      exact (term_at u (up 0) (up 1) (up 2) (Fin.last 6)).mpr (typeOf h.1 h.2)
  obtain ⟨list,encoded⟩ := SourceInterpretation.read v (SyntaxMixedImageCodeExistence.exists_code (SourceInterpretation.zf hM v)
    0 4 3 1 2 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp mapAt))
  let e := Fin.lastCases (motive := fun _ => (V).Domain) list v
  let r := @Fin.castSucc 5
  let last_ := Fin.last 5
  have ht := SourceInterpretation.read e (SyntaxMixedImageCodeFields.term_list (r 0) (r 4) (r 3) (r 1) (r 2) last_ (.hyp encoded))
  refine ⟨list,(terms_at e (r 0) (r 1) (r 2) (r 3) last_).mp ht,?_⟩
  intro i hi t
  let u := i ::: t ::: e
  let j := fun k : Fin 6 => k.succ.succ
  have law := SyntaxMixedImageCodeFields.edges (j (r 0)) (j (r 4)) (j (r 3)) (j (r 1)) (j (r 2)) (j last_) 0 1
    (Γ := SourceInterpretation.valuation (V).mem u) (by
      apply Source.Derives.hyp
      unfold SourceInterpretation.valuation
      rw [← SyntaxMixedImageCodeSyntax.encoded_rename _ _ _ _ _ _ j,DefinableMinimaChoice.realize_rename]
      exact encoded)
  have atField := SourceInterpretation.read u law
  have edgeAt := KuratowskiZF.source_edge (M := M) u (j (r 4)) 0 1
  have fieldAt : Source.Formula.Realize (V).mem u (StructuralListFieldSyntax.field (j (r 0)) (j last_) 0 1) ↔
      Field (M := M) w list i t := by
    let slots : Fin 4 → Fin 8 := j (r 0) ::: j last_ ::: 0 ::: 1 ::: Fin.elim0
    have eq := StructuralListFieldSyntax.field_rename (0 : Fin 4) 1 2 3 slots
    change _ = StructuralListFieldSyntax.field (j (r 0)) (j last_) 0 1 at eq
    rw [← eq,DefinableMinimaChoice.realize_rename]
    simp only [slots,map_cons,map_nil,Field]
    rfl
  exact ⟨fun h => (read i t).mp (((edges i t).mp (edgeAt.mp (atField.2 ⟨hi,fieldAt.mpr h⟩))).2),
    fun h => fieldAt.mp ((atField.1 (edgeAt.mpr ((edges i t).mpr ⟨hi,(read i t).mpr h⟩))).2)⟩

/-- An internally finite prefix of a ground-name assignment has one reached
scope and one checked list of exactly those names, in index order. -/
theorem at_scope {w z F H P T X E R K B base seed f n} (d : HenkinCongruence.Data hM w z F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (initial : (V).PairMember I z base H) (label : HenkinTrajectory.Label (M := M) base z z seed)
    (fn : (V).IsSetFunctionFromTo I f w K) (nw : (V).mem n w) :
    ∃ b list nil, HenkinRelations.Reached hM H b ∧ Terms (M := M) w z b n list ∧ Terms (M := M) w z b z nil ∧
    ∀ i, (V).mem i n → ∀ t, Field (M := M) w list i t ↔ ∃ a, (V).PairMember I i a f ∧ NameTerm (M := M) w a b t := by
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  have names a ha := ((d.names a).mp ((quot.names a).mp ha).1).1
  obtain ⟨b,bw,below⟩ := scope hM hw d.zero_mem names fn n nw
  obtain ⟨list,typed,hit⟩ := encode hM d.omega d.zero_mem bw nw hw fn below
  obtain ⟨nil,empty,_⟩ := encode hM d.omega d.zero_mem bw d.zero_mem hw fn (fun i hi => False.elim (d.zero i hi))
  exact ⟨b,list,nil,HenkinGroundTruth.all_scopes hM d qf initial label b bw,typed,empty,hit⟩

/-- After a Separation witness has been chosen, its name and the original
parameter list can be read at a single later Henkin scope. -/
theorem with_domain {w z F H P T X E R K B base seed f n domain} (d : HenkinCongruence.Data hM w z F H P T X E R)
    (quot : HenkinQuotient.Presentation hM X E R K B) (qf : HenkinTrajectory.QuotedFalse (M := M) w F)
    (initial : (V).PairMember I z base H) (label : HenkinTrajectory.Label (M := M) base z z seed)
    (fn : (V).IsSetFunctionFromTo I f w K) (nw : (V).mem n w) (member : (V).mem domain K) :
    ∃ b list nil term, HenkinRelations.Reached hM H b ∧ NameTerm (M := M) w domain b term ∧ Term (M := M) w z b term ∧
      Terms (M := M) w z b n list ∧ Terms (M := M) w z b z nil ∧
      ∀ i, (V).mem i n → ∀ t, Field (M := M) w list i t ↔ ∃ a, (V).PairMember I i a f ∧ NameTerm (M := M) w a b t := by
  let zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 d.omega
  have natural a ha := ((d.names a).mp ((quot.names a).mp ha).1).1
  obtain ⟨k,kw,prior⟩ := scope hM hw d.zero_mem natural fn n nw
  obtain ⟨s,sd,sw⟩ := hw.1.2 domain (natural domain member)
  have bound : ∃ b, (V).mem b w ∧ (V).mem domain b ∧ ∀ t, (V).mem t k → (V).mem t b := by
    rcases (hw.isOrdinal zf).wellOrder.linear.compare k kw s sw with eq | lt | gt
    · exact ⟨s,sw,sd.predecessor_mem,fun t ht => (eq t).mp ht⟩
    · exact ⟨s,sw,sd.predecessor_mem,fun t ht => (hw.members_areOrdinals zf s sw).transitive k lt t ht⟩
    · exact ⟨k,kw,(hw.members_areOrdinals zf k kw).transitive s gt domain sd.predecessor_mem,fun _ ht => ht⟩
  obtain ⟨b,bw,db,up⟩ := bound
  obtain ⟨term,name⟩ := name_exists hM d.omega bw db
  obtain ⟨list,typed,hit⟩ := encode hM d.omega d.zero_mem bw nw hw fn (fun i hi a edge => up a (prior i hi a edge))
  obtain ⟨nil,empty,_⟩ := encode hM d.omega d.zero_mem bw d.zero_mem hw fn (fun i hi => False.elim (d.zero i hi))
  exact ⟨b,list,nil,term,HenkinGroundTruth.all_scopes hM d qf initial label b bw,name,
    name_typed hM d.omega d.zero_mem bw (natural domain member) name,typed,empty,hit⟩

end PPAC.Migration.HenkinNameList
