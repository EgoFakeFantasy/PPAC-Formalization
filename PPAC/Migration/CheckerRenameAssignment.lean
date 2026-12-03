import PPAC.Migration.CheckerSchemaShell
import PPAC.Migration.CheckerFilterProjection
import PPAC.Migration.Internal.SyntaxIndexLiftEdges

namespace PPAC.Migration.CheckerRenameAssignment
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinIndex CheckerFilterProjection
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

/-- At the two actual scopes, every occupied source position has its original
graph image and the same class at the corresponding target position. -/
def Aligned (w a c g t u : (V).Domain) :=
  ∀ p, (V).mem p a → ∀ i, Index (M := M) w p a i → ∀ X, (V).PairMember I p X t →
    ∃ j q, Edge (M := M) g i j ∧ (V).mem q c ∧ Index (M := M) w q c j ∧ (V).PairMember I q X u

/-- Inserting a variable in the target preserves every old physical position.
Its de Bruijn index increases even for a nonstandard internal scope. -/
theorem insert {w a b c g t u Y}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w)
    (su : (V).SuccessorOf b a) (put : SetTheory.Internal.Senv_update_d I t a Y u)
    (edges : ∀ i j, (V).mem i a → (V).SuccessorOf j i → Edge (M := M) g i j)
    (same : ∀ p X, (V).mem p a → (V).PairMember I p X c → (V).PairMember I p X t) :
    Aligned hM w a b g c u := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  intro p pa i idx X hit
  have pw := (hw.isOrdinal zf).transitive a aw p pa
  obtain ⟨j,sj,jw⟩ := hw.1.2 i idx.1
  have ne : p ≠ a := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) a (e ▸ pa)
  exact ⟨j,p,edges i j (bound hM ow pw idx) sj,(su p).mpr (Or.inl pa),
    HenkinIndex.next hM ow pw aw jw su sj idx,(put.2 p X).mpr (Or.inr ⟨ne,same p X pa hit⟩)⟩

/-- A genuine quantifier binds the same class in both assignments; the two
advanced columns are the zero/successor clauses of the original lifted map. -/
theorem under_binder {w z a c A C r g t u T U Y}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ x, ¬ (V).mem x z)
    (aw : (V).mem a w) (cw : (V).mem c w) (sa : (V).SuccessorOf A a) (sc : (V).SuccessorOf C c)
    (aligned : Aligned hM w a c r t u) (left : SetTheory.Internal.Senv_update_d I t a Y T)
    (right : SetTheory.Internal.Senv_update_d I u c Y U)
    (zero : Edge (M := M) g z z)
    (shift : ∀ i j k l, (V).mem i a → (V).SuccessorOf k i → (V).SuccessorOf l j →
      Edge (M := M) r i j → Edge (M := M) g k l) :
    Aligned hM w A C g T U := by
  let zf := ModelTransfer.project_models_iff.mp hM
  let hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  intro p pa k idx X hit
  rcases (sa p).mp pa with old | atEnd
  · have pw := (hw.isOrdinal zf).transitive a aw p old
    have ne : p ≠ a := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) a (e ▸ old)
    obtain ⟨i,ip⟩ := exists_index hM ow aw old
    obtain ⟨k',sk,kw⟩ := hw.1.2 i ip.1
    obtain rfl := HenkinIndex.unique hM ow pw idx (HenkinIndex.next hM ow pw aw kw sa sk ip)
    obtain ⟨j,q,edge,qc,jq,qx⟩ := aligned p old i ip X
      (((left.2 p X).mp hit).elim (fun h => False.elim (ne h.1)) And.right)
    obtain ⟨l,sl,lw⟩ := hw.1.2 j jq.1
    have nq : q ≠ c := fun e => KP.mem_irrefl_d (ZF.modelsKP zf) c (e ▸ qc)
    exact ⟨l,q,shift i j _ l (bound hM ow pw ip) sk sl edge,(sc q).mpr (Or.inl qc),
      HenkinIndex.next hM ow ((hw.isOrdinal zf).transitive c cw q qc) cw lw sc sl jq,
      (right.2 q X).mpr (Or.inr ⟨nq,qx⟩)⟩
  · obtain rfl := zf.1.eq_of_same_members p a atEnd
    obtain rfl := HenkinIndex.unique hM ow aw idx (at_birth hM ow ez aw sa)
    have xy : X = Y := ((left.2 p X).mp hit).elim And.right (fun h => False.elim (h.1 rfl))
    exact ⟨_,c,zero,sc.predecessor_mem,at_birth hM ow ez cw sc,(right.2 c X).mpr (Or.inl ⟨rfl,xy⟩)⟩

/-- Discharge both column clauses directly from the input graph of the native
rename checker. Its domain and values are quantified in the ambient model. -/
theorem lifted {n} (v : Fin n → (V).Domain) (w r a c A C g : Fin n) {z t u T U Y}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x z)
    (raw : Source.Formula.Realize (V).mem v (SyntaxIndexLiftSyntax.lifted w r a c A C g))
    (aligned : Aligned hM (v w) (v a) (v c) (v r) t u)
    (left : SetTheory.Internal.Senv_update_d I t (v a) Y T) (right : SetTheory.Internal.Senv_update_d I u (v c) Y U) :
    Aligned hM (v w) (v A) (v C) (v g) T U := by
  let Γ := SourceInterpretation.valuation (V).mem v
  have hh : Source.Derives Γ (SyntaxIndexLiftSyntax.lifted w r a c A C g) := .hyp raw
  have hw : Source.Derives Γ (OmegaSyntax.omega w) := .hyp ((ConstructibleParameters.omega_at _ v w).mpr ow)
  have law := SourceInterpretation.read v (SyntaxIndexLiftEdges.all_edges (SourceInterpretation.zf hM v) w r a c A C g hw hh)
  have edges (i j : (V).Domain) := law i j
  let vv (i j : (V).Domain) := Fin.lastCases (motive := fun _ => (V).Domain) j (Fin.lastCases (motive := fun _ => (V).Domain) i v)
  let old (s : Fin n) := s.castSucc.castSucc
  let x := (Fin.last n).castSucc
  let y := Fin.last (n+1)
  have edge (i j : (V).Domain) (value : Source.Formula.Realize (V).mem (vv i j) (SyntaxIndexLiftSyntax.value (old r) (old a) x y)) :
      Edge (M := M) (v g) i j := by
    simpa only [vv,old,x,y,Fin.lastCases_castSucc,Fin.lastCases_last] using
      (edge_at (vv i j) (old g) x y).mp ((edges i j).2 value)
  apply under_binder hM ow ez raw.1.1.1 raw.1.1.2
    ((HenkinRebase.succ_at hM v A a).mp raw.2.1) ((HenkinRebase.succ_at hM v C c).mp raw.2.2.1) aligned left right
  · apply edge z z
    left
    simp only [OmegaSyntax.empty,Source.Formula.Realize,vv,x,y,Fin.lastCases_castSucc,Fin.lastCases_last]
    exact ⟨ez,ez⟩
  · intro i j k l ia sk sl hit
    apply edge k l
    right
    let e := Fin.lastCases (motive := fun _ => (V).Domain) j (Fin.lastCases (motive := fun _ => (V).Domain) i (vv k l))
    refine ⟨i,j,⟨?_,?_⟩,?_,?_⟩
    · simpa only [Source.Formula.Realize,vv,old,Fin.lastCases_castSucc,Fin.lastCases_last] using ia
    · apply (edge_at e (old r).castSucc.castSucc (Fin.last (n+2)).castSucc (Fin.last (n+3))).mpr
      simpa only [e,vv,old,Fin.lastCases_castSucc,Fin.lastCases_last] using hit
    · apply (HenkinRebase.succ_at hM e x.castSucc.castSucc (Fin.last (n+2)).castSucc).mpr
      simpa only [e,vv,x,Fin.lastCases_castSucc,Fin.lastCases_last] using sk
    · apply (HenkinRebase.succ_at hM e y.castSucc.castSucc (Fin.last (n+3))).mpr
      simpa only [e,vv,y,Fin.lastCases_castSucc,Fin.lastCases_last] using sl

end PPAC.Migration.CheckerRenameAssignment
