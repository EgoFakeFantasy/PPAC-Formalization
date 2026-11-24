import PPAC.Migration.ConstructibleSource
import PPAC.Migration.ForcingCodeSelection

namespace PPAC.Migration.ForcingSeparationTuple
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open YesMetaZFC.SetTheory SetTheory.Definitional.Project
set_option autoImplicit false
attribute [local implicit_reducible] SetTheory.signature FirstOrderSemantics.reduct

private def atLength {m} (n U : Term m) : Formula 1 m :=
  .forallE (.imp (Formula.isFunctionFromTo PureKuratowskiProject.convention .newest n.weaken U.weaken)
    (InnerModel.l_m .newest))

private theorem atLength_closed {m} (n U : Term m) (hn : n.freeSupport = []) (hu : U.freeSupport = []) :
    (atLength n U).FreeClosed := by
  simp -implicitDefEqProofs [atLength, Definitional.Formula.FreeClosed, Formula.isFunctionFromTo, Formula.isDomain, Formula.orderedPairMem, hn, hu]

variable {N : FirstOrder.Structure.{0,0,0,0} ℒ}
private abbrev model (N : FirstOrder.Structure.{0,0,0,0} ℒ) := FirstOrderSemantics.reduct N

private theorem atLength_at (h : FirstOrder.Theory.Models N nativeZF) {m} (ρ : SetTheory.Env (model N) m)
    (n U : Term m) : Formula.satisfies ρ (atLength n U) ↔ ∀ f,
    (model N).IsSetFunctionFromTo (KuratowskiZF.interpretation h) f (n.eval ρ) (U.eval ρ) →
      InnerModel.L_d (M := model N) f := by
  have hZF := ModelTransfer.project_models_iff.mp h
  simp only [atLength, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
    Formula.satisfies_isFunctionFromTo_iff (KuratowskiZF.interpretation h) hZF.1,
    InnerModel.l_sat_l (ZF.modelsKP hZF), Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

/-- Induction is on the source model's omega. Its induction property quantifies
over ambient graphs, so the parameter list can have nonstandard finite length. -/
theorem tuple_in_L (h : FirstOrder.Theory.Models N nativeZF) {w U : N.Carrier .set}
    (hw : (model N).IsOmega w) (hU : InnerModel.L_d (M := model N) U) :
    ∀ n, (model N).mem n w → ∀ f, (model N).IsSetFunctionFromTo (KuratowskiZF.interpretation h) f n U →
      InnerModel.L_d (M := model N) f := by
  let M := model N
  let I := KuratowskiZF.interpretation h
  let L := ConstructibleSource.model h
  let zf := ModelTransfer.project_models_iff.mp h
  let kp := ZF.models_kpi_l zf
  let hl := ConstructibleSource.model_zf h
  let il := KuratowskiZF.interpretation hl
  apply hw.induction (fun n => ∀ f, M.IsSetFunctionFromTo I f n U → InnerModel.L_d (M := M) f)
  · let ρ : SetTheory.Env M 1 := (InnerModel.jh_env_l U).push U
    let φ : UnarySchema 1 := ⟨atLength .newest (.bound 1), atLength_closed _ _ rfl rfl⟩
    obtain ⟨S, members⟩ := ZF.separation_exists_d zf φ ρ w
    exact ⟨S, fun n => (members n).trans (and_congr_right fun _ => atLength_at h (ρ.push n) .newest (.bound 1))⟩
  · intro n empty f fn
    apply InnerModel.l_ordinal_l kp (Structure.IsOrdinal.of_no_members ?_)
    intro z hz
    obtain ⟨i, y, code⟩ := fn.1.1 z hz
    exact empty i (fn.input_mem_of_pairMember ⟨z, code, hz⟩)
  · intro n hn ih next succ f fn
    obtain ⟨initial, cut⟩ := ZF.exists_restriction zf I f n
    let pre : L.Carrier .set := ⟨initial, ih initial (cut.isSetFunctionFromTo fn (fun i hi => (succ i).mpr (.inl hi)))⟩
    obtain ⟨last, hlast, edge⟩ := fn.2.2 n succ.predecessor_mem
    let d : L.Carrier .set := ⟨n, InnerModel.l_ordinal_l kp (hw.members_areOrdinals zf n hn)⟩
    let v : L.Carrier .set := ⟨last, InnerModel.l_transitive_l kp hU hlast⟩
    obtain ⟨p, hpair⟩ := il.total d v
    have code : I.Codes p.val n last := (InnerModel.l_kpair_iff_l kp p d v).mp hpair
    obtain ⟨g, insert⟩ := KP.exists_insert (ZF.modelsKP (ModelTransfer.project_models_iff.mp hl)) pre p
    have newmem (z : M.Domain) : M.mem z g.val ↔ M.mem z initial ∨ z = p.val := by
      constructor
      · intro hz
        let z' : L.Carrier .set := ⟨z, InnerModel.l_transitive_l kp g.property hz⟩
        exact ((insert z').mp hz).elim Or.inl (fun eq => Or.inr (congrArg Subtype.val eq))
      · rintro (hz | rfl)
        · let z' : L.Carrier .set := ⟨z, InnerModel.l_transitive_l kp pre.property hz⟩
          exact (insert z').mpr (.inl hz)
        · exact (insert p).mpr (.inr rfl)
    have same := zf.1.eq_of_same_members f g.val (fun z => by
      rw [newmem]
      constructor
      · intro hz
        obtain ⟨i, y, enc⟩ := fn.1.1 z hz
        have hit : M.PairMember I i y f := ⟨z, enc, hz⟩
        rcases (succ i).mp (fn.input_mem_of_pairMember hit) with hi | eq
        · exact .inl (cut.1.mem_iff_pairMember.mpr ⟨i, y, enc, (cut.2 i y).mpr ⟨hi, hit⟩⟩)
        · obtain rfl := zf.1.eq_of_same_members i n eq
          obtain rfl := fn.1.2 i y last hit edge
          exact .inr (I.unique enc code)
      · rintro (hz | rfl)
        · obtain ⟨i, y, enc, hit⟩ := cut.1.mem_iff_pairMember.mp hz
          exact fn.1.1.mem_iff_pairMember.mpr ⟨i, y, enc, ((cut.2 i y).mp hit).2⟩
        · exact fn.1.1.mem_iff_pairMember.mpr ⟨n, last, code, edge⟩)
    exact same.symm ▸ g.property


private theorem omega_in_L (h : FirstOrder.Theory.Models N nativeZF) (w : (ConstructibleSource.model h).Carrier .set)
    (hw : (model N).IsOmega w.val) : (model (ConstructibleSource.model h)).IsOmega w := by
  let kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp h)
  let inner := ConstructibleSource.model h
  let izf := ModelTransfer.project_models_iff.mp (ConstructibleSource.model_zf h)
  obtain ⟨a, ha, criterion⟩ := KPi.exists_omega_l kp
  obtain ⟨b, hb, innerCriterion⟩ := KPi.exists_omega_l (ZF.models_kpi_l izf)
  have same := (ModelTransfer.extensionality h).eq_of_same_members w.val a (fun i =>
    ⟨hw.2 a ha.1 i, ha.2 w.val hw.1 i⟩)
  have eq := izf.1.eq_of_same_members w b (fun i => by
    let ρ : SetTheory.Env (model inner) 1 := (InnerModel.jh_env_l i).push i
    have down := (KP.n0_sat_l izf.1 ρ .newest).symm.trans
      ((InnerModel.l_model_delta_l kp (KP.n0_delta_l .newest) ρ).trans
        (KP.n0_sat_l (ModelTransfer.extensionality h) _ .newest))
    change (model N).mem i.val w.val ↔ _
    rw [same, criterion, innerCriterion]
    exact down.symm)
  exact eq.symm ▸ hb

private theorem function_in_L (h : FirstOrder.Theory.Models N nativeZF)
    (f n U : (ConstructibleSource.model h).Carrier .set)
    (fn : (model N).IsSetFunctionFromTo (KuratowskiZF.interpretation h) f.val n.val U.val) :
    (model (ConstructibleSource.model h)).IsSetFunctionFromTo
      (KuratowskiZF.interpretation (ConstructibleSource.model_zf h)) f n U := by
  let L := ConstructibleSource.model h
  let kp := ZF.models_kpi_l (ModelTransfer.project_models_iff.mp h)
  let I := KuratowskiZF.interpretation h
  let J := KuratowskiZF.interpretation (ConstructibleSource.model_zf h)
  have edges (i v : L.Carrier .set) : (model L).PairMember J i v f ↔ (model N).PairMember I i.val v.val f.val := by
    constructor
    · rintro ⟨p, enc, hit⟩
      exact ⟨p.val, (InnerModel.l_kpair_iff_l kp p i v).mp enc, hit⟩
    · rintro ⟨p, enc, hit⟩
      let pair : L.Carrier .set := ⟨p, InnerModel.l_transitive_l kp f.property hit⟩
      exact ⟨pair, (InnerModel.l_kpair_iff_l kp pair i v).mpr enc, hit⟩
  have total (i : L.Carrier .set) (hi : (model L).mem i n) : ∃ v, (model L).mem v U ∧ (model L).PairMember J i v f := by
    obtain ⟨v, hv, e⟩ := fn.2.2 i.val hi
    let v' : L.Carrier .set := ⟨v, InnerModel.l_transitive_l kp U.property hv⟩
    exact ⟨v', hv, (edges i v').mpr e⟩
  refine ⟨⟨?_, fun i x y hx hy => Subtype.ext (fn.1.2 _ _ _ ((edges i x).mp hx) ((edges i y).mp hy))⟩,
    fun i => ⟨fun hi => (total i hi).imp (fun _ => And.right), ?_⟩, total⟩
  · intro p hp
    obtain ⟨i, v, enc⟩ := fn.1.1 p.val hp
    have e : (model N).PairMember I i v f.val := ⟨p.val, enc, hp⟩
    let i' : L.Carrier .set := ⟨i, InnerModel.l_transitive_l kp n.property (fn.input_mem_of_pairMember e)⟩
    let v' : L.Carrier .set := ⟨v, InnerModel.l_transitive_l kp U.property (fn.output_mem_of_pairMember e)⟩
    exact ⟨i', v', (InnerModel.l_kpair_iff_l kp p i' v').mpr enc⟩
  · rintro ⟨v, hit⟩
    exact fn.input_mem_of_pairMember ((edges i v).mp hit)

private def given : Formula 1 4 := .conj (Formula.isOmega (.bound 2))
  (.conj (.mem (.bound 1) (.bound 2)) (Formula.isFunctionFromTo PureKuratowskiProject.convention .newest (.bound 1) (.bound 3)))

private theorem given_closed : given.FreeClosed := by
  simp -implicitDefEqProofs [given, Definitional.Formula.FreeClosed, Formula.isOmega, Formula.isFunctionFromTo]

private def input := ProjectDecode.reverse given given_closed
private abbrev inside {m} (i : Fin m) := Relativization.domain ConstructibleSource.domain i

/-- In the scope U,w,n,tuple, the very same four inputs meet the
antecedent of the donor assignment law inside L. -/
def ready : Source.Formula 1 := .all (.all (.all (input.imp
  ((inside 1).conj ((inside 2).conj ((inside 3).conj
     (Relativization.formula ConstructibleSource.domain input)))))))

private theorem input_at (h : FirstOrder.Theory.Models N nativeZF) (env : Fin 4 → N.Carrier .set) :
    Source.Formula.Realize (model N).mem env input ↔ (model N).IsOmega (env 1) ∧
      (model N).mem (env 2) (env 1) ∧ (model N).IsSetFunctionFromTo (KuratowskiZF.interpretation h)
        (env 3) (env 2) (env 0) := by
  apply (ForcingCodeSelection.decode_realizes h Fin.rev given given_closed env (fun _ => env 0)).trans
  simp only [given, Formula.satisfies_conj_iff, Formula.satisfies_isOmega_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_isFunctionFromTo_iff (KuratowskiZF.interpretation h) (ModelTransfer.extensionality h),
    Term.eval_bound, Definitional.Term.eval_newest]
  rfl

theorem ready_at (h : FirstOrder.Theory.Models N nativeZF) (U : (ConstructibleSource.model h).Carrier .set) :
    Source.Formula.Realize (model N).mem (fun _ => U.val) ready := by
  let zf := ModelTransfer.project_models_iff.mp h
  let kp := ZF.models_kpi_l zf
  intro w n f premises
  let env : Fin 4 → N.Carrier .set := Fin.lastCases f (Fin.lastCases n (Fin.lastCases w (fun _ => U.val)))
  obtain ⟨hw, hn, fn⟩ := (input_at h env).mp premises
  let w' : (ConstructibleSource.model h).Carrier .set := ⟨env 1, InnerModel.l_ordinal_l kp (hw.isOrdinal zf)⟩
  let n' : (ConstructibleSource.model h).Carrier .set := ⟨env 2, InnerModel.l_ordinal_l kp (hw.members_areOrdinals zf _ hn)⟩
  let f' : (ConstructibleSource.model h).Carrier .set := ⟨env 3, tuple_in_L h hw U.property _ hn _ fn⟩
  let vals : Fin 4 → (ConstructibleSource.model h).Carrier .set := Fin.cases U (Fin.cases w' (Fin.cases n' (fun _ => f')))
  have align : env = (fun i => (vals i).val) := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun e => e.elim0)))) i <;> rfl
  refine ⟨(ConstructibleSource.domain_at h env 1).mpr w'.property,
    (ConstructibleSource.domain_at h env 2).mpr n'.property, (ConstructibleSource.domain_at h env 3).mpr f'.property, ?_⟩
  change Source.Formula.Realize (model N).mem env _
  rw [align]
  apply (ConstructibleSource.relative_realize h input vals).mpr
  exact (input_at (ConstructibleSource.model_zf h) vals).mpr ⟨omega_in_L h w' hw, hn, function_in_L h f' n' U fn⟩

end PPAC.Migration.ForcingSeparationTuple
