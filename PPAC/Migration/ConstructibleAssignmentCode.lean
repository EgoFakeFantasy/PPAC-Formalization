import PPAC.Migration.ConstructibleAssignmentBound
import PPAC.Migration.ExistingIndexedChoice
import PPAC.Migration.HenkinAtoms
import PPAC.Migration.ProgramRequests

namespace PPAC.Migration.ConstructibleAssignmentCode
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private def edge {n} (x y r : Fin n) : Project.Formula 1 n :=
  Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound x) (.bound y) (.bound r)

@[simp] private theorem edge_closed {n} (x y r : Fin n) : (edge x y r).FreeClosed :=
  Project.Formula.orderedPairMem_freeClosed _ _ _ _ rfl rfl rfl

private theorem edge_at {n} (v : Env V n) (x y r : Fin n) :
    Project.Formula.satisfies v (edge x y r) ↔ (V).PairMember I (v.bound x) (v.bound y) (v.bound r) :=
  Project.Formula.satisfies_orderedPairMem_iff I v _ _ _

private def step : Project.BinarySchema 2 := ⟨.conj (.mem .newest (.bound 3))
  (Project.Formula.forallMem (.bound 3) (.iff (edge 0 1 3) (.disj (edge 0 2 3) (Project.Formula.extensionalEq .newest (.bound 2))))),
  by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩

private def initial : Project.UnarySchema 4 := ⟨.forallE (.imp (edge 1 0 2)
  (.conj (edge 0 5 3) (Project.Formula.forallMem (.bound 4) (.iff (edge 0 1 4) (Project.Formula.existsMem (.bound 2) (edge 0 1 4)))))),
  by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩

/-- The canonical copy of the ambient naturals is an initial segment of
the coded ground's own naturals. Both membership relations are explicit. -/
def Index (w L R W e : (V).Domain) :=
  (V).IsSetFunctionFromTo I e w L ∧
  (∀ i, (V).mem i w → ∀ x, (V).PairMember I i x e →
    (V).PairMember I x W R ∧ ∀ y, (V).mem y L → ((V).PairMember I y x R ↔
      ∃ j, (V).mem j i ∧ (V).PairMember I j y e)) ∧
  ∀ i j x, (V).PairMember I i x e → (V).PairMember I j x e → i = j

theorem index_exists {w L R seed} (ow : (V).IsOmega w) (hs : (V).mem seed L)
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF) :
    let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
    ∀ W : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).IsOmega W → ∃ e, Index hM w L R W.val e := by
  let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
  let H := Project.FirstOrderSemantics.reduct N
  let zf := ModelTransfer.project_models_iff.mp hM
  let inner := ModelTransfer.project_models_iff.mp zfL
  dsimp only
  intro W wn
  obtain ⟨z,empty,zw⟩ := wn.1.1
  let env : Env V 2 := (⟨fun _ => L,fun _ => seed⟩ : Env V 1).push R
  have same (x a : N.Carrier .set) : x.val = a.val ↔ H.SameMembers x a :=
    ⟨fun eq => (Subtype.ext eq : x = a) ▸ (fun _ => Iff.rfl),
      fun h => congrArg Subtype.val (inner.1.eq_of_same_members x a h)⟩
  have read (x : N.Carrier .set) (y : (V).Domain) : step.denote env x.val y ↔
      ∃ yl : (V).mem y L, H.SuccessorOf (⟨y,yl⟩ : N.Carrier .set) x := by
    simp only [step,Project.BinarySchema.denote,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
      Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_disj_iff,
      edge_at hM,Project.Formula.satisfies_extensionalEq_iff_eq zf.1]
    change ((V).mem y L ∧ ∀ t, (V).mem t L → ((V).PairMember I t y R ↔ (V).PairMember I t x.val R ∨ t = x.val)) ↔ _
    constructor
    · rintro ⟨yl,all⟩
      exact ⟨yl,fun t => (all t.val t.property).trans (or_congr Iff.rfl (same t x))⟩
    · rintro ⟨yl,succ⟩
      exact ⟨yl,fun t ht => (succ ⟨t,ht⟩).trans (or_congr Iff.rfl (same ⟨t,ht⟩ x).symm)⟩
  obtain ⟨F,fn,lookup⟩ := ZF.exists_setFunctionFromTo_of_denote zf I step env (source := L) (target := L) (by
    intro x xl
    obtain ⟨y,sc⟩ := KP.exists_successor (ZF.modelsKP inner) (⟨x,xl⟩ : N.Carrier .set)
    exact ⟨y.val,(read ⟨x,xl⟩ y.val).mpr ⟨y.property,sc⟩⟩) (by
    intro x xl a b sa sb
    obtain ⟨_,ha⟩ := (read ⟨x,xl⟩ a).mp sa
    obtain ⟨_,hb⟩ := (read ⟨x,xl⟩ b).mp sb
    exact congrArg Subtype.val (Structure.SuccessorOf.eq inner.1 ha hb)) (by
    intro x y xl hy
    exact ((read ⟨x,xl⟩ y).mp hy).choose)
  obtain ⟨e,map,zero,next⟩ := ExistingIndexedChoice.iterate_l I zf ow fn z.property
  let valid (i : (V).Domain) := ∀ x, (V).PairMember I i x e → (V).PairMember I x W.val R ∧
    ∀ y, (V).mem y L → ((V).PairMember I y x R ↔ ∃ j, (V).mem j i ∧ (V).PairMember I j y e)
  have cuts : ∀ i, (V).mem i w → valid i := by
    apply ow.induction valid
    · let v : Env V 4 := (((⟨fun _ => W.val,fun _ => seed⟩ : Env V 1).push L).push R).push e
      obtain ⟨S,spec⟩ := ZF.separation_exists_d zf initial v w
      refine ⟨S,fun n => (spec n).trans (and_congr Iff.rfl ?_)⟩
      simp only [initial,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,edge_at hM,
        Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_iff_iff,
        Project.Formula.satisfies_existsMem_iff]
      rfl
    · intro n he x atX
      obtain rfl := map.1.2 n x z.val atX (zero n he)
      exact ⟨zw,fun y yl => iff_of_false (empty ⟨y,yl⟩) (fun ⟨j,hj,_⟩ => he j hj)⟩
    · intro n hn ih k sk x kx
      obtain ⟨a,al,na⟩ := map.2.2 n hn
      let p : N.Carrier .set := ⟨a,al⟩
      obtain ⟨xl,succ⟩ := (read p x).mp (((lookup a x).mp (next n k a x sk na kx)).2)
      obtain ⟨atW,previous⟩ := ih a na
      obtain ⟨u,su,uw⟩ := wn.1.2 p atW
      have eq := Structure.SuccessorOf.eq inner.1 succ su
      refine ⟨(show H.mem (⟨x,xl⟩ : N.Carrier .set) W from eq.symm ▸ uw),?_⟩
      intro y yl
      let q : N.Carrier .set := ⟨y,yl⟩
      refine (succ q).trans ((or_congr (previous y yl) (same q p).symm).trans ?_)
      constructor
      · rintro (⟨j,jh,edgeJ⟩ | eqY)
        · exact ⟨j,(sk j).mpr (Or.inl jh),edgeJ⟩
        · change y = a at eqY
          exact ⟨n,sk.predecessor_mem,eqY.symm ▸ na⟩
      · rintro ⟨j,jh,edgeJ⟩
        rcases (sk j).mp jh with before | equal
        · exact Or.inl ⟨j,before,edgeJ⟩
        · obtain rfl := zf.1.eq_of_same_members j n equal
          exact Or.inr (map.1.2 _ _ _ edgeJ na)
  refine ⟨e,map,cuts,?_⟩
  intro i j x ix jx
  have iw := map.input_mem_of_pairMember ix
  have jw := map.input_mem_of_pairMember jx
  let a : N.Carrier .set := ⟨x,map.output_mem_of_pairMember ix⟩
  have ax : H.mem a W := (cuts i iw x ix).1
  have irrefl := (wn.isOrdinal inner).wellOrder.linear.irrefl a ax
  rcases (ow.isOrdinal zf).wellOrder.linear.compare i iw j jw with equal | lt | gt
  · exact zf.1.eq_of_same_members i j equal
  · exact False.elim (irrefl (((cuts j jw x jx).2 x a.property).mpr ⟨i,lt,ix⟩))
  · exact False.elim (irrefl (((cuts i iw x ix).2 x a.property).mpr ⟨j,gt,jx⟩))

open HenkinAtoms (cons map_cons map_nil)
local infixr:65 " ::: " => cons

private def groundEdge {n} (L R t j x : Fin n) :=
  SymmetricQuotient.readGround L R (t ::: j ::: x ::: Fin.elim0) (Source.SetLanguage.edge (0 : Fin 3) 1 2)

@[simp] private theorem groundEdge_closed {n} (L R t j x : Fin n) : (groundEdge L R t j x).FreeClosed :=
  SymmetricQuotient.readGround_closed ..

private def entry (L R t j x : (V).Domain) := SymmetricQuotient.groundValue (fun a => (V).mem a L)
  (fun a b => (V).PairMember I a b R) (t ::: j ::: x ::: Fin.elim0) (Source.SetLanguage.edge (0 : Fin 3) 1 2)

private theorem groundEdge_at {n} (v : Env V n) (L R t j x : Fin n) : Project.Formula.satisfies v (groundEdge L R t j x) ↔
    entry hM (v.bound L) (v.bound R) (v.bound t) (v.bound j) (v.bound x) := by
  simp only [groundEdge,SymmetricQuotient.readGround_correct hM,entry,map_cons,map_nil]

private theorem entry_at {L R} {ne : ∃ t, (V).mem t L} (t j x : {u // (V).mem u L}) :
    entry hM L R t.val j.val x.val ↔ PureKuratowski.PairMember (CodedConstructibleGround.onCode hM L R ne) j x t := by
  let N := CodedConstructibleGround.onCode hM L R ne
  let v : Fin 3 → N.Carrier .set := t ::: j ::: x ::: Fin.elim0
  have h := (SymmetricQuotient.valueOnCarrier (fun a => (V).mem a L) (fun a b => (V).PairMember I a b R) v
    (Source.SetLanguage.edge (0 : Fin 3) 1 2)).trans (KuratowskiZF.source_edge (M := N) v 0 1 2)
  have values : (fun i => (v i).val) = (t.val ::: j.val ::: x.val ::: Fin.elim0) := by
    funext i
    exact Fin.cases rfl (fun a => Fin.cases rfl (fun b => Fin.cases rfl (fun u => u.elim0) b) a) i
  rw [values] at h
  exact h

private def partialTable : Project.UnarySchema 6 := ⟨Project.Formula.existsMem (.bound 5) (.conj (edge 0 7 5)
  (Project.Formula.forallMem (.bound 1) (.imp (.mem .newest (.bound 3)) (.forallE (.imp (edge 1 0 6)
    (.forallE (.imp (edge 2 0 6) (groundEdge 9 8 3 1 0)))))))),
  by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩

/-- Realize the entire ordered prefix of a given ambient assignment by one
set of L, with exactly the corresponding length and all its entries. -/
theorem ordered_table {w L R seed e f n} (ow : (V).IsOmega w) (hs : (V).mem seed L)
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF)
    (fn : (V).IsSetFunctionFromTo I f w L) (nw : (V).mem n w) :
    let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
    let H := Project.FirstOrderSemantics.reduct N
    ∀ W : N.Carrier .set, H.IsOmega W → Index hM w L R W.val e → ∃ length table : N.Carrier .set,
      (V).PairMember I n length.val e ∧ H.IsSequenceOfLength (KuratowskiZF.interpretation zfL) table length ∧
      ∀ j x : N.Carrier .set, (PureKuratowski.PairMember N j x table ↔
        ∃ i, (V).mem i n ∧ (V).PairMember I i j.val e ∧ (V).PairMember I i x.val f) := by
  let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
  let H := Project.FirstOrderSemantics.reduct N
  let J := KuratowskiZF.interpretation zfL
  let zf := ModelTransfer.project_models_iff.mp hM
  let inner := ModelTransfer.project_models_iff.mp zfL
  dsimp only
  intro W wn idx
  obtain ⟨S,_,members⟩ := ConstructibleAssignmentBound.finite_range hM ow hs zfL fn W wn n nw
  obtain ⟨space,fs⟩ := ZF.exists_functionSpace inner J W S
  let before (k : (V).Domain) := ∃ t : N.Carrier .set, H.mem t space ∧
    ∀ i, (V).mem i k → (V).mem i n → ∀ j x : N.Carrier .set, (V).PairMember I i j.val e →
      (V).PairMember I i x.val f → PureKuratowski.PairMember N j x t
  have partials : ∀ k, (V).mem k w → before k := by
    apply ow.induction before
    · let env : Env V 6 := (((((⟨fun _ => space.val,fun _ => seed⟩ : Env V 1).push L).push R).push e).push f).push n
      obtain ⟨C,law⟩ := ZF.separation_exists_d zf partialTable env w
      refine ⟨C,fun k => (law k).trans (and_congr Iff.rfl ?_)⟩
      simp only [partialTable,Project.Formula.satisfies_existsMem_iff,Project.Formula.satisfies_conj_iff,edge_at hM,
        Project.Formula.satisfies_forallMem_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_mem_iff,
        Project.Formula.satisfies_forall_iff,groundEdge_at hM]
      constructor
      · rintro ⟨t,tl,ok,read⟩
        let table : N.Carrier .set := ⟨t,tl⟩
        exact ⟨table,ok,fun i hi ni j x ij ix => (entry_at hM (ne := ⟨seed,hs⟩) table j x).mp (read i hi ni j.val ij x.val ix)⟩
      · rintro ⟨t,ok,read⟩
        refine ⟨t.val,t.property,ok,?_⟩
        intro i hi ni j ij x ix
        let jL : N.Carrier .set := ⟨j,idx.1.output_mem_of_pairMember ij⟩
        let xL : N.Carrier .set := ⟨x,fn.output_mem_of_pairMember ix⟩
        exact (entry_at hM (ne := ⟨seed,hs⟩) t jL xL).mpr (read i hi ni jL xL ij ix)
    · intro k empty
      have seedAt : H.mem (⟨seed,hs⟩ : N.Carrier .set) S := (members ⟨seed,hs⟩).mpr (Or.inl rfl)
      obtain ⟨t,ht,_⟩ := ZF.exists_constantFunction inner J (source := W) seedAt
      exact ⟨t,(fs t).mpr ht,fun i hi => False.elim (empty i hi)⟩
    · rintro i iw ⟨t,ok,previous⟩ k sk
      by_cases inside : (V).mem i n
      · obtain ⟨v,vl,iv⟩ := idx.1.2.2 i iw
        obtain ⟨a,al,ia⟩ := fn.2.2 i iw
        let jL : N.Carrier .set := ⟨v,vl⟩
        let xL : N.Carrier .set := ⟨a,al⟩
        have pos : H.mem jL W := (idx.2.1 i iw v iv).1
        have val : H.mem xL S := (members xL).mpr (Or.inr ⟨i,inside,ia⟩)
        obtain ⟨s,update,ht⟩ := SetTheory.Internal.senv_update_exists_l J inner ((fs t).mp ok) pos val
        refine ⟨s,(fs s).mpr ht,?_⟩
        intro i' hi' ni j x ij ix
        rcases (sk i').mp hi' with earlier | same
        · have different : j ≠ jL := by
            intro equal
            have ev : j.val = v := congrArg Subtype.val equal
            have ii := idx.2.2 i' i v (ev ▸ ij) iv
            exact (ow.isOrdinal zf).wellOrder.linear.irrefl i iw (ii ▸ earlier)
          exact (update.2 j x).mpr (Or.inr ⟨different,previous i' earlier ni j x ij ix⟩)
        · obtain rfl := zf.1.eq_of_same_members i' i same
          exact (update.2 j x).mpr (Or.inl ⟨Subtype.ext (idx.1.1.2 _ _ _ ij iv),Subtype.ext (fn.1.2 _ _ _ ix ia)⟩)
      · refine ⟨t,ok,?_⟩
        intro i' hi' ni j x ij ix
        rcases (sk i').mp hi' with earlier | same
        · exact previous i' earlier ni j x ij ix
        · exact False.elim (inside (zf.1.eq_of_same_members i' i same ▸ ni))
  obtain ⟨l,hl,atLen⟩ := idx.1.2.2 n nw
  let len : N.Carrier .set := ⟨l,hl⟩
  obtain ⟨t,ok,all⟩ := partials n nw
  obtain ⟨tab,cut⟩ := ZF.exists_restriction inner J t len
  have inW : H.mem len W := (idx.2.1 n nw l atLen).1
  have restricted := cut.isSetFunctionFromTo ((fs t).mp ok) (wn.transitive inner len inW)
  refine ⟨len,tab,atLen,⟨(wn.isOrdinal inner).mem inW,restricted.1,restricted.2.1⟩,?_⟩
  intro j x
  constructor
  · intro h
    obtain ⟨jl,edgeT⟩ := (cut.2 j x).mp h
    obtain ⟨i,hi,ij⟩ := ((idx.2.1 n nw l atLen).2 j.val j.property).mp jl
    obtain ⟨y,yl,iy⟩ := fn.2.2 i ((ow.isOrdinal zf).transitive n nw i hi)
    have eq := ((fs t).mp ok).1.2 j (⟨y,yl⟩ : N.Carrier .set) x (all i hi hi j ⟨y,yl⟩ ij iy) edgeT
    exact ⟨i,hi,ij,(congrArg Subtype.val eq : y = x.val) ▸ iy⟩
  · rintro ⟨i,hi,ij,ix⟩
    exact (cut.2 j x).mpr ⟨((idx.2.1 n nw l atLen).2 j.val j.property).mpr ⟨i,hi,ij⟩,all i hi hi j x ij ix⟩

/-- The fields of the ground sequence in ambient index order. -/
def Prefix {L R : (V).Domain} {ne : ∃ u, (V).mem u L} (e n f : (V).Domain)
    (tab : (CodedConstructibleGround.onCode hM L R ne).Carrier .set) :=
  let N := CodedConstructibleGround.onCode hM L R ne
  ∀ j x : N.Carrier .set, PureKuratowski.PairMember N j x tab ↔
    ∃ i, (V).mem i n ∧ (V).PairMember I i j.val e ∧ (V).PairMember I i x.val f

/-- Opening one binder updates the ground sequence at the image of its
old length. Every ground update at that index is the same sequence. -/
theorem extend_table {w L R seed e f n k} (ow : (V).IsOmega w) (hs : (V).mem seed L)
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF)
    (fn : (V).IsSetFunctionFromTo I f w L) (nw : (V).mem n w) (sk : (V).SuccessorOf k n) :
    let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
    let H := Project.FirstOrderSemantics.reduct N
    let J := KuratowskiZF.interpretation zfL
    ∀ W length tab : N.Carrier .set, H.IsOmega W → Index hM w L R W.val e →
      (V).PairMember I n length.val e → Prefix hM (R := R) (ne := ⟨seed,hs⟩) e n f tab →
      ∀ x : N.Carrier .set, ∃ u, SetTheory.Internal.Senv_update_d I f n x.val u ∧ (V).IsSetFunctionFromTo I u w L ∧
      ∃ len next : N.Carrier .set, (V).PairMember I k len.val e ∧ H.IsSequenceOfLength J next len ∧
        Prefix hM (R := R) (ne := ⟨seed,hs⟩) e k u next ∧
        ∀ other : N.Carrier .set, SetTheory.Internal.Senv_update_d J tab length x other ↔ other = next := by
  let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
  let H := Project.FirstOrderSemantics.reduct N
  let J := KuratowskiZF.interpretation zfL
  let zf := ModelTransfer.project_models_iff.mp hM
  dsimp only
  intro W length tab wn idx atLen prior x
  obtain ⟨s,atS,sw⟩ := ow.1.2 n nw
  have ks := zf.1.eq_of_same_members k s (fun i => (sk i).trans (atS i).symm)
  have kw : (V).mem k w := ks.symm ▸ sw
  obtain ⟨u,update,uf⟩ := SetTheory.Internal.senv_update_exists_l I zf fn nw x.property
  obtain ⟨len,next,atNext,seq,full⟩ := ordered_table hM ow hs zfL uf kw W wn idx
  refine ⟨u,update,uf,len,next,atNext,seq,full,?_⟩
  have pushed : SetTheory.Internal.Senv_update_d J tab length x next := by
    refine ⟨seq.2.1.1,?_⟩
    intro j y
    change PureKuratowski.PairMember N j y next ↔ (j = length ∧ y = x) ∨ (j ≠ length ∧ PureKuratowski.PairMember N j y tab)
    constructor
    · intro edge
      obtain ⟨i,ik,ij,iy⟩ := (full j y).mp edge
      rcases (update.2 i y.val).mp iy with ⟨same,v⟩ | ⟨neq,old⟩
      · exact Or.inl ⟨Subtype.ext (idx.1.1.2 n _ _ (same ▸ ij) atLen),Subtype.ext v⟩
      · have before : (V).mem i n := (sk i).mp ik |>.resolve_right (fun same => neq (zf.1.eq_of_same_members i n same))
        exact Or.inr ⟨fun eq => neq (idx.2.2 i n length.val ((congrArg Subtype.val eq) ▸ ij) atLen),
          (prior j y).mpr ⟨i,before,ij,old⟩⟩
    · rintro (⟨rfl,rfl⟩ | ⟨unequal,edge⟩)
      · exact (full j y).mpr ⟨n,sk.predecessor_mem,atLen,(update.2 n y.val).mpr (Or.inl ⟨rfl,rfl⟩)⟩
      · obtain ⟨i,inside,ij,iy⟩ := (prior j y).mp edge
        have ne : i ≠ n := fun eq => unequal (Subtype.ext (idx.1.1.2 n _ _ (eq ▸ ij) atLen))
        exact (full j y).mpr ⟨i,(sk i).mpr (Or.inl inside),ij,(update.2 i y.val).mpr (Or.inr ⟨ne,iy⟩)⟩
  exact fun other => ⟨fun h => SetTheory.Internal.senv_update_unique_l J (ModelTransfer.extensionality zfL) h pushed,
    fun eq => eq.symm ▸ pushed⟩

/-- The ground assignment agrees on the canonical copy of the ambient omega. -/
def Tracks {L R : (V).Domain} {ne : ∃ u, (V).mem u L} (w e f : (V).Domain)
    (tab : (CodedConstructibleGround.onCode hM L R ne).Carrier .set) :=
  let N := CodedConstructibleGround.onCode hM L R ne
  ∀ i, (V).mem i w → ∀ j x : N.Carrier .set, (V).PairMember I i j.val e →
    (PureKuratowski.PairMember N j x tab ↔ (V).PairMember I i x.val f)

private def fill : Project.BinarySchema 3 := ⟨.disj
  (Project.Formula.orderedPairMem PureKuratowskiProject.convention (.bound 1) .newest (.bound 4))
  (.conj (.neg (.mem (.bound 1) (.bound 3))) (Project.Formula.extensionalEq .newest (.bound 2))),
  by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩

/-- Fill the ground sequence outside its finite prefix with the same value
used by the given ambient assignment. -/
theorem padded_table {w L R seed e f} (ow : (V).IsOmega w) (hs : (V).mem seed L)
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF)
    (fn : (V).IsSetFunctionFromTo I f w L) (tail : ProgramRequests.Eventually I w f seed) :
    let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
    let H := Project.FirstOrderSemantics.reduct N
    ∀ W : N.Carrier .set, H.IsOmega W → Index hM w L R W.val e → ∃ S tab : N.Carrier .set,
      H.IsSetFunctionFromTo (KuratowskiZF.interpretation zfL) tab W S ∧ Tracks hM (R := R) (ne := ⟨seed,hs⟩) w e f tab := by
  let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
  let H := Project.FirstOrderSemantics.reduct N
  let J := KuratowskiZF.interpretation zfL
  let deflt : N.Carrier .set := ⟨seed,hs⟩
  let model := ModelTransfer.project_models_iff.mp zfL
  dsimp only
  intro W wn idx
  obtain ⟨n,nw,after⟩ := tail
  obtain ⟨len,t,atLen,seq,fields⟩ := ordered_table hM ow hs zfL fn nw W wn idx
  obtain ⟨S,_,range⟩ := ConstructibleAssignmentBound.finite_range hM ow hs zfL fn W wn n nw
  let env : Env H 3 := ((⟨fun _ => t,fun _ => deflt⟩ : Env H 1).push len).push deflt
  have value (j x : N.Carrier .set) : fill.denote env j x ↔ PureKuratowski.PairMember N j x t ∨ ¬ H.mem j len ∧ x = deflt := by
    simp only [fill,Project.BinarySchema.denote,Project.Formula.satisfies_disj_iff,Project.Formula.satisfies_orderedPairMem_iff J,
      Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_neg_iff,Project.Formula.satisfies_mem_iff,
      Project.Formula.satisfies_extensionalEq_iff_eq model.1]
    rfl
  obtain ⟨tab,typed,lookup⟩ := ZF.exists_setFunctionFromTo_of_denote model J fill env (source := W) (target := S) (by
    intro j _
    by_cases inside : H.mem j len
    · obtain ⟨x,h⟩ := (seq.2.2 j).mp inside
      exact ⟨x,(value j x).mpr (Or.inl h)⟩
    · exact ⟨deflt,(value j deflt).mpr (Or.inr ⟨inside,rfl⟩)⟩) (by
    intro j _ x y atX atY
    rcases (value j x).mp atX with edge | ⟨outside,eq⟩ <;> rcases (value j y).mp atY with other | ⟨miss,eq'⟩
    · exact seq.2.1.2 j x y edge other
    · exact (miss ((seq.2.2 j).mpr ⟨x,edge⟩)).elim
    · exact (outside ((seq.2.2 j).mpr ⟨y,other⟩)).elim
    · exact eq.trans eq'.symm) (by
    intro j x _ atX
    apply (range x).mpr
    rcases (value j x).mp atX with hit | ⟨_,eq⟩
    · obtain ⟨i,hi,_,edge⟩ := (fields j x).mp hit
      exact Or.inr ⟨i,hi,edge⟩
    · exact Or.inl (congrArg Subtype.val eq))
  refine ⟨S,tab,typed,?_⟩
  intro i iw j x image
  have inside : H.mem j len ↔ (V).mem i n := by
    refine ((idx.2.1 n nw len.val atLen).2 j.val j.property).trans ⟨?_,fun h => ⟨i,h,image⟩⟩
    rintro ⟨k,kn,other⟩
    exact (idx.2.2 k i j.val other image) ▸ kn
  have pos : H.mem j W := (idx.2.1 i iw j.val image).1
  change H.PairMember J j x tab ↔ _
  rw [lookup,value]
  constructor
  · rintro ⟨_,hit | ⟨miss,eq⟩⟩
    · obtain ⟨k,_,other,atK⟩ := (fields j x).mp hit
      exact (idx.2.2 k i j.val other image) ▸ atK
    · exact (congrArg Subtype.val eq).symm ▸ after i iw (fun h => miss (inside.mpr h))
  · intro atI
    by_cases before : (V).mem i n
    · exact ⟨pos,Or.inl ((fields j x).mpr ⟨i,before,image,atI⟩)⟩
    · exact ⟨pos,Or.inr ⟨fun h => before (inside.mp h),Subtype.ext (fn.1.2 i x.val seed atI (after i iw before))⟩⟩

/-- Overwriting any program slot on the two sides preserves the entire
interpretation of the assignment on the ambient cut. -/
theorem tracks_update {w L R seed e f W u} (hs : (V).mem seed L)
    (zfL : FirstOrder.Theory.Models (CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩) nativeZF)
    (idx : Index hM w L R W e) {i} :
    let N := CodedConstructibleGround.onCode hM L R ⟨seed,hs⟩
    ∀ {tab next j x : N.Carrier .set}, (V).PairMember I i j.val e → Tracks hM (R := R) (ne := ⟨seed,hs⟩) w e f tab →
      SetTheory.Internal.Senv_update_d I f i x.val u → SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zfL) tab j x next →
      Tracks hM (R := R) (ne := ⟨seed,hs⟩) w e u next := by
  dsimp only
  intro tab next j x image prior moved updated k kw l y right
  have same : l = j ↔ k = i := ⟨fun h => idx.2.2 k i j.val ((congrArg Subtype.val h) ▸ right) image,
    fun h => Subtype.ext (idx.1.1.2 i _ _ (h ▸ right) image)⟩
  have val : y = x ↔ y.val = x.val := ⟨congrArg Subtype.val,Subtype.ext⟩
  exact (updated.2 l y).trans ((or_congr (and_congr same val) (and_congr (not_congr same) (prior k kw l y right))).trans (moved.2 k y.val).symm)

private def tableStep : Project.BinarySchema 1 := ⟨.existsE
  (SetTheory.Internal.senv_update_m (𝒞 := PureKuratowskiProject.convention) (.bound 2) (.bound 3) .newest (.bound 1)),
  by
    simp only [Definitional.Formula.FreeClosed]
    apply SetTheory.Internal.senv_update_m_freeClosed <;> rfl⟩

/-- Restrict a definable ground relation to a rectangle and the child's
bounded truth set. Both coordinates may range over arbitrary ground sets. -/
theorem restricted_graph {N : FirstOrder.Structure.{0,0,0,0} ℒ} (zf : FirstOrder.Theory.Models N nativeZF)
    {k} (rel : Project.BinarySchema k) (env : Env (Project.FirstOrderSemantics.reduct N) k)
    (A U C : N.Carrier .set) (child : N.Carrier .set → Prop)
    (cut : ∀ v, (Project.FirstOrderSemantics.reduct N).mem v C ↔ (Project.FirstOrderSemantics.reduct N).mem v U ∧ child v) :
    ∃ F : N.Carrier .set, ∀ t v : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).mem t A →
      (Project.FirstOrderSemantics.reduct N).mem v U → (PureKuratowski.PairMember N t v F ↔ rel.denote env t v ∧ child v) := by
  let J := KuratowskiZF.interpretation zf
  let model := ModelTransfer.project_models_iff.mp zf
  obtain ⟨product,entries⟩ := ZF.exists_cartesianProduct model J A C
  obtain ⟨F,select⟩ := ZF.separation_exists_d model (Project.UnarySchema.relationMember PureKuratowskiProject.convention rel) env product
  refine ⟨F,?_⟩
  intro t v ta vu
  constructor
  · rintro ⟨p,code,hit⟩
    obtain ⟨inside,yes⟩ := (select p).mp hit
    obtain ⟨t',_,v',vc,code'⟩ := (entries p).mp inside
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective code code'
    obtain ⟨left,right,codeAt,test⟩ := (Project.Formula.satisfies_relationMember_iff J rel env p).mp yes
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective code codeAt
    exact ⟨test,((cut _).mp vc).2⟩
  · rintro ⟨update,ok⟩
    obtain ⟨p,code⟩ := KuratowskiZF.exists_code zf t v
    refine ⟨p,code,(select p).mpr ⟨(entries p).mpr ⟨t,ta,v,(cut v).mpr ⟨vu,ok⟩,code⟩,?_⟩⟩
    exact (Project.Formula.satisfies_relationMember_iff J rel env p).mpr ⟨t,v,code,update⟩

theorem transition_graph {N : FirstOrder.Structure.{0,0,0,0} ℒ} (zf : FirstOrder.Theory.Models N nativeZF)
    (length A U C : N.Carrier .set) (child : N.Carrier .set → Prop)
    (cut : ∀ v, (Project.FirstOrderSemantics.reduct N).mem v C ↔ (Project.FirstOrderSemantics.reduct N).mem v U ∧ child v) :
    ∃ F : N.Carrier .set, ∀ t v : N.Carrier .set, (Project.FirstOrderSemantics.reduct N).mem t A →
      (Project.FirstOrderSemantics.reduct N).mem v U → (PureKuratowski.PairMember N t v F ↔
        (∃ x : N.Carrier .set, SetTheory.Internal.Senv_update_d (KuratowskiZF.interpretation zf) t length x v) ∧ child v) := by
  let H := Project.FirstOrderSemantics.reduct N
  let J := KuratowskiZF.interpretation zf
  let env : Env H 1 := ⟨fun _ => length,fun _ => length⟩
  have step (t v : N.Carrier .set) : tableStep.denote env t v ↔ ∃ x : N.Carrier .set, SetTheory.Internal.Senv_update_d J t length x v := by
    simp only [tableStep,Project.BinarySchema.denote,Project.Formula.satisfies_exists_iff,
      SetTheory.Internal.senv_update_sat_l J (ModelTransfer.extensionality zf)]
    rfl
  obtain ⟨F,graph⟩ := restricted_graph zf tableStep env A U C child cut
  exact ⟨F,fun t v ta vu => (graph t v ta vu).trans (and_congr (step t v) Iff.rfl)⟩

end PPAC.Migration.ConstructibleAssignmentCode
