/- Pinned BlockTowers.BlockIndex.Interior/Index: the exact dependent sum
of the fixed actual inner ordinals, ordered outer-first, with a final top.
Use native sets, relation construction and internal least elements, never
host WellFoundedLT. The existing WithTop order constructor is reused. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionBlockTraces

namespace PPAC.Migration.ConstructionBlockIndex
ppac_model M in_universe u
open ForcingConditionGraphs (FunctionOn function_input function_unique)
open ConstructionTowerHistory (Row Field Chart)
set_option maxRecDepth 8192

def Fibers (kappa Indices : M.Carrier .set) : Prop :=
  FunctionOn kappa Indices ∧ ∀ i J, PureKuratowski.PairMember M i J Indices →
    (Project.FirstOrderSemantics.reduct M).IsOrdinal J

def Point (kappa Indices p : M.Carrier .set) : Prop :=
  ∃ i J j, (Project.FirstOrderSemantics.reduct M).mem i kappa ∧
    PureKuratowski.PairMember M i J Indices ∧ (Project.FirstOrderSemantics.reduct M).mem j J ∧
    PureKuratowski.Code M p i j

def Carrier (kappa Indices A : M.Carrier .set) : Prop :=
  ∀ p, (Project.FirstOrderSemantics.reduct M).mem p A ↔ Point kappa Indices p

def Lex (p q : M.Carrier .set) : Prop :=
  ∃ i j k l, PureKuratowski.Code M p i j ∧ PureKuratowski.Code M q k l ∧
    ((Project.FirstOrderSemantics.reduct M).mem i k ∨ i = k ∧ (Project.FirstOrderSemantics.reduct M).mem j l)

def Hit (X i j : M.Carrier .set) : Prop :=
  ∃ p, (Project.FirstOrderSemantics.reduct M).mem p X ∧ PureKuratowski.Code M p i j

def Order (A r : M.Carrier .set) : Prop :=
  ∀ p q, PureKuratowski.PairMember M p q r ↔
    (Project.FirstOrderSemantics.reduct M).mem p A ∧
    (Project.FirstOrderSemantics.reduct M).mem q A ∧ Lex p q

theorem lex_pair {p q i j k l : M.Carrier .set}
    (hp : PureKuratowski.Code M p i j) (hq : PureKuratowski.Code M q k l) :
    Lex p q ↔ (Project.FirstOrderSemantics.reduct M).mem i k ∨
      i = k ∧ (Project.FirstOrderSemantics.reduct M).mem j l := by
  constructor
  · rintro ⟨i',j',k',l',hp',hq',h⟩
    obtain ⟨ei,ej⟩ := PureKuratowski.code_injective hp' hp
    obtain ⟨ek,el⟩ := PureKuratowski.code_injective hq' hq
    subst i' j' k' l'
    exact h
  · exact fun h => ⟨i,j,k,l,hp,hq,h⟩

def point {m : Nat} (kappa Indices p : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.conj (.mem (.bound 2) (.bound kappa.succ.succ.succ)) (.conj
  (ProjectSyntax.encode id (Source.SetLanguage.edge Indices.succ.succ.succ 2 1)) (.conj (.mem (.bound 0)
  (.bound 1)) (PureKuratowskiProject.code (.bound p.succ.succ.succ) (.bound 2) (.bound 0))))))))

interpret_project_formula point {m} (kappa Indices p) ↔ Point
  closed_with [ProjectSyntax.freeClosed, PureKuratowskiProject.code]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    KuratowskiZF.code_correct hM]

def lex {m : Nat} (p q : Fin m) : Project.Formula 1 m :=
  (.existsE (.existsE (.existsE (.existsE (.conj (PureKuratowskiProject.code (.bound p.succ.succ.succ.succ)
  (.bound 3) (.bound 2)) (.conj (PureKuratowskiProject.code (.bound q.succ.succ.succ.succ) (.bound 1) (.bound
  0)) (.disj (.mem (.bound 3) (.bound 1)) (.conj (Project.Formula.extensionalEq (.bound 3) (.bound 1)) (.mem
  (.bound 2) (.bound 0))))))))))

interpret_project_formula lex {m} (p q) ↔ Lex
  closed_with [PureKuratowskiProject.code, Project.Formula.extensionalEq]
  interpreted_with [KuratowskiZF.code_correct hM,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM)]

def hit {m : Nat} (X i j : Fin m) : Project.Formula 1 m :=
  (.existsE (.conj (.mem (.bound 0) (.bound X.succ)) (PureKuratowskiProject.code (.bound 0) (.bound i.succ)
  (.bound j.succ))))

interpret_project_formula hit {m} (X i j) ↔ Hit
  closed_with [PureKuratowskiProject.code]
  interpreted_with [KuratowskiZF.code_correct hM]

theorem exists_carrier (hM : FirstOrder.Theory.Models M nativeZF)
    {kappa Indices : M.Carrier .set} (hI : FunctionOn kappa Indices) :
    ∃ A, Carrier kappa Indices A := by
  let N := Project.FirstOrderSemantics.reduct M
  let pair := KuratowskiZF.interpretation hM
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hFn : N.IsSetFunction pair Indices := by
    refine ⟨?_,fun _ _ _ h h' => function_unique hI h h'⟩
    intro p hp
    obtain ⟨i,J,_,hc⟩ := hI.1 p hp
    exact ⟨i,J,hc⟩
  have hDom : N.IsDomainOf pair kappa Indices := by
    intro i
    exact ⟨fun hi => by obtain ⟨J,hJ,_⟩ := hI.2 i hi; exact ⟨J,hJ⟩,
      fun ⟨J,hJ⟩ => function_input hI hJ⟩
  obtain ⟨range,hRange⟩ := ZF.exists_range_of_setFunction hZF pair hFn hDom
  obtain ⟨U,hU⟩ := KP.exists_union (ZF.modelsKP hZF) range
  obtain ⟨B,hB⟩ := ZF.exists_cartesianProduct hZF pair kappa U
  let schema : Project.UnarySchema 2 := {
    body := point 1 2 0
    freeClosed := point_freeClosed .. }
  let env : SetTheory.Env N 2 := {bound := Fin.cases kappa (fun _ => Indices),free := fun _ => kappa}
  have he p : schema.denote env p ↔ Point kappa Indices p := point_semantics hM (env.push p) 1 2 0
  have hb p (hp : Point kappa Indices p) : N.mem p B := by
    obtain ⟨i,J,j,hi,hJ,hj,hcode⟩ := hp
    exact (hB p).mpr ⟨i,hi,j,(hU j).mpr ⟨J,(hRange J).mpr ⟨i,hJ⟩,hj⟩,hcode⟩
  obtain ⟨A,hA⟩ := ZF.separation_exists_d hZF schema env B
  exact ⟨A,fun p => ⟨fun hp => (he p).mp ((hA p).mp hp).2,
    fun hp => (hA p).mpr ⟨hb p hp,(he p).mpr hp⟩⟩⟩

theorem exists_order (hM : FirstOrder.Theory.Models M nativeZF)
    {kappa Indices A : M.Carrier .set}
    (hk : (Project.FirstOrderSemantics.reduct M).IsOrdinal kappa)
    (hI : Fibers kappa Indices) (hA : Carrier kappa Indices A) :
    ∃ r, (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) r A ∧
      Order A r := by
  let N := Project.FirstOrderSemantics.reduct M
  have hZF := ModelTransfer.project_models_iff.mp hM
  let schema : Project.BinarySchema 0 := {body := lex 1 0,freeClosed := lex_freeClosed ..}
  let env : SetTheory.Env N 0 := {bound := Fin.elim0,free := fun _ => A}
  have he p q : schema.denote env p q ↔ Lex p q := lex_semantics hM ((env.push p).push q) 1 0
  obtain ⟨r,hRel,hGraph⟩ := ZF.exists_setRelationOn_of_denote hZF (KuratowskiZF.interpretation hM) schema env A
  have rel : Order A r := fun p q =>
    (hGraph p q).trans (and_congr_right fun _ => and_congr_right fun _ => he p q)
  refine ⟨r,⟨⟨hRel.1,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩,rel⟩
  · intro p hp hpp
    obtain ⟨i,J,j,hi,hJ,hj,hpcode⟩ := (hA p).mp hp
    rcases (lex_pair hpcode hpcode).mp ((rel p p).mp hpp).2.2 with h | ⟨_,h⟩
    · exact hk.wellOrder.linear.irrefl i hi h
    · exact (hI.2 i J hJ).wellOrder.linear.irrefl j hj h
  · intro p hp q hq t ht hpq hqt
    obtain ⟨i,J,j,hi,hJ,hj,hpc⟩ := (hA p).mp hp
    obtain ⟨k,K,l,hk',hK,hl,hqc⟩ := (hA q).mp hq
    obtain ⟨a,B,b,ha,hB,hb,htc⟩ := (hA t).mp ht
    have h1 := (lex_pair hpc hqc).mp ((rel p q).mp hpq).2.2
    have h2 := (lex_pair hqc htc).mp ((rel q t).mp hqt).2.2
    apply (rel p t).mpr
    refine ⟨hp,ht,(lex_pair hpc htc).mpr ?_⟩
    rcases h1 with hik | ⟨eik,hjl⟩
    · rcases h2 with hka | ⟨eka,_⟩
      · exact Or.inl (hk.wellOrder.linear.trans i hi k hk' a ha hik hka)
      · exact Or.inl (eka ▸ hik)
    · subst k
      rcases h2 with hia | ⟨eia,hlb⟩
      · exact Or.inl hia
      · subst a
        have eK := function_unique hI.1 hK hJ
        have eB := function_unique hI.1 hB hJ
        subst K B
        exact Or.inr ⟨rfl,(hI.2 i J hJ).wellOrder.linear.trans j hj l hl b hb hjl hlb⟩
  · intro p hp q hq
    obtain ⟨i,J,j,hi,hJ,hj,hpc⟩ := (hA p).mp hp
    obtain ⟨k,K,l,hk',hK,hl,hqc⟩ := (hA q).mp hq
    rcases hk.wellOrder.linear.compare i hi k hk' with eq | hik | hki
    · have eik := (ModelTransfer.extensionality hM).eq_of_same_members i k eq
      subst k
      have eK := function_unique hI.1 hK hJ
      subst K
      rcases (hI.2 i J hJ).wellOrder.linear.compare j hj l hl with eq | hjl | hlj
      · have ejl := (ModelTransfer.extensionality hM).eq_of_same_members j l eq
        subst l
        have epq := KuratowskiZF.code_unique hM hpc hqc
        subst q
        exact Or.inl (fun _ => Iff.rfl)
      · exact Or.inr (Or.inl ((rel p q).mpr ⟨hp,hq,(lex_pair hpc hqc).mpr (Or.inr ⟨rfl,hjl⟩)⟩))
      · exact Or.inr (Or.inr ((rel q p).mpr ⟨hq,hp,(lex_pair hqc hpc).mpr (Or.inr ⟨rfl,hlj⟩)⟩))
    · exact Or.inr (Or.inl ((rel p q).mpr ⟨hp,hq,(lex_pair hpc hqc).mpr (Or.inl hik)⟩))
    · exact Or.inr (Or.inr ((rel q p).mpr ⟨hq,hp,(lex_pair hqc hpc).mpr (Or.inl hki)⟩))
  · intro X hXA hXne
    let outer : Project.UnarySchema 1 := {
      body := .existsE (hit 2 1 0)
      freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,hit_freeClosed] }
    let rho : SetTheory.Env N 1 := {bound := fun _ => X,free := fun _ => X}
    have ho i : outer.denote rho i ↔ ∃ j, Hit X i j := by
      simp only [Project.UnarySchema.denote,outer,Project.Formula.satisfies_exists_iff,hit_semantics hM]
      rfl
    obtain ⟨B,hB⟩ := ZF.separation_exists_d hZF outer rho kappa
    have hb i : N.mem i B ↔ N.mem i kappa ∧ ∃ j, Hit X i j := (hB i).trans (and_congr_right fun _ => ho i)
    have hBne : ∃ i, N.mem i B := by
      obtain ⟨p,hp⟩ := hXne
      obtain ⟨i,J,j,hi,_,_,hpc⟩ := (hA p).mp (hXA p hp)
      exact ⟨i,(hb i).mpr ⟨hi,j,p,hp,hpc⟩⟩
    obtain ⟨i,hi,hmin⟩ := hk.wellOrder.least B (fun i hi => ((hb i).mp hi).1) hBne
    obtain ⟨hiK,j,p,hp,hpc⟩ := (hb i).mp hi
    obtain ⟨i',J,j',_,hJ,hj,hpc'⟩ := (hA p).mp (hXA p hp)
    obtain ⟨ei,ej⟩ := PureKuratowski.code_injective hpc' hpc
    subst i' j'
    let inner : Project.UnarySchema 2 := {body := hit 1 2 0,freeClosed := hit_freeClosed ..}
    let eta : SetTheory.Env N 2 := {bound := Fin.cases X (fun _ => i),free := fun _ => X}
    have hiEq j : inner.denote eta j ↔ Hit X i j := hit_semantics hM (eta.push j) 1 2 0
    obtain ⟨C,hC⟩ := ZF.separation_exists_d hZF inner eta J
    have hc j : N.mem j C ↔ N.mem j J ∧ Hit X i j := (hC j).trans (and_congr_right fun _ => hiEq j)
    obtain ⟨j0,hj0,hinnerMin⟩ := (hI.2 i J hJ).wellOrder.least C
      (fun j hj => ((hc j).mp hj).1) ⟨j,(hc j).mpr ⟨hj,p,hp,hpc⟩⟩
    obtain ⟨_,p0,hp0,hp0c⟩ := (hc j0).mp hj0
    refine ⟨p0,hp0,?_⟩
    intro q hq
    obtain ⟨k,K,l,hk',hK,hl,hqc⟩ := (hA q).mp (hXA q hq)
    have hkB : N.mem k B := (hb k).mpr ⟨hk',l,q,hq,hqc⟩
    rcases hmin k hkB with eq | hik
    · have eik := (ModelTransfer.extensionality hM).eq_of_same_members i k eq
      subst k
      have eK := function_unique hI.1 hK hJ
      subst K
      have hlC : N.mem l C := (hc l).mpr ⟨hl,q,hq,hqc⟩
      rcases hinnerMin l hlC with eq | hjl
      · have ejl := (ModelTransfer.extensionality hM).eq_of_same_members j0 l eq
        subst l
        have epq := KuratowskiZF.code_unique hM hp0c hqc
        subst q
        exact Or.inl (fun _ => Iff.rfl)
      · exact Or.inr ((rel p0 q).mpr ⟨hXA p0 hp0,hXA q hq,(lex_pair hp0c hqc).mpr (Or.inr ⟨rfl,hjl⟩)⟩)
    · exact Or.inr ((rel p0 q).mpr ⟨hXA p0 hp0,hXA q hq,(lex_pair hp0c hqc).mpr (Or.inl hik)⟩)

/-- Extract the actual inner ordinal from each fixed trace. Reuse the
existing field syntax/uniqueness and native functional-image constructor. -/
theorem exists_indices (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one K mu history F kappa traces : M.Carrier .set}
    (hf : ConstructionBlockTraces.Family hM w Q R top zero one K mu history F kappa traces) :
    ∃ Indices, Chart 0 kappa traces Indices ∧ Fibers kappa Indices := by
  let schema : Project.BinarySchema 1 := {
    body := ConstructionTowerHistory.field 0 2 1 0
    freeClosed := ConstructionTowerHistory.field_freeClosed .. }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 1 := {
    bound := fun _ => traces,free := fun _ => kappa }
  have he i J : schema.denote env i J ↔ Field 0 traces i J :=
    ConstructionTowerHistory.field_semantics hM 0 ((env.push i).push J) 2 1 0
  have ht : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i kappa → ∃ J, schema.denote env i J := by
    intro i hi
    obtain ⟨J,Schedule,last,inner,Finner,Steps,Events,Roots,L,hRow⟩ := ConstructionBlockTraces.family_row hM hf hi
    exact ⟨J,(he i J).mpr ⟨J,Schedule,last,inner,Finner,Steps,Events,Roots,L,hRow,rfl⟩⟩
  have hu : ∀ i, (Project.FirstOrderSemantics.reduct M).mem i kappa → ∀ J K,
      schema.denote env i J → schema.denote env i K → J = K :=
    fun _ _ _ _ hJ hK => ConstructionTowerHistory.field_unique 0 hf.1 ((he _ _).mp hJ) ((he _ _).mp hK)
  obtain ⟨A,hA⟩ := ZF.exists_functionalImageOn (ModelTransfer.project_models_iff.mp hM) schema env kappa ht hu
  obtain ⟨Indices,hIndices,hGraph⟩ := ZF.exists_setFunctionFromTo_of_denote
    (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) schema env ht hu
    (fun i J hi hJ => (hA J).mpr ⟨i,hi,hJ⟩)
  have hChart : Chart 0 kappa traces Indices :=
    ⟨((ForcingSupportSize.native_mapsTo hM kappa A Indices).mpr hIndices).1,
      fun i J => (hGraph i J).trans (and_congr_right fun _ => he i J)⟩
  refine ⟨Indices,hChart,hChart.1,?_⟩
  intro i J hJi
  obtain ⟨_,D,Schedule,last,inner,Finner,Steps,Events,Roots,L,hRow,eq⟩ := (hChart.2 i J).mp hJi
  change J = D at eq
  subst D
  obtain ⟨code,hcode,hPack⟩ := hRow
  have hAt := ((hf.2 i code).mp hcode).2.1
  obtain ⟨j,raw,Requests,N,mulN,eN,markN,HN,CN,L0,f,W,G,unitW,markW,HW,CW,NewOut,baseW,O,
    _,_,_,_,_,_,_,_,hTrace⟩ := hAt
  obtain ⟨u,A0,I,indexTop,default,oldSchedule,oldPlace,r,order,J',collapse,inverse,Schedule',Place,last',
    inner',P,Finner',Steps',Events',Roots',L',hPack',hCtx,_⟩ := hTrace
  have eqJ := (ConstructionRoundSelection.pack_injective hPack hPack').1
  subst J'
  obtain ⟨_,_,_,_,_,_,_,_,_,hJ,_,_⟩ := hCtx
  exact hJ

def Data (hM : FirstOrder.Theory.Models M nativeZF)
    (kappa traces Indices A r I R : M.Carrier .set) : Prop :=
  Chart 0 kappa traces Indices ∧ Fibers kappa Indices ∧ Carrier kappa Indices A ∧
    (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) r A ∧
    Order A r ∧ ForcingWithTopCarrier.Carrier A I ∧
    (Project.FirstOrderSemantics.reduct M).IsSetCodedWellOrder (KuratowskiZF.interpretation hM) R I ∧
    ∀ x y, PureKuratowski.PairMember M x y R ↔
      (Project.FirstOrderSemantics.reduct M).mem x I ∧ (Project.FirstOrderSemantics.reduct M).mem y I ∧
      ConstructionScheduleOrder.Lt r x y

theorem exists_index (hM : FirstOrder.Theory.Models M nativeZF)
    {w Q R top zero one K mu history F kappa traces : M.Carrier .set}
    (hk : (Project.FirstOrderSemantics.reduct M).IsOrdinal kappa)
    (hf : ConstructionBlockTraces.Family hM w Q R top zero one K mu history F kappa traces) :
    ∃ Indices A r I order, Data hM kappa traces Indices A r I order := by
  obtain ⟨Indices,hChart,hFibers⟩ := exists_indices hM hf
  obtain ⟨A,hA⟩ := exists_carrier hM hFibers.1
  obtain ⟨r,hr,hGraph⟩ := exists_order hM hk hFibers hA
  obtain ⟨I,hI⟩ := ForcingWithTopCarrier.exists_carrier hM A
  obtain ⟨order,hOrder,hOrderGraph⟩ := ConstructionScheduleOrder.exists_index_order hM hI hr
  exact ⟨Indices,A,r,I,order,hChart,hFibers,hA,hr,hGraph,hI,hOrder,hOrderGraph⟩

/-- Connect the same actual outer recursion all the way to the dependent index. -/
theorem recursive_index (hM : FirstOrder.Theory.Models M nativeZF)
    (hOrder : Project.Gw_order_d (InnerModel.Js_lt_d (M := Project.FirstOrderSemantics.reduct M)))
    (hChoice : ConstructionDirectedCardinality.Choice (M := M))
    {w Q R top D mul e mark H C zero one u K mu B history P F kappa : M.Carrier .set}
    (hCtx : ConstructionSaturationIterationCases.Context hM w Q R top D mul e mark H C zero one u K mu B)
    (hRec : ConstructionSaturationIteration.Recursive hM w Q R top D mul e mark H C zero one K mu B B history)
    (hF : ConstructionTowerTransitions.Matrix B history zero P F)
    (hk : (Project.FirstOrderSemantics.reduct M).mem kappa B) :
    ∃ traces Indices A r I order,
      ConstructionBlockTraces.Family hM w Q R top zero one K mu history F kappa traces ∧
      Data hM kappa traces Indices A r I order := by
  obtain ⟨traces,hf⟩ := ConstructionBlockTraces.recursive_family hM hOrder hChoice hCtx hRec hF hk
  have hCopy := hCtx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hB,_⟩ := hCopy
  obtain ⟨Indices,A,r,I,order,hData⟩ := exists_index hM (hB.mem hk) hf
  exact ⟨traces,Indices,A,r,I,order,hf,hData⟩

def order {m : Nat} (A r : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge r.succ.succ 1 0)) (.conj (.mem
  (.bound 1) (.bound A.succ.succ)) (.conj (.mem (.bound 0) (.bound A.succ.succ)) (lex 1 0))))))

end PPAC.Migration.ConstructionBlockIndex
