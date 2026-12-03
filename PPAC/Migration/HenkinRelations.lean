import PPAC.Migration.HenkinAtoms

namespace PPAC.Migration.HenkinRelations
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinTrajectory HenkinAtoms
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev pair := PureKuratowskiProject.convention
private abbrev up4 {m} (x : Fin m) := x.succ.succ.succ.succ

def Reached (H b : (V).Domain) := ∃ i s tick D, (V).PairMember I i s H ∧ Label (M := M) s tick b D

def reached_m {m} (H b : Fin m) : Project.Formula 1 m := .existsE (.existsE (.existsE (.existsE
  (.conj (Project.Formula.orderedPairMem pair (.bound 3) (.bound 2) (.bound (up4 H))) (label_m 2 1 (up4 b) 0)))))

theorem reached_at {n} (v : Env V n) (H b : Fin n) :
    Project.Formula.satisfies v (reached_m H b) ↔ Reached hM (v.bound H) (v.bound b) := by
  simp only [reached_m,Reached,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),label_at hM]
  rfl

def Atom (member : Bool) (w x y n : (V).Domain) :=
  if member then ∃ sym, Symbol (M := M) w sym ∧ Member (M := M) w sym x y n else Equality (M := M) w x y n

def atom_m {m} (member : Bool) (w x y n : Fin m) : Project.Formula 1 m := if member then
  .existsE (.conj (ProjectSyntax.encode id (SyntaxAtomSyntax.zeroScalar w.succ 0))
    (ProjectSyntax.encode id (SyntaxAtomSyntax.memberCode w.succ 0 x.succ y.succ n.succ)))
  else ProjectSyntax.encode id (SyntaxAtomSyntax.equalCode w x y n)

include hM in
theorem atom_at {m} (v : Env V m) (member : Bool) (w x y n : Fin m) : Project.Formula.satisfies v (atom_m member w x y n) ↔
    Atom (M := M) member (v.bound w) (v.bound x) (v.bound y) (v.bound n) := by
  cases member <;> simp -implicitDefEqProofs only [atom_m,Atom,Bool.false_eq_true,↓reduceIte,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    member_at,symbol_at,equality_at] <;> rfl

def Holds (member : Bool) (w H T l r : (V).Domain) := ∃ b x y n,
  Reached hM H b ∧ NameTerm (M := M) w l b x ∧ NameTerm (M := M) w r b y ∧ Atom (M := M) member w x y n ∧ (V).PairMember I b n T

private def holds_m {m} (member : Bool) (w H T l r : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.existsE (.existsE (.conj (reached_m (up4 H) 3) (.conj (name_m (up4 w) (up4 l) 3 2)
    (.conj (name_m (up4 w) (up4 r) 3 1) (.conj (atom_m member (up4 w) 2 1 0)
      (Project.Formula.orderedPairMem pair (.bound 3) .newest (.bound (up4 T))))))))))

private theorem holds_at {m} (v : Env V m) (member : Bool) (w H T l r : Fin m) : Project.Formula.satisfies v (holds_m member w H T l r) ↔
    Holds hM member (v.bound w) (v.bound H) (v.bound T) (v.bound l) (v.bound r) := by
  simp only [holds_m,Holds,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,reached_at hM,name_at hM,atom_at hM,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM)]
  rfl

def Represents (member : Bool) (w H T X R : (V).Domain) := ∀ l r, (V).PairMember I l r R ↔
  (V).mem l X ∧ (V).mem r X ∧ Holds hM member w H T l r

theorem relation (member : Bool) (w H T X : (V).Domain) : ∃ R, Represents hM member w H T X R := by
  let env : Env V 3 := ((⟨fun _ => w,fun _ => w⟩ : Env V 1).push H).push T
  let φ : Project.BinarySchema 3 := ⟨holds_m member 4 3 2 1 0,by
    cases member <;> simp -implicitDefEqProofs [holds_m,reached_m,label_m,atom_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]⟩
  obtain ⟨R,_,edges⟩ := ZF.exists_setRelationOn_of_denote (ModelTransfer.project_models_iff.mp hM) (KuratowskiZF.interpretation hM) φ env X
  exact ⟨R,fun l r => (edges l r).trans (and_congr Iff.rfl (and_congr Iff.rfl (holds_at hM ((env.push l).push r) member 4 3 2 1 0)))⟩

private abbrev test := OriginalAxiomCodeTest.test false
attribute [local irreducible] InternalProofBackground.implication FormulaCodeSyntax.formulaCode

/-- Every actual name has a diagonal edge, proved by the original equality
axiom at that name's reached scope. -/
theorem reflexive {w z H P T F X E} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s) (fn : (V).IsSetFunctionFromTo I H w P)
    (diagram : HenkinTheory.Diagram hM w z H T) (names : ∀ r, (V).mem r X ↔ (V).mem r w ∧ HenkinNames.Born hM H r)
    (eqs : Represents hM false w H T X E) {r} (hr : (V).mem r X) : (V).PairMember I r r E := by
  obtain ⟨rw',i,s,tick,b,D,is,ls,su⟩ := (names r).mp hr
  obtain ⟨_,_,_,_,ls',st⟩ := (car s).mp (fn.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  have bw := (HenkinRebase.natural_fields hM st.1).1
  have rb := (su r).mpr (Or.inr (fun _ => Iff.rfl))
  obtain ⟨t,nt⟩ := name_exists hM ow bw rb
  have zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨e,empty,ew⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.1
  obtain rfl := zf.1.eq_of_same_members z e (fun u => ⟨fun h => False.elim (ez u h),fun h => False.elim (empty u h)⟩)
  have tt := name_typed hM ow ew bw rw' nt
  obtain ⟨n,head,tn⟩ := equality_exists hM ow tt tt
  let v : Fin 6 → (V).Domain := Fin.cases w (Fin.cases z (Fin.cases b (Fin.cases D (Fin.cases t (fun _ => n)))))
  have zf' := SourceInterpretation.zf hM v
  have ow' : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.omega 0) :=
    .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have ez' : Source.Derives (SourceInterpretation.valuation (V).mem v) (OmegaSyntax.empty 1) := .hyp ez
  have tn' : Source.Derives (SourceInterpretation.valuation (V).mem v) (FormulaCodeSyntax.formulaCode 0 5 1 2) :=
    .hyp ((HenkinRebase.typed_at v 0 1 2 5).mpr tn)
  have pr := InternalProofTemplates.reflexivity_at_code zf' test 0 1 2 4 5 ow' ez' (.hyp ((equality_at v 0 4 4 5).mpr head)) tn'
  have dn := (consequence_at v 0 1 2 3 5).mp (SourceInterpretation.read v (HenkinAxioms.in_diagram zf' 0 1 2 3 5 ow' ez'
    (.hyp ((HenkinRebase.typed_at v 0 1 2 3).mpr st.1)) tn' pr))
  have hit := (diagram b n).mpr ⟨bw,(HenkinRebase.natural_fields hM tn).2,i,s,is,tick,b,D,n,ls,HenkinRebase.rebase_start hM ow tn,dn⟩
  exact (eqs r r).mpr ⟨hr,hr,b,t,t,n,⟨i,s,tick,D,is,ls⟩,nt,nt,head,hit⟩

end PPAC.Migration.HenkinRelations
