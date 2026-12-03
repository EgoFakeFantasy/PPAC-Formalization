import PPAC.Migration.HenkinTrajectory

namespace PPAC.Migration.HenkinTheory
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Internal HenkinTrajectory
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
private abbrev pair := PureKuratowskiProject.convention

def Settled (w z H b p : (V).Domain) := ∃ i s, (V).PairMember I i s H ∧ Accepted hM w z b p s
def settled_m {n} (w z H b p : Fin n) : Project.Formula 1 n := .existsE (.existsE
  (.conj (Project.Formula.orderedPairMem pair (.bound 1) .newest (.bound H.succ.succ))
    (accepted_m w.succ.succ z.succ.succ b.succ.succ p.succ.succ 0)))

@[simp] theorem settled_closed {n} (w z H b p : Fin n) : (settled_m w z H b p).FreeClosed := by
  simp -implicitDefEqProofs [settled_m,Definitional.Formula.FreeClosed]

theorem settled_at {n} (v : Env V n) (w z H b p : Fin n) : Project.Formula.satisfies v (settled_m w z H b p) ↔
    Settled hM (v.bound w) (v.bound z) (v.bound H) (v.bound b) (v.bound p) := by
  simp only [settled_m,Settled,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),accepted_at hM]
  rfl

/-- One ambient set of ordered pairs holds the limit theory at every
parameter scope, including internally nonstandard scopes and formulas. -/
def Diagram (w z H T : (V).Domain) := ∀ b p, (V).PairMember I b p T ↔
  (V).mem b w ∧ (V).mem p w ∧ Settled hM w z H b p

theorem collect (w z H : (V).Domain) : ∃ T, Diagram hM w z H T := by
  let env : Env V 3 := ((⟨fun _ => w,fun _ => w⟩ : Env V 1).push z).push H
  let φ : Project.BinarySchema 3 := ⟨settled_m 4 3 2 1 0,settled_closed ..⟩
  obtain ⟨T,_,graph⟩ := ZF.exists_setRelationOn_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) φ env w
  exact ⟨T,fun b p => (graph b p).trans (and_congr Iff.rfl (and_congr Iff.rfl (settled_at hM ((env.push b).push p) 4 3 2 1 0)))⟩

private def fixedLaw : Source.Formula 6 := (OmegaSyntax.omega 0).imp
  ((PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 0 3).imp
    ((SyntaxWeakenFreeSyntax.weakened 0 1 2 4 3 5).imp (.equal 3 5)))

private theorem source_fixed : Source.Derives (Source.SetLanguage.ZF.at 0) fixedLaw.close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  apply HenkinConsequence.falsum_fixed (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 4 3 5
  all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr

theorem false_fixed {w z F b B q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : QuotedFalse (M := M) w F) (reb : HenkinRebase.Rebased hM w z b F B q) : F = q := by
  apply HenkinRebase.rebase_constant hM ow _ reb
  intro d e y shift
  let v : Fin 6 → (V).Domain := Fin.cases w (Fin.cases z (Fin.cases d (Fin.cases F (Fin.cases e (fun _ => y)))))
  have cert := HenkinRebase.source_at hM fixedLaw source_fixed v
  unfold fixedLaw at cert
  have c₁ := HenkinRebase.apply_imp (M := M) cert ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have c₂ := HenkinRebase.apply_imp (M := M) c₁ ((quote_at v 0 3).mpr qf)
  exact HenkinRebase.apply_imp (M := M) c₂ ((HenkinRebase.shift_at v 0 1 2 3 4 5).mpr shift)

theorem excludes_falsum {w z H P T F} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : QuotedFalse (M := M) w F) (car : ∀ s, (V).mem s P ↔ Valid (M := M) w z F s)
    (fn : (V).IsSetFunctionFromTo I H w P) (diagram : Diagram hM w z H T) (b : (V).Domain) :
    ¬ (V).PairMember I b F T := by
  intro hit
  obtain ⟨_,_,i,s,is,old,c,D,X,ls,reb,dx⟩ := (diagram b F).mp hit
  obtain rfl := false_fixed hM ow qf reb
  obtain ⟨_,_,_,_,ls',st⟩ := (car s).mp (fn.output_mem_of_pairMember is)
  obtain ⟨rfl,rfl,rfl⟩ := label_unique hM ls ls'
  exact st.2 dx

private def diagram_m {n} (w z H T : Fin n) : Project.Formula 1 n := .forallE (.forallE
  (.iff (Project.Formula.orderedPairMem pair (.bound 1) .newest (.bound T.succ.succ))
    (.conj (.mem (.bound 1) (.bound w.succ.succ)) (.conj (.mem .newest (.bound w.succ.succ))
      (settled_m w.succ.succ z.succ.succ H.succ.succ 1 0)))))

private theorem diagram_at {n} (v : Env V n) (w z H T : Fin n) : Project.Formula.satisfies v (diagram_m w z H T) ↔
    Diagram hM (v.bound w) (v.bound z) (v.bound H) (v.bound T) := by
  simp only [diagram_m,Diagram,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_iff_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_mem_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),settled_at hM]
  rfl

/-- The same path both meets all formula requests and presents the
limit theory as one relation in the ambient model. -/
def sentence : Project.Sentence where
  formula := Project.Formula.forallClosure 2 (.imp (ProjectSyntax.encode id (InternalConsistency.con (m := 2) false))
    (.imp (ProjectSyntax.encode id (OmegaSyntax.omega 0)) (.imp (Project.Formula.isEmpty (.bound 1))
      (.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
        (.conj (ProjectSyntax.encode id (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) 6 4))
          (.conj (path_m 6 7 5 4 3 2 1) (.conj (fair_m 6 7 4 2)
            (.conj (diagram_m 6 7 2 0) (.forallE (.neg
              (Project.Formula.orderedPairMem pair .newest (.bound 5) (.bound 1)))))))))))))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,diagram_m,ProjectSyntax.freeClosed,Project.Formula.isEmpty]

theorem kernel_certificate : FirstOrder.Derives nativeZF [] (Project.fo_sentence sentence) := by
  apply ModelTransfer.derives
  intro N hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) sentence]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro v
  simp -implicitDefEqProofs only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_neg_iff,
    Project.Formula.satisfies_isEmpty_iff,Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hN),
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN),ConstructibleParameters.omega_at,quote_at,
    path_at hN,diagram_at hN]
  intro con ow ez
  obtain ⟨D,F,qf,st⟩ := seeded hN v con ow ez
  obtain ⟨P,H,base,start,car,fn,zero,step⟩ := run hN ow ez qf st
  obtain ⟨T,diagram⟩ := collect hN (v 0) (v 1) H
  let env : Env (Project.FirstOrderSemantics.reduct N) 8 :=
    ((((((⟨v,free⟩ : Env _ 2).push D).push F).push P).push H).push base).push T
  exact ⟨D,F,P,H,base,T,qf,⟨start,car,fn,zero,step⟩,fair_at hN env 6 7 4 2 ow car fn step,
    diagram,excludes_falsum hN ow qf car fn diagram⟩

end PPAC.Migration.HenkinTheory
