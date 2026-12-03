import PPAC.Migration.HenkinWitness
import PPAC.Migration.ExistingIndexedChoice
import PPAC.Migration.ForcingSeparationTrace
import PPAC.Migration.ConstructibleParameters
import PPAC.Companion.YesMetaZFC.SetTheory.RelationChain

namespace PPAC.Migration.HenkinRebase
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional
open Internal
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM

private def four {α : Type} (w a b p : α) : Fin 4 → α :=
  Fin.cases w (Fin.cases a (Fin.cases b (Fin.cases p Fin.elim0)))

private def five {α : Type} (w a b p B : α) : Fin 5 → α :=
  Fin.cases w (Fin.cases a (Fin.cases b (Fin.cases p (Fin.cases B Fin.elim0))))

private def six {α : Type} (w a b p B q : α) : Fin 6 → α :=
  Fin.cases w (Fin.cases a (Fin.cases b (Fin.cases p (Fin.cases B (Fin.cases q Fin.elim0)))))

def Typed (w a b p : (V).Domain) := Source.Formula.Realize (V).mem (four w a b p)
  (FormulaCodeSyntax.formulaCode 0 3 1 2)

def Shift (w a b p B q : (V).Domain) := Source.Formula.Realize (V).mem (six w a b p B q)
  (SyntaxWeakenFreeSyntax.weakened 0 1 2 4 3 5)

theorem typed_at {m} (v : Fin m → (V).Domain) (w a b p : Fin m) :
    Source.Formula.Realize (V).mem v (FormulaCodeSyntax.formulaCode w p a b) ↔ Typed (M := M) (v w) (v a) (v b) (v p) := by
  have eq := FormulaCodeSyntax.formulaCode_rename (0 : Fin 4) 3 1 2 (four w a b p)
  change _ = FormulaCodeSyntax.formulaCode w p a b at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  have env : (fun i => v (four w a b p i)) = four (v w) (v a) (v b) (v p) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) i
  rw [env]
  rfl

theorem shift_at {m} (v : Fin m → (V).Domain) (w a b p B q : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxWeakenFreeSyntax.weakened w a b B p q) ↔
      Shift (M := M) (v w) (v a) (v b) (v p) (v B) (v q) := by
  have eq := SyntaxWeakenFreeSyntax.weakened_rename (0 : Fin 6) 1 2 4 3 5 (six w a b p B q)
  change _ = SyntaxWeakenFreeSyntax.weakened w a b B p q at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  have env : (fun i => v (six w a b p B q i)) = six (v w) (v a) (v b) (v p) (v B) (v q) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))) i
  rw [env]
  rfl

include hM

theorem source_at {n} (p : Source.Formula n) (cert : Source.Derives (Source.SetLanguage.ZF.at 0) p.close)
    (v : Fin n → (V).Domain) : Source.Formula.Realize (V).mem v p :=
  (GodelDefOutput.close_semantics _ _).mp ((Translation.realizes_sentence M _).mp
    ((ZFReplay.replay (TheoryTransport.sentence cert)).semantically_entails M hM)) v

theorem succ_at {m} (v : Fin m → (V).Domain) (B b : Fin m) :
    Source.Formula.Realize (V).mem v (OmegaSyntax.successor B b) ↔ (V).SuccessorOf (v B) (v b) := by
  have same (x y : (V).Domain) : x = y ↔ (V).SameMembers x y :=
    ⟨fun h => h ▸ (fun _ => Iff.rfl), (ModelTransfer.extensionality hM).eq_of_same_members x y⟩
  simp only [OmegaSyntax.successor,InsertSyntax.insert,Source.Formula.iff,Source.Formula.Realize,
    Fin.lastCases_last,Fin.lastCases_castSucc,Structure.SuccessorOf,same,iff_def]

attribute [local irreducible] FormulaCodeSyntax.formulaCode SyntaxWeakenFreeSyntax.weakened
  SyntaxWeakenFreeSyntax.uniqueOutput OmegaSyntax.omega Typed Shift

omit hM in
theorem apply_imp {n} {v : Fin n → (V).Domain} {p q : Source.Formula n}
    (f : Source.Formula.Realize (V).mem v (.imp p q)) (hp : Source.Formula.Realize (V).mem v p) :
    Source.Formula.Realize (V).mem v q := f hp

omit hM in
theorem read_ex {n} {v : Fin n → (V).Domain} (p : Source.Formula (n+1))
    (h : Source.Formula.Realize (V).mem v (.ex p)) :
    ∃ q : (V).Domain, Source.Formula.Realize (V).mem (Fin.lastCases (motive := fun _ => (V).Domain) q v) p := h

private def existenceLaw : Source.Formula 5 := (OmegaSyntax.omega 0).imp ((FormulaCodeSyntax.formulaCode 0 3 1 2).imp
    ((OmegaSyntax.successor 4 2).imp (SyntaxWeakenFreeSyntax.existsOutput 0 1 2 4 3)))

omit hM in
private theorem existence_proof : Source.Derives (Source.SetLanguage.ZF.at 0) existenceLaw.close := by
  apply SourceAlgebra.close_derives
  repeat apply Source.Derives.impI
  exact SyntaxWeakenFreeOutput.exists_output (ZFContext.add (ZFContext.add (ZFContext.add (ZFContext.source_ZF _) _) _) _)
    0 1 2 4 3 (.hyp (Or.inr (Or.inr (Or.inl rfl)))) (.conjI (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl)))

private theorem exists_at (v : Fin 5 → (V).Domain) (hw : ConstructibleParameters.omegaValue (V).mem (v 0))
    (ty : Typed (M := M) (v 0) (v 1) (v 2) (v 3)) (succ : (V).SuccessorOf (v 4) (v 2)) :
    ∃ q, Shift (M := M) (v 0) (v 1) (v 2) (v 3) (v 4) q := by
  have law := source_at hM existenceLaw existence_proof v
  have out := apply_imp (M := M) (apply_imp (M := M) (apply_imp (M := M) (v := v)
    (p := OmegaSyntax.omega 0) (q := (FormulaCodeSyntax.formulaCode 0 3 1 2).imp
      ((OmegaSyntax.successor 4 2).imp (SyntaxWeakenFreeSyntax.existsOutput 0 1 2 4 3))) law
      ((ConstructibleParameters.omega_at _ v 0).mpr hw)) ((typed_at v 0 1 2 3).mpr ty))
      ((succ_at hM v 4 2).mpr succ)
  obtain ⟨q,hq⟩ := read_ex (M := M) (v := v) (SyntaxWeakenFreeSyntax.weakened
    (0 : Fin 5).castSucc (1 : Fin 5).castSucc (2 : Fin 5).castSucc (4 : Fin 5).castSucc
    (3 : Fin 5).castSucc (Fin.last 5)) out
  have shifted := (shift_at (M := M) (Fin.lastCases (motive := fun _ => (V).Domain) q v)
    (0 : Fin 5).castSucc (1 : Fin 5).castSucc (2 : Fin 5).castSucc (3 : Fin 5).castSucc
    (4 : Fin 5).castSucc (Fin.last 5)).mp hq
  exact ⟨q,by simpa only [Fin.lastCases_castSucc,Fin.lastCases_last] using shifted⟩

private def targetLaw : Source.Formula 6 := (SyntaxWeakenFreeSyntax.weakened 0 1 2 4 3 5).imp (FormulaCodeSyntax.formulaCode 0 5 1 4)

omit hM in
private theorem target_proof : Source.Derives (Source.SetLanguage.ZF.at 0) targetLaw.close := by
  apply SourceAlgebra.close_derives
  apply Source.Derives.impI
  exact SyntaxWeakenFreeOutput.target_type 0 1 2 4 3 5 (.hyp (Or.inl rfl))

private theorem next_exists {w a b p} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ty : Typed (M := M) w a b p) :
    ∃ B q, (V).SuccessorOf B b ∧ Shift (M := M) w a b p B q ∧ Typed (M := M) w a B q := by
  obtain ⟨B,hB⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) b
  obtain ⟨q,hq⟩ := exists_at hM (five w a b p B) ow ty hB
  let v := six w a b p B q
  have target := source_at hM targetLaw target_proof v
  have qt := apply_imp (M := M) (v := v) (p := SyntaxWeakenFreeSyntax.weakened 0 1 2 4 3 5)
    (q := FormulaCodeSyntax.formulaCode 0 5 1 4) target ((shift_at v 0 1 2 3 4 5).mpr hq)
  exact ⟨B,q,hB,hq,(typed_at v 0 1 4 5).mp qt⟩

theorem natural_fields {w a b p} (t : Typed (M := M) w a b p) : (V).mem b w ∧ (V).mem p w := by
  let law : Source.Formula 4 := (FormulaCodeSyntax.formulaCode 0 3 1 2).imp ((Source.Formula.mem 2 0).conj (.mem 3 0))
  have proof : Source.Derives (Source.SetLanguage.ZF.at 0) law.close := by
    apply SourceAlgebra.close_derives
    apply Source.Derives.impI
    have g := FormulaCodeProperties.guards 0 3 1 2 (Source.Derives.hyp (Or.inl rfl) :
      Source.Derives (Source.Context.add (FormulaCodeSyntax.formulaCode 0 3 1 2) (Source.SetLanguage.ZF.at 4)) _)
    exact .conjI (.conjR (.conjR g)) (.conjL g)
  have h := source_at hM law proof (four w a b p)
  simp only [law,Source.Formula.Realize,typed_at] at h
  exact h t

theorem shift_unique {w a b p B q t} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hq : Shift (M := M) w a b p B q) (ht : Shift (M := M) w a b p B t) : q = t := by
  let law : Source.Formula 7 := (OmegaSyntax.omega 0).imp ((SyntaxWeakenFreeSyntax.weakened 0 1 2 4 3 5).imp
    ((SyntaxWeakenFreeSyntax.weakened 0 1 2 4 3 6).imp (.equal 5 6)))
  have proof : Source.Derives (Source.SetLanguage.ZF.at 0) law.close := by
    apply SourceAlgebra.close_derives
    repeat apply Source.Derives.impI
    apply SyntaxWeakenFreeUnique.unique (by repeat first | apply ZFContext.add | exact ZFContext.source_ZF _) 0 1 2 4 3 5 6
    all_goals apply Source.Derives.hyp; repeat first | exact Or.inl rfl | apply Or.inr
  have h := source_at hM law proof (Fin.lastCases t (six w a b p B q))
  simp only [law,Source.Formula.Realize,ConstructibleParameters.omega_at,shift_at] at h
  exact h ow hq ht

private abbrev pair := PureKuratowskiProject.convention

def Row (w a x : (V).Domain) := ∃ b p, PureKuratowski.Code M x b p ∧ Typed (M := M) w a b p

def Next (w a x y : (V).Domain) := ∃ b p B q, PureKuratowski.Code M x b p ∧
  PureKuratowski.Code M y B q ∧ (V).SuccessorOf B b ∧ Shift (M := M) w a b p B q ∧ Typed (M := M) w a B q

private def row_m {n} (w a x : Fin n) : Project.Formula 1 n := .existsE (.existsE
  (.conj (pair.code (.bound x.succ.succ) (.bound 1) .newest)
    (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode w.succ.succ 0 a.succ.succ 1))))

private def next_m {n} (w a x y : Fin n) : Project.Formula 1 n := .existsE (.existsE (.existsE (.existsE
  (.conj (pair.code (.bound x.succ.succ.succ.succ) (.bound 3) (.bound 2))
    (.conj (pair.code (.bound y.succ.succ.succ.succ) (.bound 1) .newest)
      (.conj (Project.Formula.isSuccessor (.bound 1) (.bound 3))
        (.conj (ProjectSyntax.encode id (SyntaxWeakenFreeSyntax.weakened w.succ.succ.succ.succ a.succ.succ.succ.succ 3 1 2 0))
          (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode w.succ.succ.succ.succ 0 a.succ.succ.succ.succ 1)))))))))

omit hM in
@[simp] private theorem row_closed {n} (w a x : Fin n) : (row_m w a x).FreeClosed := by
  simp -implicitDefEqProofs [row_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed]

omit hM in
@[simp] private theorem next_closed {n} (w a x y : Fin n) : (next_m w a x y).FreeClosed := by
  simp -implicitDefEqProofs [next_m,Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed,Project.Formula.isSuccessor]

private theorem row_sat {n} (v : Env V n) (w a x : Fin n) :
    Project.Formula.satisfies v (row_m w a x) ↔ Row (M := M) (v.bound w) (v.bound a) (v.bound x) := by
  simp only [Row,row_m,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    (KuratowskiZF.interpretation hM).realizes,GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),typed_at]
  rfl

private theorem next_sat {n} (v : Env V n) (w a x y : Fin n) :
    Project.Formula.satisfies v (next_m w a x y) ↔ Next (M := M) (v.bound w) (v.bound a) (v.bound x) (v.bound y) := by
  simp only [Next,next_m,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    (KuratowskiZF.interpretation hM).realizes,Project.Formula.satisfies_isSuccessor_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),typed_at,shift_at]
  rfl

/-- A single set-function on the ambient omega carries every successive free
weakening, with both scope and original-checker formula code at each index. -/
theorem history {w a b p} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ty : Typed (M := M) w a b p) :
    ∃ P H x, PureKuratowski.Code M x b p ∧ (∀ k, (V).mem k P ↔ Row (M := M) w a k) ∧
      (V).IsSetFunctionFromTo I H w P ∧
      (∀ z, (∀ t, ¬ (V).mem t z) → (V).PairMember I z x H) ∧
      ∀ i j s t, (V).SuccessorOf j i → (V).PairMember I i s H → (V).PairMember I j t H →
        Next (M := M) w a s t := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨K,prod⟩ := ZF.exists_cartesianProduct zf I w w
  let env : Env V 2 := (⟨fun _ => w, fun _ => w⟩ : Env V 1).push a
  let φ : Project.UnarySchema 2 := ⟨row_m 2 1 0,row_closed ..⟩
  obtain ⟨P,cut⟩ := ZF.separation_exists_d zf φ env K
  have carrier (k) : (V).mem k P ↔ Row (M := M) w a k := by
    have eqv := (cut k).trans (and_congr Iff.rfl (row_sat hM (env.push k) 2 1 0))
    refine ⟨fun hk => (eqv.mp hk).2,fun r => eqv.mpr ⟨?_,r⟩⟩
    obtain ⟨b',p',code,typed⟩ := r
    have fields := natural_fields hM typed
    exact (prod k).mpr ⟨b',fields.1,p',fields.2,code⟩
  let ψ : Project.BinarySchema 2 := ⟨next_m 3 2 1 0,next_closed ..⟩
  have read (s t) : ψ.denote env s t ↔ Next (M := M) w a s t := next_sat hM ((env.push s).push t) 3 2 1 0
  obtain ⟨F,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote zf I ψ env (source := P) (target := P) (by
    intro s hs
    obtain ⟨b',p',sc,st⟩ := (carrier s).mp hs
    obtain ⟨B,q,succ,shift,typed⟩ := next_exists hM ow st
    obtain ⟨t,tc⟩ := (KuratowskiZF.interpretation hM).total B q
    exact ⟨t,(read s t).mpr ⟨b',p',B,q,sc,tc,succ,shift,typed⟩⟩) (by
    intro s _ y t hy ht
    obtain ⟨b',p',B,q,sc,yc,succ,yq,_⟩ := (read s y).mp hy
    obtain ⟨d,r,D,u,sc',tc,succ',tu,_⟩ := (read s t).mp ht
    obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective sc sc'
    have eq := zf.1.eq_of_same_members B D (fun t => (succ t).trans (succ' t).symm)
    subst D
    obtain rfl := shift_unique hM ow yq tu
    exact (KuratowskiZF.interpretation hM).unique yc tc) (by
    intro s t _ ht
    obtain ⟨_,_,B,q,_,code,_,_,typed⟩ := (read s t).mp ht
    exact (carrier t).mpr ⟨B,q,code,typed⟩)
  obtain ⟨x,start⟩ := (KuratowskiZF.interpretation hM).total b p
  obtain ⟨H,func,zero,step⟩ := ExistingIndexedChoice.iterate_l I zf hw fn ((carrier x).mpr ⟨b,p,start,ty⟩)
  exact ⟨P,H,x,start,carrier,func,zero,fun i j s t succ hi hj =>
    (read s t).mp (((graph s t).mp (step i j s t succ hi hj)).2)⟩

private def history_m {n} (w a b p P H x : Fin n) : Project.Formula 1 n :=
  .conj (pair.code (.bound x) (.bound b) (.bound p))
    (.conj (.forallE (.iff (.mem .newest (.bound P.succ)) (row_m w.succ a.succ 0)))
      (.conj (Project.Formula.isFunctionFromTo pair (.bound H) (.bound w) (.bound P))
        (.conj (.forallE (.imp (Project.Formula.isEmpty .newest)
          (Project.Formula.orderedPairMem pair .newest (.bound x.succ) (.bound H.succ))))
          (.forallE (.forallE (.forallE (.forallE (.imp (Project.Formula.isSuccessor (.bound 2) (.bound 3))
            (.imp (Project.Formula.orderedPairMem pair (.bound 3) (.bound 1) (.bound H.succ.succ.succ.succ))
              (.imp (Project.Formula.orderedPairMem pair (.bound 2) .newest (.bound H.succ.succ.succ.succ))
                (next_m w.succ.succ.succ.succ a.succ.succ.succ.succ 1 0)))))))))))

/-- The candidate q is read at the requested target scope B from a
single internal history that starts with p in the source scope b. -/
def rebase_m {n} (w a b p B q : Fin n) : Project.Formula 1 n := .existsE (.existsE (.existsE
  (.conj (history_m w.succ.succ.succ a.succ.succ.succ b.succ.succ.succ p.succ.succ.succ 2 1 0)
    (.existsE (.existsE (.conj (Project.Formula.orderedPairMem pair (.bound 1) .newest (.bound 3))
      (pair.code .newest (.bound B.succ.succ.succ.succ.succ) (.bound q.succ.succ.succ.succ.succ))))))))

omit hM in
@[simp] theorem rebase_closed {n} (w a b p B q : Fin n) : (rebase_m w a b p B q).FreeClosed := by
  simp -implicitDefEqProofs [rebase_m,history_m,Definitional.Formula.FreeClosed,Project.Formula.isFunctionFromTo,
    Project.Formula.isSuccessor,Project.Formula.isEmpty]

def AtScope (w H B : (V).Domain) := ∃ i s q, (V).mem i w ∧ (V).PairMember I i s H ∧ PureKuratowski.Code M s B q

def Rebased (w a b p B q : (V).Domain) := ∃ P H x,
  (PureKuratowski.Code M x b p ∧ (∀ k, (V).mem k P ↔ Row (M := M) w a k) ∧
    (V).IsSetFunctionFromTo I H w P ∧ (∀ z, (∀ t, ¬ (V).mem t z) → (V).PairMember I z x H) ∧
    ∀ i j s t, (V).SuccessorOf j i → (V).PairMember I i s H → (V).PairMember I j t H → Next (M := M) w a s t) ∧
  ∃ i t, (V).PairMember I i t H ∧ PureKuratowski.Code M t B q

theorem rebase_at {n} (env : Env V n) (w a b p B q : Fin n) : Project.Formula.satisfies env (rebase_m w a b p B q) ↔
    Rebased hM (env.bound w) (env.bound a) (env.bound b) (env.bound p) (env.bound B) (env.bound q) := by
  simp -implicitDefEqProofs only [rebase_m,Rebased,history_m,Project.Formula.satisfies_imp_iff,
    Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,(KuratowskiZF.interpretation hM).realizes,
    Project.Formula.satisfies_isFunctionFromTo_iff (KuratowskiZF.interpretation hM) (ModelTransfer.extensionality hM),
    Project.Formula.satisfies_isEmpty_iff,Project.Formula.satisfies_isSuccessor_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),row_sat hM,next_sat hM]
  rfl

theorem rebased_typed {w a b p B q} (r : Rebased hM w a b p B q) : Typed (M := M) w a B q := by
  obtain ⟨_,_,_,⟨_,carrier,fn,_,_⟩,_,t,hit,code⟩ := r
  obtain ⟨_,_,code',ty⟩ := (carrier t).mp (fn.output_mem_of_pairMember hit)
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective code code'
  exact ty

private def reached_m {n} (w b H B : Fin n) : Project.Formula 1 n := .imp
  (.disj (Project.Formula.extensionalEq (.bound b) (.bound B)) (.mem (.bound b) (.bound B)))
  (.existsE (.existsE (.existsE (.conj (.mem (.bound 2) (.bound w.succ.succ.succ))
    (.conj (Project.Formula.orderedPairMem pair (.bound 2) (.bound 1) (.bound H.succ.succ.succ))
      (pair.code (.bound 1) (.bound B.succ.succ.succ) .newest)))) ))

omit hM in
@[simp] private theorem reached_closed {n} (w b H B : Fin n) : (reached_m w b H B).FreeClosed := by
  simp -implicitDefEqProofs [reached_m,Definitional.Formula.FreeClosed]

private theorem reached_at {n} (v : Env V n) (w b H B : Fin n) :
    Project.Formula.satisfies v (reached_m w b H B) ↔
    (v.bound b = v.bound B ∨ (V).mem (v.bound b) (v.bound B) → AtScope hM (v.bound w) (v.bound H) (v.bound B)) := by
  simp only [reached_m,AtScope,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_disj_iff,
    Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),Project.Formula.satisfies_mem_iff,Project.Formula.satisfies_exists_iff,
    Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
    (KuratowskiZF.interpretation hM).realizes]
  rfl

theorem coverage {w a b p P H x} (hw : (V).IsOmega w) (start : PureKuratowski.Code M x b p)
    (graph : (V).IsSetFunctionFromTo I H w P)
    (zero : ∀ z, (∀ t, ¬ (V).mem t z) → (V).PairMember I z x H)
    (step : ∀ i j s t, (V).SuccessorOf j i → (V).PairMember I i s H → (V).PairMember I j t H →
      Next (M := M) w a s t) :
    ∀ B, (V).mem B w → b = B ∨ (V).mem b B → AtScope hM w H B := by
  have zf := ModelTransfer.project_models_iff.mp hM
  let env : Env V 3 := ((⟨fun _ => w,fun _ => w⟩ : Env V 1).push b).push H
  let φ : Project.UnarySchema 3 := ⟨reached_m 3 2 1 0,reached_closed ..⟩
  obtain ⟨T,sep⟩ := ZF.separation_exists_d zf φ env w
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  have init : AtScope hM w H b := ⟨z,x,p,hzw,zero z hz,start⟩
  apply hw.induction (fun B => b = B ∨ (V).mem b B → AtScope hM w H B)
  · exact ⟨T,fun B => (sep B).trans (and_congr Iff.rfl (reached_at hM (env.push B) 3 2 1 0))⟩
  · intro e empty h
    rcases h with rfl | h
    · exact init
    · exact False.elim (empty b h)
  · intro d _ ih B succ atB
    rcases atB with rfl | lt
    · exact init
    have prev : b = d ∨ (V).mem b d := ((succ b).mp lt).elim Or.inr
      (fun same => Or.inl (zf.1.eq_of_same_members b d same))
    obtain ⟨i,s,q,hi,is,sc⟩ := ih prev
    obtain ⟨j,sj,jw⟩ := hw.1.2 i hi
    obtain ⟨t,_,jt⟩ := graph.2.2 j jw
    obtain ⟨d',_,B',u,sc',tc,succ',_,_⟩ := step i j s t sj is jt
    obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective sc sc'
    obtain rfl := zf.1.eq_of_same_members B B' (fun u => (succ u).trans (succ' u).symm)
    exact ⟨j,t,u,jw,jt,tc⟩

theorem rebase_exists {w a b p B} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ty : Typed (M := M) w a b p) (hB : (V).mem B w) (later : b = B ∨ (V).mem b B) :
    ∃ q, Rebased hM w a b p B q := by
  obtain ⟨P,H,x,hx,car,fn,zero,step⟩ := history hM ow ty
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨i,t,q,_,hit,code⟩ := coverage hM hw hx fn zero step B hB later
  exact ⟨q,P,H,x,⟨hx,car,fn,zero,step⟩,i,t,hit,code⟩

def sentence : Project.Sentence where
  formula := Project.Formula.forallClosure 4 (.imp (ProjectSyntax.encode id (OmegaSyntax.omega 0))
    (.imp (ProjectSyntax.encode id (FormulaCodeSyntax.formulaCode 0 3 1 2))
      (.existsE (.existsE (.existsE (.conj (history_m 3 4 5 6 2 1 0)
        (Project.Formula.forallMem (.bound 3) (reached_m 4 6 2 0))))))))
  freeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,history_m,ProjectSyntax.freeClosed,
      Project.Formula.isFunctionFromTo,Project.Formula.isSuccessor,Project.Formula.isEmpty]

omit hM in
theorem kernel_certificate : FirstOrder.Derives nativeZF [] (Project.fo_sentence sentence) := by
  apply ModelTransfer.derives
  intro N hN
  rw [Project.FirstOrderSemantics.sentence_correct (ModelTransfer.extensionality hN) sentence]
  intro free
  apply (Project.Formula.satisfies_forallClosure_iff free _).mpr
  intro v
  simp -implicitDefEqProofs only [Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff,
    history_m,Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_forall_iff,
    Project.Formula.satisfies_iff_iff,Project.Formula.satisfies_mem_iff,(KuratowskiZF.interpretation hN).realizes,
    Project.Formula.satisfies_isFunctionFromTo_iff (KuratowskiZF.interpretation hN) (ModelTransfer.extensionality hN),
    Project.Formula.satisfies_isEmpty_iff,Project.Formula.satisfies_isSuccessor_iff,
    Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hN),row_sat hN,next_sat hN,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hN),ConstructibleParameters.omega_at,typed_at,
    Project.Formula.satisfies_forallMem_iff,reached_at hN]
  intro ow ty
  obtain ⟨P,H,x,start,car,fn,zero,step⟩ := history hN ow ty
  exact ⟨P,H,x,⟨start,car,fn,zero,step⟩,coverage hN (ForcingSeparationTrace.source_omega hN v 0
    ((ConstructibleParameters.omega_at _ v 0).mpr ow)) start fn zero step⟩

private abbrev Trace (w a b p P H x : (V).Domain) :=
  PureKuratowski.Code M x b p ∧ (∀ k, (V).mem k P ↔ Row (M := M) w a k) ∧
  (V).IsSetFunctionFromTo I H w P ∧ (∀ z, (∀ t, ¬ (V).mem t z) → (V).PairMember I z x H) ∧
  ∀ i j s t, (V).SuccessorOf j i → (V).PairMember I i s H → (V).PairMember I j t H → Next (M := M) w a s t

private theorem next_unique {w a s x y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (left : Next (M := M) w a s x) (right : Next (M := M) w a s y) : x = y := by
  obtain ⟨b,p,B,q,sc,xc,succ,wx,_⟩ := left
  obtain ⟨_,_,C,t,sc',yc,succ',wy,_⟩ := right
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective sc sc'
  obtain rfl := (ModelTransfer.extensionality hM).eq_of_same_members B C (fun u => (succ u).trans (succ' u).symm)
  obtain rfl := shift_unique hM ow wx wy
  exact (KuratowskiZF.interpretation hM).unique xc yc

private theorem agree {w a b p P H x Q K y} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (h : Trace hM w a b p P H x) (k : Trace hM w a b p Q K y) :
    ∀ i, (V).mem i w → ∀ s t, (V).PairMember I i s H → (V).PairMember I i t K → s = t := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨hx,_,hf,hz,hs⟩ := h
  obtain ⟨hy,_,kf,kz,ks⟩ := k
  obtain rfl := (KuratowskiZF.interpretation hM).unique hx hy
  let env : Env V 2 := (⟨fun _ => H,fun _ => H⟩ : Env V 1).push K
  let φ : Project.UnarySchema 2 := ⟨.forallE (.forallE (.imp (Project.Formula.orderedPairMem pair (.bound 2) (.bound 1) (.bound 4))
    (.imp (Project.Formula.orderedPairMem pair (.bound 2) .newest (.bound 3)) (Project.Formula.extensionalEq (.bound 1) .newest)))),
    by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  apply hw.induction (fun i => ∀ s t, (V).PairMember I i s H → (V).PairMember I i t K → s = t)
  · obtain ⟨T,cut⟩ := ZF.separation_exists_d zf φ env w
    refine ⟨T,fun i => (cut i).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,
      Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
      Project.Formula.satisfies_extensionalEq_iff_eq zf.1]
    rfl
  · intro e empty s t es et
    exact (hf.1.2 e s x es (hz e empty)).trans (kf.1.2 e x t (kz e empty) et)
  · intro i hi ih j succ s t js jt
    obtain ⟨u,_,iu⟩ := hf.2.2 i hi
    obtain ⟨v,_,iv⟩ := kf.2.2 i hi
    obtain rfl := ih u v iu iv
    exact next_unique hM ow (hs i j u s succ iu js) (ks i j u t succ iv jt)

private def LessScope (s t : (V).Domain) := ∃ b p B q, PureKuratowski.Code M s b p ∧ PureKuratowski.Code M t B q ∧ (V).mem b B

private theorem strictly_grows {w a b p P H x i j s t c C u v}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (h : Trace hM w a b p P H x)
    (ij : (V).mem i j) (is : (V).PairMember I i s H) (jt : (V).PairMember I j t H)
    (sc : PureKuratowski.Code M s c u) (tc : PureKuratowski.Code M t C v) : (V).mem c C := by
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨_,car,fn,_,next⟩ := h
  let env : Env V 1 := ⟨fun _ => w,fun _ => w⟩
  let φ : Project.BinarySchema 1 := ⟨.existsE (.existsE (.existsE (.existsE (.conj
    (pair.code (.bound 5) (.bound 3) (.bound 2)) (.conj (pair.code (.bound 4) (.bound 1) .newest) (.mem (.bound 3) (.bound 1))))))),
    by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  have read (s t) : φ.denote env s t ↔ LessScope (M := M) s t := by
    simp only [φ,Project.BinarySchema.denote,LessScope,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
      Project.Formula.satisfies_mem_iff,(KuratowskiZF.interpretation hM).realizes]
    rfl
  have path := ZF.rel_chain_l I zf φ env hw fn (by
    intro l m r _ _ hr lm mr
    obtain ⟨d,x,e,y,lc,mc,de⟩ := (read l m).mp lm
    obtain ⟨_,_,f,z,mc',rc,ef⟩ := (read m r).mp mr
    obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective mc mc'
    obtain ⟨_,_,rc',typed⟩ := (car r).mp hr
    obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective rc rc'
    exact (read l r).mpr ⟨d,x,f,z,lc,rc,(hw.members_areOrdinals zf f (natural_fields hM typed).1).transitive e ef d de⟩) (by
    intro i j l r su il jr
    obtain ⟨d,x,e,y,lc,rc,se,_,_⟩ := next i j l r su il jr
    exact (read l r).mpr ⟨d,x,e,y,lc,rc,(se d).mpr (Or.inr (fun _ => Iff.rfl))⟩)
  obtain ⟨_,_,_,_,sc',tc',lt⟩ := (read s t).mp (path i j s t ij is jt)
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective sc sc'
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective tc tc'
  exact lt

theorem origin_le {w a b p B q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (r : Rebased hM w a b p B q) : b = B ∨ (V).mem b B := by
  obtain ⟨P,H,x,tr,i,s,is,sc⟩ := r
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨e,he,ew⟩ := hw.1.1
  have fn := tr.2.2.1
  have ex := tr.2.2.2.1 e he
  rcases (hw.isOrdinal zf).wellOrder.linear.compare e ew i (fn.input_mem_of_pairMember is) with eq | lt | gt
  · obtain rfl := zf.1.eq_of_same_members e i eq
    obtain rfl := fn.1.2 e x s ex is
    exact Or.inl ((KuratowskiZF.interpretation hM).injective tr.1 sc).1
  · exact Or.inr (strictly_grows hM ow tr lt ex is tr.1 sc)
  · exact False.elim (he i gt)

theorem rebase_unique {w a b p B q r} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (left : Rebased hM w a b p B q) (right : Rebased hM w a b p B r) : q = r := by
  obtain ⟨P,H,x,tr,i,s,is,sc⟩ := left
  obtain ⟨Q,K,y,tk,j,t,jt,tc⟩ := right
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  have hf := tr.2.2.1
  have iw := hf.input_mem_of_pairMember is
  have jw := tk.2.2.1.input_mem_of_pairMember jt
  obtain ⟨v,_,jv⟩ := hf.2.2 j jw
  obtain rfl := agree hM ow tr tk j jw v t jv jt
  rcases (hw.isOrdinal zf).wellOrder.linear.compare i iw j jw with same | ij | ji
  · obtain rfl := zf.1.eq_of_same_members i j same
    obtain rfl := hf.1.2 i s v is jv
    exact ((KuratowskiZF.interpretation hM).injective sc tc).2
  · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP zf) B (strictly_grows hM ow tr ij is jv sc tc))
  · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP zf) B (strictly_grows hM ow tr ji jv is tc sc))

theorem rebase_start {w a b p} (ow : ConstructibleParameters.omegaValue (V).mem w) (typed : Typed (M := M) w a b p) :
    Rebased hM w a b p b p := by
  obtain ⟨P,H,x,hx,car,fn,zero,step⟩ := history hM ow typed
  obtain ⟨z,ez,_⟩ := (ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow).1.1
  exact ⟨P,H,x,⟨hx,car,fn,zero,step⟩,z,x,zero z ez,hx⟩

theorem rebase_next {w a b p B q C} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (r : Rebased hM w a b p B q) (succ : (V).SuccessorOf C B) :
    ∃ t, Rebased hM w a b p C t ∧ Shift (M := M) w a B q C t := by
  obtain ⟨P,H,x,tr,i,s,is,sc⟩ := r
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨j,sj,jw⟩ := hw.1.2 i (tr.2.2.1.input_mem_of_pairMember is)
  obtain ⟨t,_,jt⟩ := tr.2.2.1.2.2 j jw
  obtain ⟨_,_,C',u,sc',tc,su,shift,_⟩ := tr.2.2.2.2 i j s t sj is jt
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective sc sc'
  obtain rfl := (ModelTransfer.extensionality hM).eq_of_same_members C C' (fun k => (succ k).trans (su k).symm)
  exact ⟨u,⟨P,H,x,tr,j,t,jt,tc⟩,shift⟩

theorem shift_succ {w a b p B q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (s : Shift (M := M) w a b p B q) : (V).SuccessorOf B b := by
  let law : Source.Formula 6 := (OmegaSyntax.omega 0).imp ((SyntaxWeakenFreeSyntax.weakened 0 1 2 4 3 5).imp
    (OmegaSyntax.successor 4 2))
  have cert : Source.Derives (Source.SetLanguage.ZF.at 0) law.close := by
    apply SourceAlgebra.close_derives
    repeat apply Source.Derives.impI
    exact .conjR (SyntaxWeakenFreeOutput.input_of_weakened (ZFContext.add (ZFContext.add (ZFContext.source_ZF _) _) _)
      0 1 2 4 3 5 (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl)))
  let v := six w a b p B q
  have h := source_at hM law cert v
  unfold law at h
  exact (succ_at hM v 4 2).mp (apply_imp (M := M) (apply_imp (M := M) h ((ConstructibleParameters.omega_at _ v 0).mpr ow))
    ((shift_at v 0 1 2 3 4 5).mpr s))

theorem rebase_constant {w a b p B q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (fixed : ∀ d e y, Shift (M := M) w a d p e y → p = y)
    (r : Rebased hM w a b p B q) : p = q := by
  obtain ⟨P,H,x,tr,j,t,jt,tc⟩ := r
  obtain ⟨start,_,fn,zero,step⟩ := tr
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let env : Env V 2 := (⟨fun _ => H,fun _ => H⟩ : Env V 1).push p
  let φ : Project.UnarySchema 2 := ⟨.forallE (.imp (Project.Formula.orderedPairMem pair (.bound 1) .newest (.bound 3))
    (.existsE (pair.code (.bound 1) .newest (.bound 3)))),by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  have all := hw.induction (fun i => ∀ s, (V).PairMember I i s H → ∃ d, PureKuratowski.Code M s d p) (by
    obtain ⟨T,cut⟩ := ZF.separation_exists_d zf φ env w
    refine ⟨T,fun i => (cut i).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),(KuratowskiZF.interpretation hM).realizes]
    rfl) (by
    intro e empty s es
    obtain rfl := fn.1.2 e s x es (zero e empty)
    exact ⟨b,start⟩) (by
    intro i hi ih j succ s js
    obtain ⟨u,_,iu⟩ := fn.2.2 i hi
    obtain ⟨d,uc⟩ := ih u iu
    obtain ⟨_,_,e,y,uc',sc,_,shift,_⟩ := step i j u s succ iu js
    obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective uc uc'
    obtain rfl := fixed d e y shift
    exact ⟨e,sc⟩)
  obtain ⟨_,same⟩ := all j (fn.input_mem_of_pairMember jt) t jt
  exact ((KuratowskiZF.interpretation hM).injective same tc).2

/-- Concatenate two weakening histories at their common scope. Induction
runs over the second history's own omega, including nonstandard lengths. -/
theorem compose {w a b p c q B Q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (first : Rebased hM w a b p c q) (second : Rebased hM w a c q B Q) : Rebased hM w a b p B Q := by
  obtain ⟨_,H,x,⟨start,_,fn,zero,step⟩,j,t,jt,tc⟩ := second
  have zf := ModelTransfer.project_models_iff.mp hM
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  let env : Env V 5 := ((((⟨fun _ => w,fun _ => w⟩ : Env V 1).push a).push b).push p).push H
  let φ : Project.UnarySchema 5 := ⟨.forallE (.imp (Project.Formula.orderedPairMem pair (.bound 1) .newest (.bound 2))
    (.existsE (.existsE (.conj (pair.code (.bound 2) (.bound 1) .newest) (rebase_m 8 7 6 5 1 0))))),by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]⟩
  have all := hw.induction (fun i => ∀ s, (V).PairMember I i s H → ∃ d y, PureKuratowski.Code M s d y ∧ Rebased hM w a b p d y) (by
    obtain ⟨T,cut⟩ := ZF.separation_exists_d zf φ env w
    refine ⟨T,fun i => (cut i).trans (and_congr Iff.rfl ?_)⟩
    simp only [φ,Project.Formula.satisfies_forall_iff,Project.Formula.satisfies_imp_iff,Project.Formula.satisfies_exists_iff,
      Project.Formula.satisfies_conj_iff,Project.Formula.satisfies_orderedPairMem_iff (KuratowskiZF.interpretation hM),
      (KuratowskiZF.interpretation hM).realizes,rebase_at hM]
    rfl) (by
    intro e empty s es
    obtain rfl := fn.1.2 e s x es (zero e empty)
    exact ⟨c,q,start,first⟩) (by
    intro i hi ih k sk s ks
    obtain ⟨u,_,iu⟩ := fn.2.2 i hi
    obtain ⟨d,y,uc,ry⟩ := ih u iu
    obtain ⟨_,_,e,v,uc',sc,su,shift,_⟩ := step i k u s sk iu ks
    obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective uc uc'
    obtain ⟨v',rv,shift'⟩ := rebase_next hM ow ry su
    obtain rfl := shift_unique hM ow shift shift'
    exact ⟨e,v,sc,rv⟩)
  obtain ⟨_,_,code,rb⟩ := all j (fn.input_mem_of_pairMember jt) t jt
  obtain ⟨rfl,rfl⟩ := (KuratowskiZF.interpretation hM).injective tc code
  exact rb

end PPAC.Migration.HenkinRebase
