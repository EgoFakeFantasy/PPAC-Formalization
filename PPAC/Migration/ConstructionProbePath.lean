/- Pinned ProbeWords.Path factor/terminal: internal graphs, not host choices.
The original left-cancellative monoid and bounded increasing path remain inputs. -/
import PPAC.Migration.ConstructionValueGraphs
import PPAC.Migration.DefinableBinaryOperation
import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionBaseCostBound
import PPAC.Migration.ModelRelationSchema

namespace PPAC.Migration.ConstructionProbePath
ppac_model M in_universe u
open ForcingDiagramOrder (Product product product_semantics)
open ForcingDiagramPoset (LeftCancelMonoid)
open ForcingConditionGraphs (function_unique function_input)
open ForcingSupportSize (MapsTo)
open ConstructionFractionOrder (NatLe nat_compare)
open ConstructionBaseCostBound (natLeF natLeF_freeClosed natLeF_semantics)
set_option maxRecDepth 8192

def Factor (D mul node i j f : M.Carrier .set) : Prop :=
  ∃ ni nj, PureKuratowski.PairMember M i ni node ∧ PureKuratowski.PairMember M j nj node ∧
    (Project.FirstOrderSemantics.reduct M).mem f D ∧ Product mul ni f nj

def Terminal (D mul node a i t : M.Carrier .set) : Prop :=
  ∃ ni, PureKuratowski.PairMember M i ni node ∧ (Project.FirstOrderSemantics.reduct M).mem t D ∧ Product mul ni t a

def Path (w D mul e zero a node : M.Carrier .set) : Prop :=
  MapsTo w D node ∧ (Project.FirstOrderSemantics.reduct M).mem a D ∧ PureKuratowski.PairMember M zero e node ∧
    (∀ i j, (Project.FirstOrderSemantics.reduct M).mem i w → (Project.FirstOrderSemantics.reduct M).mem j w →
      NatLe i j → ∃ f, Factor D mul node i j f) ∧
    (∀ i, (Project.FirstOrderSemantics.reduct M).mem i w → ∃ t, Terminal D mul node a i t)

theorem factor_unique {w D mul e node i j f g : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hn : MapsTo w D node)
    (hf : Factor D mul node i j f) (hg : Factor D mul node i j g) : f = g := by
  obtain ⟨ni,nj,hi,hj,hfD,hf⟩ := hf
  obtain ⟨ni',nj',hi',hj',hgD,hg⟩ := hg
  have ei := function_unique hn.1 hi' hi
  have ej := function_unique hn.1 hj' hj
  subst ni'; subst nj'
  exact (hm.2.1 ni (hn.2 i ni hi)).2.2 f g nj hfD hgD hf hg

theorem terminal_unique {w D mul e node a i f g : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hn : MapsTo w D node)
    (hf : Terminal D mul node a i f) (hg : Terminal D mul node a i g) : f = g := by
  obtain ⟨ni,hi,hfD,hf⟩ := hf
  obtain ⟨ni',hi',hgD,hg⟩ := hg
  have ei := function_unique hn.1 hi' hi
  subst ni'
  exact (hm.2.1 ni (hn.2 i ni hi)).2.2 f g a hfD hgD hf hg

theorem factor_self {w D mul e node i : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hn : MapsTo w D node)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i w) : Factor D mul node i i e := by
  obtain ⟨ni,hni,_⟩ := hn.1.2 i hi
  exact ⟨ni,ni,hni,hni,hm.1.1,((hm.1.2 ni (hn.2 i ni hni) ni).2).mpr rfl⟩

theorem factor_trans {w D mul e node i j k f g h : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hn : MapsTo w D node)
    (hf : Factor D mul node i j f) (hg : Factor D mul node j k g) (hh : Product mul f g h) :
    Factor D mul node i k h := by
  obtain ⟨ni,nj,hi,hj,hfD,hf⟩ := hf
  obtain ⟨nj',nk,hj',hk,hgD,hg⟩ := hg
  have ej := function_unique hn.1 hj' hj
  subst nj'
  obtain ⟨h',hhD,hh'⟩ := (hm.2.1 f hfD).1 g hgD
  have eh := (hm.2.1 f hfD).2.1 g h h' hgD hh hh'
  subst h'
  exact ⟨ni,nk,hi,hk,hhD,(hm.2.2 ni f g nj h nk (hn.2 i ni hi) hfD hgD hf hh).mp hg⟩

theorem factor_terminal {w D mul e node a i j f t v : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hn : MapsTo w D node)
    (hf : Factor D mul node i j f) (ht : Terminal D mul node a j t) (hv : Product mul f t v) :
    Terminal D mul node a i v := by
  obtain ⟨ni,nj,hi,hj,hfD,hf⟩ := hf
  obtain ⟨nj',hj',htD,ht⟩ := ht
  have ej := function_unique hn.1 hj' hj
  subst nj'
  obtain ⟨v',hvD,hv'⟩ := (hm.2.1 f hfD).1 t htD
  have ev := (hm.2.1 f hfD).2.1 t v v' htD hv hv'
  subst v'
  exact ⟨ni,hi,hvD,(hm.2.2 ni f t nj v a (hn.2 i ni hi) hfD htD hf hv).mp ht⟩

theorem terminal_zero {w D mul e zero a node t : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hn : MapsTo w D node)
    (hz : PureKuratowski.PairMember M zero e node) (ht : Terminal D mul node a zero t) : t = a := by
  obtain ⟨ni,hi,htD,ht⟩ := ht
  have he := function_unique hn.1 hi hz
  subst ni
  exact (((hm.1.2 t htD a).1).mp ht).symm

infer_project_model factor {m} (D mul node i j f) ↔ Factor

def terminal {m : Nat} (D mul node a i t : Fin m) : Project.Formula 1 m :=
  project_from Terminal {m} (D mul node a i t) atom_rules []

infer_project_contract terminal {m} (D mul node a i t) ↔ Terminal

def path {m : Nat} (w D mul e zero a node : Fin m) : Project.Formula 1 m :=
  project_from Path {m} (w D mul e zero a node) atom_rules [NatLe ↦ (model_args% natLeF)]

certify_project_model path {m} (w D mul e zero a node) ↔ Path
  using [source_encoding, source_edge, project_source_rule ForcingSupportSize.mapsTo, natLeF, factor, terminal]

def OrderedPair (w p : M.Carrier .set) : Prop := ∃ i j,
  (Project.FirstOrderSemantics.reduct M).mem i w ∧ (Project.FirstOrderSemantics.reduct M).mem j w ∧
    NatLe i j ∧ PureKuratowski.Code M p i j

def orderedPair {m : Nat} (w p : Fin m) : Project.Formula 1 m := .existsE (.existsE
  (.conj (.mem (.bound 1) (.bound w.succ.succ)) (.conj (.mem (.bound 0) (.bound w.succ.succ))
    (.conj (natLeF (1 : Fin (m+2)) 0) (PureKuratowskiProject.code (.bound p.succ.succ) (.bound 1) (.bound 0))))))

infer_project_contract orderedPair {m} (w p) ↔ OrderedPair

def OrderedPairs (w pairs : M.Carrier .set) : Prop :=
  ∀ p, (Project.FirstOrderSemantics.reduct M).mem p pairs ↔ OrderedPair w p

theorem exists_ordered_pairs (hM : FirstOrder.Theory.Models M nativeZF) (w : M.Carrier .set) :
    ∃ pairs, OrderedPairs w pairs := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨all,ha⟩ := ZF.exists_cartesianProduct hZF (KuratowskiZF.interpretation hM) w w
  let schema : Project.UnarySchema 1 := { body := orderedPair 1 0, freeClosed := orderedPair_freeClosed _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 1 := { bound := fun _ => w, free := fun _ => w }
  apply ExactSeparation.bounded hZF schema env all (fun p => orderedPair_semantics hM (env.push p) 1 0)
  rintro p ⟨i,j,hi,hj,_,hc⟩
  exact (ha p).mpr ⟨i,hi,j,hj,hc⟩

def factorPair {m : Nat} (D mul node p f : Fin m) : Project.Formula 1 m := .existsE (.existsE
  (.conj (PureKuratowskiProject.code (.bound p.succ.succ) (.bound 1) (.bound 0))
    (factor D.succ.succ mul.succ.succ node.succ.succ 1 0 f.succ.succ)))

theorem factorPair_freeClosed {m : Nat} (D mul node p f : Fin m) : (factorPair D mul node p f).FreeClosed := by
  simp -implicitDefEqProofs [factorPair,Definitional.Formula.FreeClosed,PureKuratowskiProject.code,factor_freeClosed]

model_theorem factorPair_semantics ⟪modelFormulaEnvironment⟫ (D mul node p f : Fin m) :
    Project.Formula.satisfies env (factorPair D mul node p f) ↔ ∃ i j,
      PureKuratowski.Code M (env.bound p) i j ∧ Factor (env.bound D) (env.bound mul) (env.bound node) i j (env.bound f) := by
  simp only [factorPair,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
    KuratowskiZF.code_correct hM,Project.Term.eval_bound,factor_semantics hM]
  rfl

def FactorTable (w D mul node F : M.Carrier .set) : Prop := ∀ i j f, Product F i j f ↔
  (Project.FirstOrderSemantics.reduct M).mem i w ∧ (Project.FirstOrderSemantics.reduct M).mem j w ∧
    NatLe i j ∧ Factor D mul node i j f

def TerminalTable (w D mul node a T : M.Carrier .set) : Prop := ∀ i t,
  PureKuratowski.PairMember M i t T ↔ (Project.FirstOrderSemantics.reduct M).mem i w ∧ Terminal D mul node a i t

theorem exists_factor_table (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero a node pairs : M.Carrier .set} (hm : LeftCancelMonoid D mul e)
    (hp : Path w D mul e zero a node) (hPairs : OrderedPairs w pairs) :
    ∃ F, MapsTo pairs D F ∧ FactorTable w D mul node F := by
  bind_model_schema schema env he := factorPair [D, mul, node]
    free_at w in_model M using hM (p f) => ∃ i j, PureKuratowski.Code M p i j ∧ Factor D mul node i j f
  obtain ⟨F,hF,edge⟩ := DefinableOperation.bounded_binary_graph hM schema env he
    (right := fun i j => (Project.FirstOrderSemantics.reduct M).mem j w ∧ NatLe i j)
    (fun p => (hPairs p).trans ⟨fun ⟨i,j,hi,hj,hij,c⟩ => ⟨i,j,hi,⟨hj,hij⟩,c⟩,
      fun ⟨i,j,hi,⟨hj,hij⟩,c⟩ => ⟨i,j,hi,hj,hij,c⟩⟩) (fun i j hi ⟨hj,hij⟩ => by
      obtain ⟨f,hf⟩ := hp.2.2.2.1 i j hi hj hij
      have hfD : (Project.FirstOrderSemantics.reduct M).mem f D := by
        obtain ⟨_,_,_,_,h,_⟩ := hf
        exact h
      exact ⟨f,hfD,hf⟩) (fun _ _ _ _ _ _ hf hg => factor_unique hm hp.1 hf hg)
  exact ⟨F,hF,fun i j f => (edge i j f).trans ⟨fun ⟨hi,⟨hj,hij⟩,hf⟩ => ⟨hi,hj,hij,hf⟩,
    fun ⟨hi,hj,hij,hf⟩ => ⟨hi,⟨hj,hij⟩,hf⟩⟩⟩

theorem exists_terminal_table (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero a node : M.Carrier .set} (hm : LeftCancelMonoid D mul e)
    (hp : Path w D mul e zero a node) : ∃ T, MapsTo w D T ∧ TerminalTable w D mul node a T := by
  bind_model_schema schema env he := terminal [D, mul, node, a]
    free_at w in_model M using hM (i t) => Terminal D mul node a i t
  exact ConstructionValueGraphs.of_typed (D := w) (B := D) hM schema env he
    (fun i hi => (hp.2.2.2.2 i hi).imp fun _ h => ⟨h.choose_spec.2.1,h⟩)
    (fun _ _ _ _ => terminal_unique hm hp.1)

def TableLaws (w mul e zero a node F T : M.Carrier .set) : Prop :=
  (∀ i, (Project.FirstOrderSemantics.reduct M).mem i w → Product F i i e) ∧
  (∀ i n, (Project.FirstOrderSemantics.reduct M).mem i w → PureKuratowski.PairMember M i n node → Product F zero i n) ∧
  (∀ i j k f g h, Product F i j f → Product F j k g → Product mul f g h → Product F i k h) ∧
  PureKuratowski.PairMember M zero a T ∧
  (∀ i j f t v, Product F i j f → PureKuratowski.PairMember M j t T → Product mul f t v → PureKuratowski.PairMember M i v T)

theorem table_laws (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero a node F T : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hm : LeftCancelMonoid D mul e) (hp : Path w D mul e zero a node)
    (hF : FactorTable w D mul node F) (hT : TerminalTable w D mul node a T) : TableLaws w mul e zero a node F T := by
  have hzw := function_input hp.1.1 hp.2.2.1
  refine ⟨fun i hi => (hF i i e).mpr ⟨hi,hi,Or.inl rfl,factor_self hm hp.1 hi⟩,?_,?_,?_,?_⟩
  · intro i n hi hin
    have hzi : NatLe zero i := by
      rcases nat_compare hM hw hzw hi with he | hzi | hiz
      · exact Or.inl he
      · exact Or.inr hzi
      · exact (hz i hiz).elim
    exact (hF zero i n).mpr ⟨hzw,hi,hzi,e,n,hp.2.2.1,hin,hp.1.2 i n hin,
      ((hm.1.2 n (hp.1.2 i n hin) n).1).mpr rfl⟩
  · intro i j k f g h hij hjk hfg
    obtain ⟨hi,hj,hij,hf⟩ := (hF i j f).mp hij
    obtain ⟨_,hk,hjk,hg⟩ := (hF j k g).mp hjk
    have hik : NatLe i k := by
      rcases hij with he | hij
      · exact he.symm ▸ hjk
      · rcases hjk with he | hjk
        · exact Or.inr (he ▸ hij)
        · exact Or.inr ((hw.members_areOrdinals (ModelTransfer.project_models_iff.mp hM) k hk).transitive j hjk i hij)
    exact (hF i k h).mpr ⟨hi,hk,hik,factor_trans hm hp.1 hf hg hfg⟩
  · exact (hT zero a).mpr ⟨hzw,e,hp.2.2.1,hp.2.1,((hm.1.2 a hp.2.1 a).1).mpr rfl⟩
  · intro i j f t v hf ht hft
    obtain ⟨hi,_,_,hf⟩ := (hF i j f).mp hf
    obtain ⟨_,ht⟩ := (hT j t).mp ht
    exact (hT i v).mpr ⟨hi,factor_terminal hm hp.1 hf ht hft⟩

infer_project_model factorTable {m} (w D mul node F) ↔ FactorTable
  atom_rules [NatLe ↦ (model_args% natLeF)]

def terminalTable {m : Nat} (w D mul node a T : Fin m) : Project.Formula 1 m := project_from TerminalTable {m} (w D mul node a T) atom_rules []

infer_project_contract terminalTable {m} (w D mul node a T) ↔ TerminalTable

end PPAC.Migration.ConstructionProbePath
