/- Source ProbeWords.Path.transition / DirectedSystem. Right multiplication
uses only the original left-cancel monoid; no injective transition premise. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbePath

namespace PPAC.Migration.ConstructionProbeTransitions
ppac_model M in_universe u
open ForcingDiagramOrder (Product product product_semantics)
open ForcingDiagramPoset (LeftCancelMonoid)
open ConstructionFractionOrder (NatLe)
open ConstructionProbePath
set_option maxRecDepth 8192

theorem product_closed {D mul e x y z : M.Carrier .set} (hm : LeftCancelMonoid D mul e)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D)
    (hy : (Project.FirstOrderSemantics.reduct M).mem y D) (hp : Product mul x y z) :
    (Project.FirstOrderSemantics.reduct M).mem z D := by
  obtain ⟨z',hz,hp'⟩ := (hm.2.1 x hx).1 y hy
  exact ((hm.2.1 x hx).2.1 y z' z hy hp' hp) ▸ hz

def Transition (D mul F i j x y : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem x D ∧ ∃ f, Product F i j f ∧ Product mul x f y

theorem transition_total {w D mul e zero a node F i j x : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hp : Path w D mul e zero a node)
    (hF : FactorTable w D mul node F)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i w)
    (hj : (Project.FirstOrderSemantics.reduct M).mem j w) (hij : NatLe i j)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D) :
    ∃ y, (Project.FirstOrderSemantics.reduct M).mem y D ∧ Transition D mul F i j x y := by
  obtain ⟨f,hf⟩ := hp.2.2.2.1 i j hi hj hij
  obtain ⟨ni,nj,hni,hnj,hfD,hprod⟩ := hf
  obtain ⟨y,hy,hxy⟩ := (hm.2.1 x hx).1 f hfD
  exact ⟨y,hy,hx,f,(hF i j f).mpr ⟨hi,hj,hij,ni,nj,hni,hnj,hfD,hprod⟩,hxy⟩

theorem transition_unique {w D mul e zero a node F i j x y z : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hp : Path w D mul e zero a node)
    (hF : FactorTable w D mul node F)
    (hy : Transition D mul F i j x y) (hz : Transition D mul F i j x z) : y = z := by
  obtain ⟨hx,f,hf,hxy⟩ := hy
  obtain ⟨_,g,hg,hxz⟩ := hz
  have hf' := ((hF i j f).mp hf).2.2.2
  have hg' := ((hF i j g).mp hg).2.2.2
  have he := factor_unique hm hp.1 hf' hg'
  subst g
  obtain ⟨_,_,_,_,hfD,_⟩ := hf'
  exact (hm.2.1 x hx).2.1 f y z hfD hxy hxz

theorem transition_closed {w D mul e node F i j x y : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (h : Transition D mul F i j x y) : (Project.FirstOrderSemantics.reduct M).mem y D := by
  obtain ⟨hx,f,hf,hxy⟩ := h
  obtain ⟨_,_,_,ni,nj,_,_,hfD,_⟩ := (hF i j f).mp hf
  exact product_closed hm hx hfD hxy

theorem transition_self {w D mul e zero a node F T i x : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hL : TableLaws w mul e zero a node F T)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i w)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D) : Transition D mul F i i x x :=
  ⟨hx,e,hL.1 i hi,((hm.1.2 x hx x).2).mpr rfl⟩

theorem transition_comp {w D mul e zero a node F T i j k x y z : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hL : TableLaws w mul e zero a node F T)
    (hxy : Transition D mul F i j x y) (hyz : Transition D mul F j k y z) :
    Transition D mul F i k x z := by
  obtain ⟨hx,f,hf,hxf⟩ := hxy
  obtain ⟨_,g,hg,hyg⟩ := hyz
  obtain ⟨_,_,_,ni,nj,_,_,hfD,_⟩ := (hF i j f).mp hf
  obtain ⟨_,_,_,nj',nk,_,_,hgD,_⟩ := (hF j k g).mp hg
  obtain ⟨fg,_,hfg⟩ := (hm.2.1 f hfD).1 g hgD
  exact ⟨hx,fg,hL.2.2.1 i j k f g fg hf hg hfg,
    (hm.2.2 x f g y fg z hx hfD hgD hxf hfg).mp hyg⟩

theorem transition_left {w D mul e node F i j b x y bx byv : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hbx : Product mul b x bx) (hby : Product mul b y byv)
    (hxy : Transition D mul F i j x y) : Transition D mul F i j bx byv := by
  obtain ⟨hx,f,hf,hxf⟩ := hxy
  obtain ⟨_,_,_,ni,nj,_,_,hfD,_⟩ := (hF i j f).mp hf
  exact ⟨product_closed hm hb hx hbx,f,hf,(hm.2.2 b x f bx y byv hb hx hfD hbx hxf).mpr hby⟩

def transition {m : Nat} (D mul F i j x y : Fin m) : Project.Formula 1 m :=
  .conj (.mem (.bound x) (.bound D)) (.existsE (.conj
    (ProjectSyntax.encode id (product F.succ i.succ j.succ 0))
    (ProjectSyntax.encode id (product mul.succ x.succ 0 y.succ))))

interpret_project_formula transition {m} (D mul F i j x y) ↔ Transition
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), product_semantics (M := M)]

/-- The relation defining equality of source direct-limit representatives. -/
def Meets (w D mul F i x j y : M.Carrier .set) : Prop :=
  ∃ k z, (Project.FirstOrderSemantics.reduct M).mem k w ∧
    Transition D mul F i k x z ∧ Transition D mul F j k y z

theorem meets_refl {w D mul e zero a node F T i x : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hL : TableLaws w mul e zero a node F T)
    (hi : (Project.FirstOrderSemantics.reduct M).mem i w)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D) : Meets w D mul F i x i x :=
  ⟨i,x,hi,transition_self hm hL hi hx,transition_self hm hL hi hx⟩

theorem meets_symm {w D mul F i x j y : M.Carrier .set}
    (h : Meets w D mul F i x j y) : Meets w D mul F j y i x := by
  obtain ⟨k,z,hk,hx,hy⟩ := h
  exact ⟨k,z,hk,hy,hx⟩

theorem meets_trans (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero a node F T i x j y k z : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hm : LeftCancelMonoid D mul e) (hp : Path w D mul e zero a node)
    (hF : FactorTable w D mul node F) (hL : TableLaws w mul e zero a node F T)
    (hxy : Meets w D mul F i x j y) (hyz : Meets w D mul F j y k z) :
    Meets w D mul F i x k z := by
  obtain ⟨r,v,hr,hxv,hyv⟩ := hxy
  obtain ⟨s,t,hs,hyt,hzt⟩ := hyz
  have upper : ∃ q, (Project.FirstOrderSemantics.reduct M).mem q w ∧ NatLe r q ∧ NatLe s q := by
    rcases ConstructionFractionOrder.nat_compare hM hw hr hs with he | hrs | hsr
    · exact ⟨s,hs,Or.inl he,Or.inl rfl⟩
    · exact ⟨s,hs,Or.inr hrs,Or.inl rfl⟩
    · exact ⟨r,hr,Or.inl rfl,Or.inr hsr⟩
  obtain ⟨q,hq,hrq,hsq⟩ := upper
  obtain ⟨v',_,hvv⟩ := transition_total hm hp hF hr hq hrq (transition_closed hm hF hxv)
  obtain ⟨t',_,htt⟩ := transition_total hm hp hF hs hq hsq (transition_closed hm hF hzt)
  have he := transition_unique hm hp hF (transition_comp hm hF hL hyv hvv) (transition_comp hm hF hL hyt htt)
  exact ⟨q,t',hq,he ▸ transition_comp hm hF hL hxv hvv,transition_comp hm hF hL hzt htt⟩

theorem meets_transition {w D mul e zero a node F T i j x y : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hL : TableLaws w mul e zero a node F T)
    (h : Transition D mul F i j x y) : Meets w D mul F i x j y := by
  have hcopy := h
  obtain ⟨_,f,hf,_⟩ := hcopy
  have hj := ((hF i j f).mp hf).2.1
  exact ⟨j,y,hj,h,transition_self hm hL hj (transition_closed hm hF h)⟩

theorem meets_left {w D mul e node F i j b x y bx byv : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hbx : Product mul b x bx) (hby : Product mul b y byv)
    (h : Meets w D mul F i x j y) : Meets w D mul F i bx j byv := by
  obtain ⟨k,z,hk,hxz,hyz⟩ := h
  obtain ⟨bz,_,hbz⟩ := (hm.2.1 b hb).1 z (transition_closed hm hF hxz)
  exact ⟨k,bz,hk,transition_left hm hF hb hbx hbz hxz,transition_left hm hF hb hby hbz hyz⟩

theorem meets_reflect_left {w D mul e node F i j b x y bx byv : M.Carrier .set}
    (hm : LeftCancelMonoid D mul e) (hF : FactorTable w D mul node F)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hx : (Project.FirstOrderSemantics.reduct M).mem x D)
    (hy : (Project.FirstOrderSemantics.reduct M).mem y D)
    (hbx : Product mul b x bx) (hby : Product mul b y byv)
    (h : Meets w D mul F i bx j byv) : Meets w D mul F i x j y := by
  obtain ⟨k,z,hk,hbxz,hbyz⟩ := h
  obtain ⟨_,f,hf,hbxf⟩ := hbxz
  obtain ⟨_,g,hg,hbyg⟩ := hbyz
  obtain ⟨_,_,_,ni,nk,_,_,hfD,_⟩ := (hF i k f).mp hf
  obtain ⟨_,_,_,nj,nk',_,_,hgD,_⟩ := (hF j k g).mp hg
  obtain ⟨xf,hxfD,hxf⟩ := (hm.2.1 x hx).1 f hfD
  obtain ⟨yg,hygD,hyg⟩ := (hm.2.1 y hy).1 g hgD
  have hbxf' := (hm.2.2 b x f bx xf z hb hx hfD hbx hxf).mp hbxf
  have hbyg' := (hm.2.2 b y g byv yg z hb hy hgD hby hyg).mp hbyg
  have he := (hm.2.1 b hb).2.2 xf yg z hxfD hygD hbxf' hbyg'
  exact ⟨k,yg,hk,⟨hx,f,hf,he ▸ hxf⟩,hy,g,hg,hyg⟩

def MeetsLaws (w D mul F : M.Carrier .set) : Prop :=
  (∀ i x, (Project.FirstOrderSemantics.reduct M).mem i w →
    (Project.FirstOrderSemantics.reduct M).mem x D → Meets w D mul F i x i x) ∧
  (∀ i x j y, Meets w D mul F i x j y → Meets w D mul F j y i x) ∧
  (∀ i x j y k z, Meets w D mul F i x j y → Meets w D mul F j y k z → Meets w D mul F i x k z) ∧
  (∀ i j x y, Transition D mul F i j x y → Meets w D mul F i x j y) ∧
  (∀ i j b x y bx byv, (Project.FirstOrderSemantics.reduct M).mem b D →
    (Project.FirstOrderSemantics.reduct M).mem x D → (Project.FirstOrderSemantics.reduct M).mem y D →
    Product mul b x bx → Product mul b y byv →
      (Meets w D mul F i bx j byv ↔ Meets w D mul F i x j y))

def meets {m : Nat} (w D mul F i x j y : Fin m) : Project.Formula 1 m :=
  .existsE (.existsE (.conj (.mem (.bound 1) (.bound w.succ.succ))
    (.conj (transition D.succ.succ mul.succ.succ F.succ.succ i.succ.succ 1 x.succ.succ 0)
      (transition D.succ.succ mul.succ.succ F.succ.succ j.succ.succ 1 y.succ.succ 0))))

interpret_project_formula meets {m} (w D mul F i x j y) ↔ Meets
  closed_with [transition_freeClosed]
  interpreted_with [transition_semantics hM]

theorem meets_laws (hM : FirstOrder.Theory.Models M nativeZF)
    {w D mul e zero a node F T : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hm : LeftCancelMonoid D mul e) (hp : Path w D mul e zero a node)
    (hF : FactorTable w D mul node F) (hL : TableLaws w mul e zero a node F T) : MeetsLaws w D mul F := by
  refine ⟨fun i x hi hx => meets_refl hm hL hi hx,fun i x j y h => meets_symm h,
    fun i x j y k z hxy hyz => meets_trans hM hw hm hp hF hL hxy hyz,
    fun i j x y h => meets_transition hm hF hL h,?_⟩
  intro i j b x y bx byv hb hx hy hbx hby
  exact ⟨meets_reflect_left hm hF hb hx hy hbx hby,meets_left hm hF hb hbx hby⟩

end PPAC.Migration.ConstructionProbeTransitions
