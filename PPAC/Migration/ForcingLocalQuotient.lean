/- Pinned LocalQuotients.localSetoid/LocalQuotient/ofName/ofName_eq.
Reuse the already adopted MergerCopies/LabelSet pattern: native Separation,
functional image and exact function graph. No representative choice or
host Quotient is used for the object collection. -/
import PPAC.Migration.ClassQuotient
import PPAC.Migration.ForcingLocalAtomic
import PPAC.Migration.DefinableOperation

namespace PPAC.Migration.ForcingLocalQuotient
ppac_model M in_universe u
open Source (Formula)
open Source.SetLanguage (args2)
open ForcingMapConditions (MapRel)
open ForcingLocalAtomic (EqG eqG)
open ForcingSupportSize (MapsTo)
open ForcingProductFamily (Presentation)
open ForcingProductSymmetry (orderFormula)
open ReplacementPredicates (paramsUp)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Class {k : Nat} (R : Formula (k+2)) (env : Fin k → M.Carrier .set)
    (W g r X sigma cls : M.Carrier .set) : Prop :=
  ∀ tau, (Project.FirstOrderSemantics.reduct M).mem tau cls ↔
    (Project.FirstOrderSemantics.reduct M).mem tau X ∧ EqG R env W g r sigma tau

def eqClass {k m : Nat} (R : Formula (k+2)) (rho : Fin k → Fin m)
    (W g r X sigma cls : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) cls.castSucc).iff
    ((Formula.mem (Fin.last m) X.castSucc).conj
      (eqG R (paramsUp rho) W.castSucc g.castSucc r.castSucc sigma.castSucc (Fin.last m))))

theorem eqClass_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (R : Formula (k+2)) (rho : Fin k → Fin m) (W g r X sigma cls : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (eqClass R rho W g r X sigma cls) ↔
      Class R (fun j => env (rho j)) (env W) (env g) (env r) (env X) (env sigma) (env cls) := by
  simp only [eqClass,Class,Source.Formula.iff,Formula.Realize,ForcingLocalAtomic.eqG_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h x => ⟨(h x).1,(h x).2⟩,fun h x => ⟨(h x).mp,(h x).mpr⟩⟩

family_theorem exists_class ⟪binaryRelationModelAssignment [n => k, params => env]⟫ (W g r X sigma : M.Carrier .set) :
    ∃ cls, Class R env W g r X sigma cls := by
  let params : Fin (k+4) → M.Carrier .set := Fin.addCases env (Fin.cases W (Fin.cases g (args2 r sigma)))
  let up : Fin k → Fin (k+4) := Fin.castAdd 4
  let wi : Fin (k+4) := Fin.natAdd k 0
  let gi : Fin (k+4) := Fin.natAdd k 1
  let ri : Fin (k+4) := Fin.natAdd k 2
  let si : Fin (k+4) := Fin.natAdd k 3
  let query := eqG R (paramsUp up) wi.castSucc gi.castSucc ri.castSucc si.castSucc (Fin.last (k+4))
  have hq : ∀ tau, Formula.Realize (Project.FirstOrderSemantics.reduct M).mem
      (Fin.lastCases tau params) query ↔ EqG R env W g r sigma tau := by
    intro tau
    simp only [query,ForcingLocalAtomic.eqG_semantics (M := M),params,up,wi,gi,ri,si,paramsUp,
      Fin.lastCases_last,Fin.lastCases_castSucc,Fin.addCases_left,Fin.addCases_right,Fin.cases_zero]
    rfl
  have sep := (GodelDefOutput.separation_semantics (Project.FirstOrderSemantics.reduct M).mem query).mp
    ((Translation.realizes_sentence M _).mp ((SeparationSyntax.source_separation query).semantically_entails M hM))
  obtain ⟨cls,hcls⟩ := sep params X
  exact ⟨cls,fun tau => (hcls tau).trans (and_congr Iff.rfl (hq tau))⟩

model_theorem class_unique ⟪modelRelationArity⟫ {env : Fin k → M.Carrier .set} {W g r X sigma c d : M.Carrier .set}
    (hc : Class R env W g r X sigma c) (hd : Class R env W g r X sigma d) : c = d :=
  (ModelTransfer.extensionality hM).eq_of_same_members c d (fun tau => (hc tau).trans (hd tau).symm)

def Classes {k : Nat} (R : Formula (k+2)) (env : Fin k → M.Carrier .set)
    (W g r X Q : M.Carrier .set) : Prop :=
  ∀ cls, (Project.FirstOrderSemantics.reduct M).mem cls Q ↔
    ∃ sigma, (Project.FirstOrderSemantics.reduct M).mem sigma X ∧ Class R env W g r X sigma cls

def classes {k m : Nat} (R : Formula (k+2)) (rho : Fin k → Fin m)
    (W g r X Q : Fin m) : Formula m :=
  .all ((Formula.mem (Fin.last m) Q.castSucc).iff
    (.ex ((Formula.mem (Fin.last (m+1)) X.castSucc.castSucc).conj
      (eqClass R (paramsUp (paramsUp rho)) W.castSucc.castSucc g.castSucc.castSucc r.castSucc.castSucc
        X.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc))))

theorem classes_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (R : Formula (k+2)) (rho : Fin k → Fin m) (W g r X Q : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (classes R rho W g r X Q) ↔
      Classes R (fun j => env (rho j)) (env W) (env g) (env r) (env X) (env Q) := by
  simp only [classes,Classes,Source.Formula.iff,Formula.Realize,eqClass_semantics (M := M),
    paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h x => ⟨(h x).1,(h x).2⟩,fun h x => ⟨(h x).mp,(h x).mpr⟩⟩

def Projection {k : Nat} (R : Formula (k+2)) (env : Fin k → M.Carrier .set)
    (W g r X f : M.Carrier .set) : Prop :=
  ∀ sigma cls, PureKuratowski.PairMember M sigma cls f ↔
    (Project.FirstOrderSemantics.reduct M).mem sigma X ∧ Class R env W g r X sigma cls

def projection {k m : Nat} (R : Formula (k+2)) (rho : Fin k → Fin m)
    (W g r X f : Fin m) : Formula m :=
  .all (.all ((Source.SetLanguage.edge f.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))).iff
    ((Formula.mem (Fin.last m).castSucc X.castSucc.castSucc).conj
      (eqClass R (paramsUp (paramsUp rho)) W.castSucc.castSucc g.castSucc.castSucc r.castSucc.castSucc
        X.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))))))

theorem projection_semantics {k m : Nat} (env : Fin m → M.Carrier .set)
    (R : Formula (k+2)) (rho : Fin k → Fin m) (W g r X f : Fin m) :
    Formula.Realize (Project.FirstOrderSemantics.reduct M).mem env (projection R rho W g r X f) ↔
      Projection R (fun j => env (rho j)) (env W) (env g) (env r) (env X) (env f) := by
  simp only [projection,Projection,Source.Formula.iff,Formula.Realize,KuratowskiZF.source_edge,
    eqClass_semantics (M := M),paramsUp,Fin.lastCases_last,Fin.lastCases_castSucc]
  exact ⟨fun h x y => ⟨(h x y).1,(h x y).2⟩,fun h x y => ⟨(h x y).mp,(h x y).mpr⟩⟩

/-- The native functional image is the exact quotient carrier; the existing
native function constructor retains the exact representative-to-class graph. -/
family_theorem exists_quotient ⟪binaryRelationModelAssignment [n => k, params => env]⟫ (W g r X : M.Carrier .set) :
    ∃ Q f, MapsTo X Q f ∧ Classes R env W g r X Q ∧ Projection R env W g r X f := by
  let params : Fin (k+4) → M.Carrier .set := Fin.addCases env (Fin.cases W (Fin.cases g (args2 r X)))
  let up : Fin k → Fin (k+4) := Fin.castAdd 4
  let wi : Fin (k+4) := Fin.natAdd k 0
  let gi : Fin (k+4) := Fin.natAdd k 1
  let ri : Fin (k+4) := Fin.natAdd k 2
  let xi : Fin (k+4) := Fin.natAdd k 3
  let query := eqClass R (paramsUp (paramsUp up)) wi.castSucc.castSucc gi.castSucc.castSucc
    ri.castSucc.castSucc xi.castSucc.castSucc (Fin.last (k+4)).castSucc (Fin.last (k+4+1))
  let penv : SetTheory.Env (Project.FirstOrderSemantics.reduct M) (k+4) :=
    { bound := fun i => params i.rev, free := fun _ => X }
  have hRel : ∀ sigma cls, (ProjectSyntax.binary query).denote penv sigma cls ↔ Class R env W g r X sigma cls := by
    intro sigma cls
    rw [ForcingMapConditions.binary_semantics hM query params X sigma cls]
    simp only [MapRel,query,eqClass_semantics (M := M),params,up,wi,gi,ri,xi,paramsUp,
      Fin.lastCases_last,Fin.lastCases_castSucc,Fin.addCases_left,Fin.addCases_right,
      Fin.cases_zero]
    rfl
  let op : DefinableOperation (M := M) X (Class R env W g r X) :=
    ⟨_,(ProjectSyntax.binary query),penv,hRel,fun x _ => exists_class hM R env W g r X x,fun _ _ _ _ => class_unique hM⟩
  exact op.image_graph hM

theorem projection_onto {k : Nat} {R : Formula (k+2)} {env : Fin k → M.Carrier .set}
    {W g r X Q f cls : M.Carrier .set}
    (hQ : Classes R env W g r X Q) (hf : Projection R env W g r X f)
    (hc : (Project.FirstOrderSemantics.reduct M).mem cls Q) :
    ∃ sigma, (Project.FirstOrderSemantics.reduct M).mem sigma X ∧ PureKuratowski.PairMember M sigma cls f := by
  obtain ⟨sigma,hs,hcls⟩ := (hQ cls).mp hc
  exact ⟨sigma,hs,(hf sigma cls).mpr ⟨hs,hcls⟩⟩

model_theorem class_eq_iff (hM : FirstOrder.Theory.Models M nativeZF) ⟪diagramAssignment⟫ (mul : Fin k)
    {I K B w e g r X sigma tau c d : M.Carrier .set}
    ⟪eligibleMonoidPresentation⟫
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hr : ForcingSupportSize.Injection (env (rho 0)) I r)
    (ht : (Project.FirstOrderSemantics.reduct M).mem tau X)
    (hc : Class (orderFormula (rho 0) mul) env (env (rho 6)) g r X sigma c)
    (hd : Class (orderFormula (rho 0) mul) env (env (rho 6)) g r X tau d) :
    c = d ↔ EqG (orderFormula (rho 0) mul) env (env (rho 6)) g r sigma tau := by
  exact ClassQuotient.eq_iff hM (R := EqG (orderFormula (rho 0) mul) env (env (rho 6)) g r) ht
    (ForcingLocalAtomic.eqG_refl hM env rho mul hm hp hg hr tau) (fun {_a _b} h => ForcingLocalAtomic.eqG_symm hM h)
    (fun {_a _b _c} h g => ForcingLocalAtomic.eqG_trans hM env rho mul hm hp hg hr h g) hc hd

def EqualityLaw {k : Nat} (R : Formula (k+2)) (env : Fin k → M.Carrier .set)
    (W g r f : M.Carrier .set) : Prop :=
  ∀ sigma tau c d, PureKuratowski.PairMember M sigma c f → PureKuratowski.PairMember M tau d f →
    (c = d ↔ EqG R env W g r sigma tau)

def equalityLaw {k m : Nat} (R : Formula (k+2)) (rho : Fin k → Fin m)
    (W g r f : Fin m) : Formula m :=
  let up : Fin m → Fin (m+4) := fun j => j.castSucc.castSucc.castSucc.castSucc
  let sigma := (Fin.last m).castSucc.castSucc.castSucc
  let tau := (Fin.last (m+1)).castSucc.castSucc
  let c := (Fin.last (m+2)).castSucc
  let d := Fin.last (m+3)
  .all (.all (.all (.all ((Source.SetLanguage.edge (up f) sigma c).imp
    ((Source.SetLanguage.edge (up f) tau d).imp
      ((Formula.equal c d).iff (eqG R (fun j => up (rho j)) (up W) (up g) (up r) sigma tau)))))))

model_theorem equality_law (hM : FirstOrder.Theory.Models M nativeZF) ⟪diagramAssignment⟫ (mul : Fin k)
    {I K B w e g r X f : M.Carrier .set}
    ⟪eligibleMonoidPresentation⟫
    (hg : ForcingLocalAtomic.CohenFilter (env (rho 3)) g)
    (hr : ForcingSupportSize.Injection (env (rho 0)) I r)
    (hf : Projection (orderFormula (rho 0) mul) env (env (rho 6)) g r X f) :
    EqualityLaw (orderFormula (rho 0) mul) env (env (rho 6)) g r f := by
  exact ClassQuotient.projection_kernel (R := EqG (orderFormula (rho 0) mul) env (env (rho 6)) g r) hf
    (fun {_a _b _c _d} ht hc hd => class_eq_iff hM env rho mul hm hp hg hr ht hc hd)

def result {k : Nat} (rho : Fin 7 → Fin k) (mul g r G F nameBound H : Fin k) : Formula k :=
  let R := orderFormula (rho 0) mul
  let up : Fin k → Fin (k+3) := fun j => j.castSucc.castSucc.castSucc
  let X := (Fin.last k).castSucc.castSucc
  let Q := (Fin.last (k+1)).castSucc
  let f := Fin.last (k+2)
  .ex (.ex (.ex ((ForcingLocalNames.carrier (fun j => up (rho j)) (up G) (up F) (up nameBound) (up H) X).conj
    ((Source.SetLanguage.mapsTo f X Q).conj
      ((classes R up (up (rho 6)) (up g) (up r) X Q).conj
        ((projection R up (up (rho 6)) (up g) (up r) X f).conj
          (equalityLaw R up (up (rho 6)) (up g) (up r) f)))))))

end PPAC.Migration.ForcingLocalQuotient
