/- Pinned ProductForcing.Condition and ProductNames.Poset orders.
The actual product/WithTop carriers inherit the source Diagram partial order.
The certificate supplies the preorder consumed by AtomicForcing, antisymmetry
and an internal greatest condition; it retains the stage-8 monoid hypotheses. -/
import PPAC.Migration.ForcingDiagramPoset
import PPAC.Migration.ForcingProductSymmetry

namespace PPAC.Migration.ForcingProductPoset
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open Source (Formula)
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open ForcingDiagramPoset (LeftCancelMonoid Conical leftCancelMonoid conical)
open ForcingCohenCoordinates (Cartesian)
open ForcingWithTopCarrier (Carrier Single Empty)
attribute [local implicit_reducible] SetTheory.signature Definitional.Project.FirstOrderSemantics.reduct
set_option autoImplicit false
set_option maxRecDepth 8192
universe u
variable {M : FirstOrder.Structure.{0,0,0,u} ℒ}

theorem product_refl {D I mul e X Y P z : M.Carrier .set} (h : LeftCancelMonoid D mul e)
    (hP : Cartesian X Y P) (hY : ForcingDiagramCarrier.Carrier D I Y)
    (hz : (Definitional.Project.FirstOrderSemantics.reduct M).mem z P) : ForcingProductAction.Le D mul z z := by
  obtain ⟨x, _, y, hy, hz⟩ := (hP z).mp hz
  exact ⟨x,y,x,y,hz,hz,fun _ hx => hx,ForcingDiagramPoset.le_refl h ((hY y).mp hy)⟩

theorem product_trans {D mul e a b c : M.Carrier .set} (h : LeftCancelMonoid D mul e)
    (hab : ForcingProductAction.Le D mul a b) (hbc : ForcingProductAction.Le D mul b c) :
    ForcingProductAction.Le D mul a c := by
  obtain ⟨x,y,u,v,ha,hb,hxu,hyv⟩ := hab
  obtain ⟨u',v',p,q,hb',hc,hup,hvq⟩ := hbc
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hb hb'
  exact ⟨x,y,p,q,ha,hc,fun z hz => hxu z (hup z hz),ForcingDiagramPoset.le_trans h hyv hvq⟩

theorem coe_mem {P W z p : M.Carrier .set} (hW : Carrier P W)
    (hz : (Definitional.Project.FirstOrderSemantics.reduct M).mem z W) (hp : Single z p) :
    (Definitional.Project.FirstOrderSemantics.reduct M).mem p P := by
  rcases (hW z).mp hz with he | ⟨q,hq,hzq⟩
  · exact False.elim (ForcingWithTopCarrier.single_nonempty hp he)
  · exact (ForcingWithTopCarrier.single_injective hzq hp) ▸ hq

theorem withtop_refl {D I mul e X Y P W z : M.Carrier .set} (h : LeftCancelMonoid D mul e)
    (hP : Cartesian X Y P) (hY : ForcingDiagramCarrier.Carrier D I Y) (hW : Carrier P W)
    (hz : (Definitional.Project.FirstOrderSemantics.reduct M).mem z W) : ForcingWithTopAction.Le D mul z z := by
  rcases (hW z).mp hz with he | ⟨p,hp,hzp⟩
  · exact Or.inl he
  · exact Or.inr ⟨p,p,hzp,hzp,product_refl h hP hY hp⟩

theorem withtop_trans {D mul e a b c : M.Carrier .set} (h : LeftCancelMonoid D mul e)
    (hab : ForcingWithTopAction.Le D mul a b) (hbc : ForcingWithTopAction.Le D mul b c) :
    ForcingWithTopAction.Le D mul a c := by
  rcases hbc with he | ⟨p,q,hbp,hcq,hpq⟩
  · exact Or.inl he
  · rcases hab with he | ⟨x,y,hax,hby,hxy⟩
    · exact False.elim (ForcingWithTopCarrier.single_nonempty hbp he)
    · have heq := ForcingWithTopCarrier.single_injective hby hbp
      subst y
      exact Or.inr ⟨x,q,hax,hcq,product_trans h hxy hpq⟩

/-- The exact already-used atomic forcing preorder, now discharged for this relation. -/
theorem preorder {k : Nat} (env : Fin k → M.Carrier .set)
    (D mul W : Fin k) {I e X Y P : M.Carrier .set} (h : LeftCancelMonoid (env D) (env mul) e)
    (hP : Cartesian X Y P) (hY : ForcingDiagramCarrier.Carrier (env D) I Y) (hW : Carrier P (env W)) :
    ForcingAtomicBasic.PreorderOn (ForcingProductSymmetry.orderFormula D mul) env (env W) := by
  constructor
  · intro z hz
    exact (ForcingProductSymmetry.orderFormula_semantics env D mul z z).mpr (withtop_refl h hP hY hW hz)
  · intro a b c _ _ _ hab hbc
    exact (ForcingProductSymmetry.orderFormula_semantics env D mul a c).mpr (withtop_trans h
      ((ForcingProductSymmetry.orderFormula_semantics env D mul a b).mp hab)
      ((ForcingProductSymmetry.orderFormula_semantics env D mul b c).mp hbc))

def top {m : Nat} (D mul W : Fin m) : Formula m :=
  .ex ((ForcingWithTopCarrier.empty (Fin.last m)).conj ((Formula.mem (Fin.last m) W.castSucc).conj
    (.all ((Formula.mem (Fin.last (m+1)) W.castSucc.castSucc).imp
      (ForcingWithTopAction.le D.castSucc.castSucc mul.castSucc.castSucc (Fin.last (m+1)) (Fin.last m).castSucc)))))

end PPAC.Migration.ForcingProductPoset
