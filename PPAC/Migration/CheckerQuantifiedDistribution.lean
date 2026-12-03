import PPAC.Migration.CheckerQuantifiedRows

namespace PPAC.Migration.CheckerLogicalBinding
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory YesMetaZFC.Automation
open SetTheory.Definitional Internal HenkinAtoms CheckerOpenTruth CheckerOpenRules CheckerLogicalValues CheckerTreeBranches
open ObjectHorn (Expr)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons


theorem rule21 {w z c Q B space} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) : Row (M := M) w z c space 21 := by
  intro m v W Z a row ys ew ze scope hd accepted ty t ht
  subst w
  subst z
  obtain ⟨xs,one,A,nat,su,sa,root,tp,tq,px,qy⟩ := read21 hM v W Z a row ow ez scope hd accepted
  obtain ⟨allI,tail,outer,hall,rest⟩ := split_imp hM _ _ ow nat root
  obtain ⟨matrix,univ,inside⟩ := split_binder hM true _ ow nat hall
  obtain ⟨x,y,arrow,vx,vy⟩ := split_imp hM _ _ ow nat inside
  obtain ⟨P,Q',inner,hp,hq⟩ := split_imp hM _ _ ow nat rest
  obtain ⟨x',hx,xv⟩ := split_binder hM true _ ow nat hp
  have xx : x' = x := (show x' = xs 3 from xv.2).trans (show x = xs 3 from vx.2).symm
  subst x'
  have xv' : x = xs 3 := vx.2
  have yv : y = xs 4 := vy.2
  rw [xv'] at hx arrow
  rw [yv] at arrow
  obtain ⟨y',hy,yv'⟩ := split_binder hM true _ ow nat hq
  have yy : y' = xs 4 := yv'.2
  rw [yy] at hy
  obtain ⟨tAll,tTail⟩ := CheckerPointOpening.binary_types hM 2 ow outer ty
  obtain ⟨tP,tQ⟩ := CheckerPointOpening.binary_types hM 2 ow inner tTail
  have ft := (fs t).mp ht
  apply (CheckerOpenTruth.binary hM 2 ow ez ty tAll tTail outer mdl ft).mpr
  intro h
  apply (CheckerOpenTruth.binary hM 2 ow ez tTail tP tQ inner mdl ft).mpr
  intro hp'
  apply (binder hM true ow ez sa su hy qy tq tQ mdl ft).mpr
  intro X u xQ put
  exact specialize_arrow hM ow ez sa su tp tq arrow univ px qy tAll mdl ft h xQ put
    ((binder hM true ow ez sa su hx px tp tP mdl ft).mp hp' X u xQ put)

theorem rule24 {w z c Q B space} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) : Row (M := M) w z c space 24 := by
  intro m v W Z a row ys ew ze scope hd accepted ty t ht
  subst w
  subst z
  obtain ⟨xs,one,A,nat,su,sa,root,tp,tq,px⟩ := read24 hM v W Z a row ow ez scope hd accepted
  obtain ⟨allI,tail,outer,hall,rest⟩ := split_imp hM _ _ ow nat root
  obtain ⟨matrix,univ,inside⟩ := split_binder hM true _ ow nat hall
  obtain ⟨x,y,arrow,vx,vy⟩ := split_imp hM _ _ ow nat inside
  obtain ⟨P,Q',inner,hp,hq⟩ := split_imp hM _ _ ow nat rest
  obtain ⟨x',hx,xv⟩ := split_binder hM false _ ow nat hp
  have xx : x' = x := (show x' = xs 3 from xv.2).trans (show x = xs 3 from vx.2).symm
  subst x'
  have xv' : x = xs 3 := vx.2
  have yv : y = xs 2 := vy.2
  rw [xv'] at hx arrow
  rw [yv] at arrow
  have yy : Q' = xs 2 := hq.2
  rw [yy] at inner
  obtain ⟨tAll,tTail⟩ := CheckerPointOpening.binary_types hM 2 ow outer ty
  obtain ⟨tP,tQ⟩ := CheckerPointOpening.binary_types hM 2 ow inner tTail
  have ft := (fs t).mp ht
  apply (CheckerOpenTruth.binary hM 2 ow ez ty tAll tTail outer mdl ft).mpr
  intro h
  apply (CheckerOpenTruth.binary hM 2 ow ez tTail tP tQ inner mdl ft).mpr
  intro hp'
  obtain ⟨X,u,xQ,put,hit⟩ := (binder hM false ow ez sa su hx px tp tP mdl ft).mp hp'
  obtain ⟨R,tr,ab,shift⟩ := fresh hM ow ez sa su tq mdl fs
  have hu := (fs u).mpr (put.function_l I ft (HenkinRebase.natural_fields hM tAll).1 xQ)
  exact (shift t u X ht hu put).mpr (specialize_arrow hM ow ez sa su tp tr arrow univ px ab tAll mdl ft h xQ put hit)

end PPAC.Migration.CheckerLogicalBinding
