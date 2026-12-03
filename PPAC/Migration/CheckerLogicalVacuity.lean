import PPAC.Migration.CheckerLogicalBinding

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

include hM in
theorem split_imp {k w xs n} (p q : Expr k) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (nat : ∀ i, (V).mem (xs i) w) (value : Value (M := M) (ObjectLogicalAxiom.imp p q) w xs n) :
    ∃ x y, HenkinBinary.Head (M := M) 2 w x y n ∧ Value (M := M) p w xs x ∧ Value (M := M) q w xs y := by
  let ds : Fin 2 → Expr k := Fin.cases p (fun _ => q)
  obtain ⟨fields,hd,args⟩ := node hM 7 ds ow nat value
  exact ⟨_,_,CheckerLogicalConnectives.binary_head 2 hd,args 0,args 1⟩

include hM in
theorem split_binder {k w xs n} (all_ : Bool) (p : Expr k) (ow : ConstructibleParameters.omegaValue (V).mem w)
    (nat : ∀ i, (V).mem (xs i) w) (value : Value (M := M) (ObjectLogicalAxiom.node (SyntaxLogicalSyntax.quantifierTag all_) [p]) w xs n) :
    ∃ x, HenkinExistential.Quantified (M := M) all_ w x n ∧ Value (M := M) p w xs x := by
  obtain ⟨fields,hd,args⟩ := node hM (SyntaxLogicalSyntax.quantifierTag all_) (fun _ : Fin 1 => p) ow nat value
  let e := w ::: n ::: fields
  have same : e ∘ (fun _ : Fin 1 => (2 : Fin 3)) = fields := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
  have head := (HenkinExistential.quantified_at e all_ 0 2 1).mp ((head_at e _ 0 (fun _ : Fin 1 => 2) 1).mpr (same.symm ▸ hd))
  exact ⟨_,head,args 0⟩

theorem vacuous {w z a n F c Q B space t} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (tn : HenkinRebase.Typed (M := M) w z a n) (tf : HenkinRebase.Typed (M := M) w z a F)
    (all_ : HenkinExistential.Quantified (M := M) true w n F) (mdl : SetTheory.Internal.Smdl_d I c Q B)
    (fs : (V).IsFunctionSpace I space w Q) (ht : (V).mem t space) (h : Holds (M := M) w z a n c t) :
    Holds (M := M) w z a F c t := by
  let zf := ModelTransfer.project_models_iff.mp hM
  obtain ⟨one,su⟩ := KP.exists_successor (ZF.modelsKP zf) z
  obtain ⟨A,sa⟩ := KP.exists_successor (ZF.modelsKP zf) a
  obtain ⟨N,typed,abs,shift⟩ := fresh hM ow ez sa su tn mdl fs
  apply (binder hM true ow ez sa su all_ abs typed tf mdl ((fs t).mp ht)).mpr
  intro X u xQ put
  have hu := (fs u).mpr (put.function_l I ((fs t).mp ht) (HenkinRebase.natural_fields hM tn).1 xQ)
  exact (shift t u X ht hu put).mp h

theorem rule22 {w z c Q B space} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ i, ¬ (V).mem i z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fs : (V).IsFunctionSpace I space w Q) : Row (M := M) w z c space 22 := by
  intro m v W Z a row ys ew ze _ hd accept ty t ht
  subst w
  subst z
  obtain ⟨xs,nat,graph⟩ := CheckerPropositional.static_graph (M := M) v W row false _ accept
  have root := CheckerPropositional.output hM 22 _ _ (ObjectLogicalAxiom.imp (.var 1) (ObjectLogicalAxiom.allE (.var 1)))
    ow nat graph hd
  obtain ⟨x,F,arrow,raw,quant⟩ := split_imp hM _ _ ow nat root
  obtain ⟨y,bound,same⟩ := split_binder hM true _ ow nat quant
  have eq : y = x := (show y = xs 1 from same.2).trans (show x = xs 1 from raw.2).symm
  subst y
  obtain ⟨tx,tf⟩ := CheckerPointOpening.binary_types hM 2 ow arrow ty
  exact (CheckerOpenTruth.binary hM 2 ow ez ty tx tf arrow mdl ((fs t).mp ht)).mpr
    (vacuous hM ow ez tx tf bound mdl fs ht)

end PPAC.Migration.CheckerLogicalBinding
