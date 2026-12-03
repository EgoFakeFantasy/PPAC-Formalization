import PPAC.Migration.ForcingConditionRebind
import PPAC.Migration.ForcingOpenLift
import PPAC.Migration.Internal.AbstractTopVariablePoint
import PPAC.Migration.Internal.SyntaxCodedMixedTermFields

/-! Consume the ORIGINAL complete rebind compiler's SAME six witnesses.
The real bound/free tables yield the actual coded term-substitution equation;
no replacement table or term answer is supplied. This is the first operation
in full formula rebind/open/InstantiateTop cancellation, not that theorem. -/
namespace PPAC.Migration.ForcingRebindTerms
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
set_option maxRecDepth 16384
attribute [local irreducible] NaturalRecursionSyntax.matrix

def termValue {m} (bound : Bool) (w j head i I y : Fin m) : Formula m :=
  if bound then SyntaxVariableSyntax.code true w I y else ForcingConditionRebind.value w j head i y

def equation {m} (bound : Bool) (w a f A j x y i I : Fin m) (v : Fin 6 → Fin m) : Formula m :=
  (SyntaxCodedMixedTermSyntax.substituted w (v 3) (v 5) a f A f x y).iff (termValue bound w j (v 1) i I y)

theorem from_data {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (bound : Bool)
    (w a f A j n q x y i I : Fin m) (v : Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hd : Derives Γ (ForcingConditionRebind.data w a f A j n q v))
    (hx : Derives Γ (SyntaxVariableSyntax.code bound w i x))
    (hi : Derives Γ (.mem i (SyntaxTermSyntax.limit bound a f))) (hs : Derives Γ (ForcingOpenLift.step bound i I)) :
    Derives Γ (equation bound w a f A j x y i I v) := by
  have hb := Derives.conjL (.conjR hd)
  have hf := Derives.conjL (.conjR (.conjR hd))
  have hLists : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f A f (v 3) (v 5)) := .conjI
    (SyntaxMixedImageCodeFields.term_list w (v 2) a A f (v 3) (.conjR hb))
    (SyntaxMixedImageCodeFields.term_list w (v 4) f A f (v 5) (.conjR hf))
  have ht := SyntaxCodedMixedTermFields.at_field hZ bound w (v 3) (v 5) a f A f x y i hw hLists hx
  cases bound with
  | true =>
    have he := SyntaxMixedImageCodeFields.edges w (v 2) a A f (v 3) i y (.conjR hb)
    have hshift := SyntaxVariableTableFields.shifted_at hZ true w a A f (v 2) i I y (.conjL hb) hi hs
    exact SyntaxTypeLocalTransfer.iff_trans ht (SyntaxTypeLocalTransfer.iff_trans (.conjI (.conjR he) (.conjL he)) hshift)
  | false =>
    have he := SyntaxMixedImageCodeFields.edges w (v 4) f A f (v 5) i y (.conjR hf)
    have hLaw : Derives Γ ((GraphSyntax.edge (v 4) i y).iff ((Formula.mem i f).conj (ForcingConditionRebind.value w j (v 1) i y))) :=
      of_eq (by simp only [Formula.instantiate, Formula.iff, Formula.rename,
        GraphSyntax.edge_rename, ForcingConditionRebind.value_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
        (Derives.allE y (Derives.allE i (.conjR (.conjL hf))))
    have hv := AbstractTopVariablePoint.remove_scope hi (.conjI (.conjR hLaw) (.conjL hLaw))
    exact SyntaxTypeLocalTransfer.iff_trans ht (SyntaxTypeLocalTransfer.iff_trans
      (.conjI (.conjR he) (.conjL he)) (.conjI (.conjR hv) (.conjL hv)))

end PPAC.Migration.ForcingRebindTerms
