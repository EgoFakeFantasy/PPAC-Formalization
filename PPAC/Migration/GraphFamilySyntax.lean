import PPAC.Migration.GraphDomainAlgebra

/-! 任意内部图集合族、相容性及并图结果的纯对象公式。 -/
namespace PPAC.Migration.GraphFamilySyntax
open Source SourceAlgebra GraphSyntax InsertSyntax GraphDomainSyntax

def agrees {m} (f h : Fin m) : Formula m :=
  .all (.all (.all ((edge f.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+1)).castSucc).imp
    ((edge h.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc (Fin.last (m+2))).imp
      (.equal (Fin.last (m+1)).castSucc (Fin.last (m+2)))))))

def compatible {m} (f : Fin m) : Formula m :=
  .all (.all ((Formula.mem (Fin.last m).castSucc f.castSucc.castSucc).imp
    ((Formula.mem (Fin.last (m+1)) f.castSucc.castSucc).imp (agrees (Fin.last m).castSucc (Fin.last (m+1))))))

def memberEdge {m} (f x y : Fin m) : Formula m :=
  .ex ((Formula.mem (Fin.last m) f.castSucc).conj (edge (Fin.last m) x.castSucc y.castSucc))

derive_rename agrees {m k} (f h) with r using
  [Formula.rename, edge_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename compatible {m k} (f) with r using
  [Formula.rename, agrees_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

derive_rename memberEdge {m k} (f x y) with r using
  [Formula.rename, edge_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem compatible_at {m} {Γ : Context m} (f h k : Fin m) (hf : Derives Γ (compatible f)) :
    Derives Γ ((Formula.mem h f).imp ((Formula.mem k f).imp (agrees h k))) := by
  have hi := Derives.allE k (Derives.allE h hf)
  simpa only [Formula.instantiate, Formula.rename, agrees_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem agrees_at {m} {Γ : Context m} (f h x y z : Fin m) (hf : Derives Γ (agrees f h)) :
    Derives Γ ((edge f x y).imp ((edge h x z).imp (.equal y z))) := by
  have hi := Derives.allE z (Derives.allE y (Derives.allE x hf))
  simpa only [Formula.instantiate, Formula.rename, edge_rename, Formula.liftRen,
    Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi

theorem member_edge_intro {m} {Γ : Context m} (f h x y : Fin m)
    (hm : Derives Γ (.mem h f)) (he : Derives Γ (edge h x y)) : Derives Γ (memberEdge f x y) := by
  apply Derives.exI h
  simpa only [Formula.instantiate, Formula.rename, edge_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
    using Derives.conjI hm he
end PPAC.Migration.GraphFamilySyntax
