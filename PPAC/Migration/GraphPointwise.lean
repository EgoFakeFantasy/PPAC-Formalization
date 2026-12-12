import PPAC.Migration.SourceDerivationHypotheses
import PPAC.Migration.GraphPointwiseEntries

/-! 任意相容函数图的域包含推出图包含；同域时推出图相等。 -/
namespace PPAC.Migration.GraphPointwise
open Source SourceAlgebra SourceLogic GraphSyntax GraphLogic GraphFamilySyntax GraphPointwiseSyntax RestrictionSyntax

model_theorem transfer_edge {m} {Γ : Context m} (f g d e x y : Fin m)
    ⟪extensionalFunctionGraph⟫ (hg : Derives Γ (functionOn g e))
    (hd : Derives Γ (subset d e)) (ha : Derives Γ (agrees f g)) (hy : Derives Γ (edge f x y)) :
    Derives Γ (edge g x y) := by
  have hx := Derives.impE (subset_at d e x hd) (GraphProperties.domain_of_edge f d x y he hf hy)
  have hv := GraphProperties.output_exists g e x hg hx
  obtain_object [change] Z := edge g.castSucc x.castSucc (Fin.last m) from hv in Γz : Γ
  move_facts (under · Z) with [ha => haZ : agrees_rename, hy => hyZ : edge_rename]
  have hZ : Derives Γz Z := .hyp (Or.inl rfl)
  have heq := Derives.impE (Derives.impE (agrees_at f.castSucc g.castSucc x.castSucc y.castSucc (Fin.last m) haZ) hyZ) hZ
  close_raised [edge_rename] from edge_subst_output g.castSucc x.castSucc (Fin.last m) y.castSucc (eq_symm heq) hZ

model_theorem included_of_agrees {m} {Γ : Context m} (f g d e : Fin m)
    ⟪extensionalFunctionGraph⟫ (hg : Derives Γ (functionOn g e))
    (hd : Derives Γ (subset d e)) (ha : Derives Γ (agrees f g)) : Derives Γ (edgeIncluded f g) := by
  open_universals 2 in Δ : Γ
  raise_facts 2 with [he => he' : closed_rename, hf => hf' : functionOn_rename,
    hg => hg' : functionOn_rename, hd => hd' : subset_rename, ha => ha' : agrees_rename]
  apply Derives.impI
  exact raised_coords% transfer_edge 2 (f g d e)
    (Fin.last m).castSucc (Fin.last (m+1)) (add he' _) (add hf' _) (add hg' _) (add hd' _) (add ha' _) (.hyp (Or.inl rfl))

model_theorem equal_of_agrees {m} {Γ : Context m} (f g d : Fin m)
    ⟪extensionalFunctionGraph⟫ (hg : Derives Γ (functionOn g d)) (ha : Derives Γ (agrees f g)) :
    Derives Γ (.equal f g) := by
  have hr : Derives Γ (subset d d) := .allI (.impI (.hyp (Or.inl rfl)))
  exact GraphPointwiseEntries.equal_of_edges f g d d he (.conjL hf) (.conjL hg)
    (.conjI (included_of_agrees f g d d he hf hg hr ha)
      (included_of_agrees g f d d he hg hf hr (agrees_symm f g ha)))
end PPAC.Migration.GraphPointwise
