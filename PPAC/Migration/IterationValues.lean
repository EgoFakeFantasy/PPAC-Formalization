import PPAC.Migration.IterationSyntax

/-! 同一种子的零位置与同一并集递推步的输出相等，均为对象推导。 -/
namespace PPAC.Migration.IterationValues
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax InsertSyntax IterationSyntax

theorem edge_subst_input {m} {Γ : Context m} (f x y a : Fin m)
    (he : Derives Γ (.equal x y)) (hx : Derives Γ (edge f x a)) : Derives Γ (edge f y a) := by
  subst_object he in hx at_matrix (edge f.castSucc (Fin.last m) a.castSucc) via [edge_rename]

object_subst_rule union_subst_source for unionOf () [u a] along a => b using he hu

model_theorem zero_values {m} {Γ : Context m} (f g d e z a x u v : Fin m)
    ⟪extensionalityAndEmptySet⟫ (hx : Derives Γ (empty x))
    (hf : Derives Γ (track f d z a)) (hg : Derives Γ (track g e z a))
    (hu : Derives Γ (edge f x u)) (hv : Derives Γ (edge g x v)) : Derives Γ (.equal u v) := by
  have hxz := OmegaUniversal.empty_unique x z he hx hz
  have hfa := edge_subst_input f z x a (eq_symm hxz) (.conjL (.conjR hf))
  have hga := edge_subst_input g z x a (eq_symm hxz) (.conjL (.conjR hg))
  exact eq_trans (GraphProperties.single_valued f d x u a he (.conjL hf) hu hfa)
    (eq_symm (GraphProperties.single_valued g e x v a he (.conjL hg) hv hga))

theorem step_values {m} {Γ : Context m} (f g j k a b u v : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hf : Derives Γ (next f)) (hg : Derives Γ (next g)) (hs : Derives Γ (successor k j))
    (hab : Derives Γ (.equal a b)) (hfa : Derives Γ (edge f j a)) (hgb : Derives Γ (edge g j b))
    (hu : Derives Γ (edge f k u)) (hv : Derives Γ (edge g k v)) : Derives Γ (.equal u v) := by
  have hU := Derives.impE (Derives.impE (Derives.impE (next_at f j k a u hf) hs) hfa) hu
  have hV := Derives.impE (Derives.impE (Derives.impE (next_at g j k b v hg) hs) hgb) hv
  exact GraphDomainAlgebra.union_unique u v a he hU (union_subst_source v b a (eq_symm hab) hV)

model_theorem zero_agrees {m} {Γ : Context m} (f g d e z a x : Fin m)
    ⟪extensionalityAndEmptySet⟫ (hx : Derives Γ (empty x))
    (hf : Derives Γ (track f d z a)) (hg : Derives Γ (track g e z a)) : Derives Γ (agreesAt f g x) := by
  open_universals 2 in Δ : Γ
  raise_facts 2 with [he => he' : closed_rename, hz => hz' : empty_rename, hx => hx' : empty_rename,
    hf => hf' : track_rename, hg => hg' : track_rename]
  apply Derives.impI
  apply Derives.impI
  exact raised_coords% zero_values 2 (f g d e z a x) (Fin.last m).castSucc (Fin.last (m+1))
    (add (add he' _) _) (add (add hz' _) _) (add (add hx' _) _) (add (add hf' _) _) (add (add hg' _) _)
    (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))

theorem step_agrees {m} {Γ : Context m} (f g j k a b : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hf : Derives Γ (next f)) (hg : Derives Γ (next g)) (hs : Derives Γ (successor k j))
    (ha : Derives Γ (agreesAt f g j)) (hfa : Derives Γ (edge f j a)) (hgb : Derives Γ (edge g j b)) :
    Derives Γ (agreesAt f g k) := by
  have hab := Derives.impE (Derives.impE (agreesAt_at f g j a b ha) hfa) hgb
  open_universals 2 in Δ : Γ
  raise_facts 2 with [he => he' : closed_rename, hf => hf' : next_rename, hg => hg' : next_rename,
    hs => hs' : successor_rename, hfa => hfa' : edge_rename, hgb => hgb' : edge_rename]
  have hab' := Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hab)
  apply Derives.impI
  apply Derives.impI
  exact raised_coords% step_values 2 (f g j k a b) (Fin.last m).castSucc (Fin.last (m+1)) (add (add he' _) _)
    (add (add hf' _) _) (add (add hg' _) _) (add (add hs' _) _) (add (add hab' _) _)
    (add (add hfa' _) _) (add (add hgb' _) _) (.hyp (Or.inr (Or.inl rfl))) (.hyp (Or.inl rfl))
end PPAC.Migration.IterationValues
