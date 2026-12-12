import PPAC.Migration.IterationExtensionAlgebra

/-! 全部对象量词下的新鲜后继图扩展保持完整Track及后继域。 -/
namespace PPAC.Migration.IterationExtension
open Source SourceAlgebra SourceLogic OmegaSyntax OmegaStructureSyntax GraphSyntax InsertSyntax IterationSyntax

theorem edge_cases {m} {Γ : Context m} (g f s v j u : Fin m)
    (hl : Derives Γ (GraphInsertSyntax.edgeLaw g f s v)) (hu : Derives Γ (edge g j u)) :
    Derives Γ ((edge f j u).disj ((Formula.equal j s).conj (.equal u v))) := by
  have hi := Derives.allE u (Derives.allE j hl)
  have hr : Derives Γ ((edge g j u).iff ((edge f j u).disj ((Formula.equal j s).conj (.equal u v)))) := by
    simpa only [Formula.instantiate, Formula.rename, Formula.iff, edge_rename, Formula.liftRen,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
  exact .impE (.conjL hr) hu

theorem old_edge {m} {Γ : Context m} (g f s v j u : Fin m)
    (hl : Derives Γ (GraphInsertSyntax.edgeLaw g f s v)) (hu : Derives Γ (edge f j u)) : Derives Γ (edge g j u) := by
  have hi := Derives.allE u (Derives.allE j hl)
  have hr : Derives Γ ((edge g j u).iff ((edge f j u).disj ((Formula.equal j s).conj (.equal u v)))) := by
    simpa only [Formula.instantiate, Formula.rename, Formula.iff, edge_rename, Formula.liftRen,
      Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hi
  exact .impE (.conjR hr) (.disjL hu)

theorem under_four {m} {Γ : Context m} {q : Formula m} (h : Derives Γ q) :
    Derives (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise Γ))))
      q.raise.raise.raise.raise := .rename Fin.castSucc (.rename Fin.castSucc (.rename Fin.castSucc (.rename Fin.castSucc h)))

family_theorem next_preserved {m} {Γ : Context m} (g f n s r v : Fin m)
    ⟪extensionalFunctionGraph [d => s]⟫ (hnext : Derives Γ (next f))
    ⟪extensionPreservation⟫ (hr : Derives Γ (edge f n r)) (hv : Derives Γ (unionOf v r))
    (hl : Derives Γ (GraphInsertSyntax.edgeLaw g f s v)) : Derives Γ (next g) := by
  open_universals 4 in Δ : Γ
  move_facts under_four with [he => he' : closed_rename, hf => hf' : functionOn_rename,
    hnext => hnext' : next_rename, hn => hn' : transitive_rename, ht => ht' : transitive_rename]
  have hno' : Derives Δ ((Formula.mem n.castSucc.castSucc.castSucc.castSucc n.castSucc.castSucc.castSucc.castSucc).neg) := by
    simpa only [Formula.raise, Formula.neg, Formula.rename] using under_four hno
  have hsno' : Derives Δ ((Formula.mem s.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc).neg) := by
    simpa only [Formula.raise, Formula.neg, Formula.rename] using under_four hsno
  move_facts under_four with [hsn => hsn' : successor_rename, hr => hr' : edge_rename, hv => hv' : unionOf_rename,
    hl => hl' : GraphInsertSyntax.edgeLaw_rename]
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  let Γq := Context.add (edge g.castSucc.castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3)))
    (Context.add (edge g.castSucc.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc) (Context.add (successor (Fin.last (m+1)).castSucc.castSucc (Fin.last m).castSucc.castSucc.castSucc) Δ))
  have hI := edge_cases (Γ := Γq) g.castSucc.castSucc.castSucc.castSucc f.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc v.castSucc.castSucc.castSucc.castSucc
    (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+2)).castSucc (add (add (add hl' _) _) _) (Derives.hyp (Or.inr (Or.inl rfl)))
  have hK := edge_cases (Γ := Γq) g.castSucc.castSucc.castSucc.castSucc f.castSucc.castSucc.castSucc.castSucc s.castSucc.castSucc.castSucc.castSucc v.castSucc.castSucc.castSucc.castSucc
    (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+3)) (add (add (add hl' _) _) _) (Derives.hyp (Or.inl rfl))
  exact raised_coords% IterationExtensionAlgebra.all_cases 4 (f n s r v)
    (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m+1)).castSucc.castSucc (Fin.last (m+2)).castSucc (Fin.last (m+3))
    (add (add (add he' _) _) _) (add (add (add hf' _) _) _) (add (add (add hnext' _) _) _) (add (add (add hn' _) _) _) (add (add (add ht' _) _) _) (add (add (add hno' _) _) _) (add (add (add hsno' _) _) _) (add (add (add hsn' _) _) _) (add (add (add hr' _) _) _) (add (add (add hv' _) _) _)
    (.hyp (Or.inr (Or.inr (Or.inl rfl)))) hI hK

model_theorem witness_preserved {m} {Γ : Context m} (g e p f n s r v z a : Fin m)
    (he : Derives Γ (Source.SetLanguage.extensionality.rename Fin.elim0))
    (hf : Derives Γ (track f s z a))
    ⟪extensionPreservation⟫ (hr : Derives Γ (edge f n r)) (hv : Derives Γ (unionOf v r))
    (hw : Derives Γ (GraphInsertSyntax.witness g e p f s s v)) :
    Derives Γ (FiniteIterationSyntax.witness g e s z a) := by
  have hl := Derives.conjR (Derives.conjR (Derives.conjR (Derives.conjR hw)))
  have hgn := next_preserved g f n s r v he (.conjL hf) (.conjR (.conjR hf)) hn ht hno hsno hsn hr hv hl
  exact .conjI (.conjL (.conjR hw)) (.conjI (.conjL (.conjR (.conjR (.conjR hw))))
    (.conjI (old_edge g f s v z a hl (.conjL (.conjR hf))) hgn))
end PPAC.Migration.IterationExtension
