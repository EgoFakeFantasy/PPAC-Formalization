import PPAC.Migration.Internal.SyntaxFieldsFromSlots

/-! 从实际完整字段及槽位恢复同一payload的原Forest及Constructor。 -/
namespace PPAC.Migration.Internal.SyntaxForestFromFields
open Source SourceAlgebra SourceLogic OmegaSyntax GraphSyntax SyntaxNumeralSyntax SyntaxForestSyntax SyntaxNodeSyntax
open StructuralListLengthSyntax (hasLength hasLength_rename)
open StructuralListFieldGraphSyntax (fields fields_rename fieldsFiber)
open SyntaxForestFields (graphLaw graphLaw_rename law_at)
open SyntaxFieldsFromSlots (slots slots_rename)
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem included_of_laws {m} {Γ : Context m} (k : Nat) (xs : Fin k → Fin m) (g h : Fin m)
    (hg : Derives Γ (graphLaw k xs g)) (hh : Derives Γ (graphLaw k xs h)) :
    Derives Γ (GraphPointwiseSyntax.edgeIncluded g h) := by
  apply Derives.allI
  apply Derives.allI
  let Δ := Context.image Formula.raise (Context.image Formula.raise Γ)
  have hg2 : Derives Δ (graphLaw k (fun j => (xs j).castSucc.castSucc) g.castSucc.castSucc) := by
    simpa only [Formula.raise, graphLaw_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hg)
  have hh2 : Derives Δ (graphLaw k (fun j => (xs j).castSucc.castSucc) h.castSucc.castSucc) := by
    simpa only [Formula.raise, graphLaw_rename] using Derives.rename Fin.castSucc (Derives.rename Fin.castSucc hh)
  have heG := law_at k _ _ (Fin.last m).castSucc (Fin.last (m+1)) hg2
  have heH := law_at k _ _ (Fin.last m).castSucc (Fin.last (m+1)) hh2
  apply Derives.impI
  exact .impE (add (.conjR heH) _) (.impE (add (.conjL heG) _) (.hyp (Or.inl rfl)))

theorem equal_graphs {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat) (xs : Fin k → Fin m)
    (g h d e : Fin m) (hg : Derives Γ (entriesOn g d)) (hh : Derives Γ (entriesOn h e))
    (hgl : Derives Γ (graphLaw k xs g)) (hhl : Derives Γ (graphLaw k xs h)) : Derives Γ (.equal g h) :=
  GraphPointwiseEntries.equal_of_edges g h d e (ZFContext.arithmetic hZ).base.extensionality hg hh
    (.conjI (included_of_laws k xs g h hgl hhl) (included_of_laws k xs h g hhl hgl))

theorem fields_subst_graph {m} {Γ : Context m} (w p l g h : Fin m)
    (he : Derives Γ (.equal g h)) (hf : Derives Γ (fields w p l g)) : Derives Γ (fields w p l h) := by
  have hi : Derives Γ ((fields w.castSucc p.castSucc l.castSucc (Fin.last m)).instantiate g) := by
    simpa only [Formula.instantiate, fields_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using hf
  have ho := Derives.eqSubst (fields w.castSucc p.castSucc l.castSucc (Fin.last m)) he hi
  simpa only [Formula.instantiate, fields_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using ho

theorem recover {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (k : Nat) (w p l g : Fin m)
    (xs : Fin k → Fin m) (hw : Derives Γ (omega w)) (hp : Derives Γ (hasLength w p l))
    (hf : Derives Γ (fields w p l g)) (hl : Derives Γ (numeral k l))
    (hs : Derives Γ (slots k g xs)) : Derives Γ (forest k w xs p) := by
  have he := SyntaxForests.exists_forest hZ k w xs hw (SyntaxFieldsFromSlots.inputs_of_slots k w p l g xs hf hs)
  let Q := (Formula.mem (Fin.last m) w.castSucc).conj (forest k w.castSucc (fun j => (xs j).castSucc) (Fin.last m))
  let Ξ := Context.add Q (Context.image Formula.raise Γ)
  change Derives Γ (.ex Q) at he
  apply Derives.exE he
  simp only [Formula.raise, forest_rename]
  have hZ1 := ZFContext.under hZ Q
  move_facts (under · Q) with [hw => hw1, hp => hp1, hf => hf1 : fields_rename, hl => hl1 : numeral_rename,
    hs => hs1 : slots_rename]
  have hQ : Derives Ξ Q := .hyp (Or.inl rfl)
  have hq := SyntaxForestLength.at_numeral hZ1 k w.castSucc (fun j => (xs j).castSucc) (Fin.last m) l.castSucc hw1 (.conjR hQ) hl1
  have hx := StructuralListFieldDecode.at_length hZ1 w.castSucc (Fin.last m) l.castSucc hw1 hq
  let H := (fields w.castSucc.castSucc (Fin.last m).castSucc l.castSucc.castSucc (Fin.last (m+1))).conj
    (.all ((StructuralListFieldPairSyntax.graph w.castSucc.castSucc.castSucc (Fin.last m).castSucc.castSucc l.castSucc.castSucc.castSucc (Fin.last (m+2))).imp
      (.equal (Fin.last (m+2)) (Fin.last (m+1)).castSucc)))
  let Δ := Context.add H (Context.image Formula.raise Ξ)
  change Derives Ξ (.ex H) at hx
  apply Derives.exE hx
  simp only [Formula.raise, forest_rename]
  have hZ2 := ZFContext.under hZ1 H
  move_facts (under · H) with [hw1 => hw2, hp1 => hp2, hf1 => hf2 : fields_rename, hl1 => hl2 : numeral_rename,
    hs1 => hs2 : slots_rename, hq => hq2]
  have hforest : Derives Δ (forest k w.castSucc.castSucc (fun j => (xs j).castSucc.castSucc) (Fin.last m).castSucc) := by
    simpa only [Formula.raise, forest_rename] using under (.conjR hQ) H
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have hgl := SyntaxFieldsFromSlots.all_edges hZ2 k _ _ _ _ _ hf2 hl2 hs2
  have hhl := SyntaxForestFields.all_edges hZ2 k _ _ _ _ _ hw2 hforest hq2 (.conjL hH)
  have heq := equal_graphs hZ2 k _ (Fin.last (m+1)) g.castSucc.castSucc l.castSucc.castSucc l.castSucc.castSucc
    (.conjL (.conjL (.conjL (.conjL hH)))) (.conjL (.conjL (.conjL hf2))) hhl hgl
  have hfields := fields_subst_graph _ _ _ _ _ heq (.conjL hH)
  have hqp := StructuralListCodeGraph.same_fields_unique hZ2 _ _ _ _ _ hw2 hq2 hp2 hfields hf2
  exact SyntaxForestInjective.output_subst k _ _ _ _ hqp hforest
end PPAC.Migration.Internal.SyntaxForestFromFields
