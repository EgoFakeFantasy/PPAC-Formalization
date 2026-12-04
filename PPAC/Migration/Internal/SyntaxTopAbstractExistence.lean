import PPAC.Migration.Internal.SyntaxTopInstantiateExistence

/-! AbstractFreeTop的实际完整环境：bound后移；free0取新bound0；其余free取原前驱变量码。 -/
namespace PPAC.Migration.Internal.SyntaxTopAbstractExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxTopEnvironmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A B f u z n : Fin m)
    (hw : Derives Γ (omega w)) (hf : Derives Γ (SyntaxVariableTableSyntax.shifted true w a A b f))
    (hu : Derives Γ (SyntaxVariableTableSyntax.identity false w A b u))
    (hn : Derives Γ (SyntaxMixedImageHead.head w A b z n)) (hB : Derives Γ (successor B b)) :
    Derives Γ (.ex (abstractEnv w.castSucc a.castSucc b.castSucc A.castSucc B.castSucc f.castSucc (Fin.last m))) := by
  let G := raised_coords% SyntaxTermImagePrefixSyntax.prefixed 1 (w u b A b n B) (Fin.last m)
  let Δ := Context.add G (Context.image Formula.raise Γ)
  apply Derives.exE (p := G) (SyntaxTermImagePrefixGraph.exists_prefix hZ w u b A b n B hw
    (SyntaxVariableTableUnique.identity_type false w A b u hu) (.conjR (.conjR hn)) hB)
  move_facts (under · G) with [hf => hf1 : SyntaxVariableTableSyntax.shifted_rename,
    hu => hu1 : SyntaxVariableTableSyntax.identity_rename, hn => hn1 : SyntaxMixedImageHead.head_rename]
  have hG : Derives Δ G := .hyp (Or.inl rfl)
  have hh := raised_coords% intro_abstract 1 (w a b A B f) (Fin.last m) u.castSucc z.castSucc n.castSucc (.conjI hf1 (.conjI hu1 (.conjI hn1 hG)))
  have ho : Derives Δ (.ex (raised_coords% abstractEnv 2 (w a b A B f) (Fin.last (m+1)))) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, abstractEnv_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh
  exact of_eq (by simp only [Formula.raise, Formula.rename, abstractEnv_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) ho

theorem at_base {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A B f u : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (abstractInput w a b A B))
    (hf : Derives Γ (SyntaxVariableTableSyntax.shifted true w a A b f))
    (hu : Derives Γ (SyntaxVariableTableSyntax.identity false w A b u)) :
    Derives Γ (.ex (abstractEnv w.castSucc a.castSucc b.castSucc A.castSucc B.castSucc f.castSucc (Fin.last m))) := by
  let H := SyntaxMixedImageHead.head w.castSucc.castSucc A.castSucc.castSucc b.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m+1))
  let Δ := Context.add H (Context.image Formula.raise (Context.image Formula.raise Γ))
  have he := SyntaxMixedImageHead.exists_head hZ w a A b hw (.conjL (.conjL hi)) (.conjR (.conjL hi)) (.conjL (.conjR hi))
  apply SyntaxRenameBinders.eliminate_2 H _ he
  have hZ2 := SyntaxRenameBinders.zf_under_2 hZ H
  carry_facts Δ via (SyntaxRenameBinders.under_2 · H) with [hw ⇒ hw2 normalize [Formula.raise, omega_rename],
    hi ⇒ hi2 normalize [Formula.raise, abstractInput_rename],
    hf ⇒ hf2 normalize [Formula.raise, SyntaxVariableTableSyntax.shifted_rename],
    hu ⇒ hu2 normalize [Formula.raise, SyntaxVariableTableSyntax.identity_rename]]
  have hH : Derives Δ H := .hyp (Or.inl rfl)
  have ho := raised_coords% (at_tables hZ2) 2 (w a b A B f u) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hf2 hu2 hH (.conjR (.conjR hi2))
  exact of_eq (by simp only [Formula.raise, Formula.rename, abstractEnv_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) ho

theorem exists_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A B : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (abstractInput w a b A B)) : Derives Γ (existsAbstract w a b A B) := by
  have hA := OmegaStructureAlgebra.successor_member w A a (ZFContext.arithmetic hZ).base.extensionality hw (.conjL (.conjL hi)) (.conjL (.conjR hi))
  have hctx : Derives Γ (SyntaxTermSyntax.contexts w A b) := .conjI hA (.conjR (.conjL hi))
  obtain_object F from (SyntaxVariableTableExistence.shifted_exists hZ true w a A b hw hctx (.conjL (.conjL hi)) (.conjL (.conjR hi))) in Ξ : Γ
  move_facts (under · F) with [hw => hw1, hctx => hc1 : SyntaxTermSyntax.contexts_rename]
  obtain_object U := SyntaxVariableTableSyntax.identity false w.castSucc.castSucc A.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1))
    from (SyntaxVariableTableExistence.identity_exists (ZFContext.under hZ F) false w.castSucc A.castSucc b.castSucc hw1 hc1) in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ F) U
  have hw2 : Derives Δ (omega w.castSucc.castSucc) := of_eq (omega_rename w.castSucc Fin.castSucc) (under hw1 U)
  have hi2 : Derives Δ (raised_coords% abstractInput 2 (w a b A B)) := of_eq (by simp only [Formula.raise, abstractInput_rename]) (under (under hi F) U)
  have hF : Derives Ξ F := .hyp (Or.inl rfl)
  carry_facts Δ via (under · U) with [hF ⇒ hf2 normalize [F, Formula.raise, SyntaxVariableTableSyntax.shifted_rename]]
  have hU : Derives Δ U := .hyp (Or.inl rfl)
  obtain_object hG : G := raised_coords% abstractEnv 3 (w a b A B) (Fin.last m).castSucc.castSucc (Fin.last (m+2))
    from (raised_coords% (at_base hZ2) 2 (w a b A B) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hf2 hU) in Θ : Δ
  have ho := raised_coords% intro_abstract_pair 3 (w a b A B) (Fin.last m).castSucc.castSucc (Fin.last (m+2)) hG
  exact of_eq (by simp only [Formula.raise, existsAbstract_rename]) ho
end PPAC.Migration.Internal.SyntaxTopAbstractExistence
