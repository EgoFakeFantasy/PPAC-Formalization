import PPAC.Migration.Internal.SyntaxTopEnvironmentSyntax

/-! 每个合法内部目标项及源bound后继，实际取得InstantiateTop的两张完整环境表。 -/
namespace PPAC.Migration.Internal.SyntaxTopInstantiateExistence
open Source SourceAlgebra SourceLogic OmegaSyntax SyntaxRenameQuerySyntax SyntaxTopEnvironmentSyntax
attribute [local irreducible] NaturalRecursionSyntax.matrix

theorem at_tables {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A t u g : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (instantiateInput w a b A t))
    (hu : Derives Γ (SyntaxVariableTableSyntax.identity true w a b u))
    (hg : Derives Γ (SyntaxVariableTableSyntax.identity false w a b g)) :
    Derives Γ (.ex (instantiateEnv w.castSucc a.castSucc b.castSucc A.castSucc t.castSucc (Fin.last m) g.castSucc)) := by
  let F := raised_coords% SyntaxTermImagePrefixSyntax.prefixed 1 (w u a a b t A) (Fin.last m)
  let Δ := Context.add F (Context.image Formula.raise Γ)
  have he := SyntaxTermImagePrefixGraph.exists_prefix hZ w u a a b t A hw
    (SyntaxVariableTableUnique.identity_type true w a b u hu) (.conjL hi) (.conjR hi)
  apply Derives.exE (p := F) he
  move_facts (under · F) with [hu => hu1 : SyntaxVariableTableSyntax.identity_rename,
    hg => hg1 : SyntaxVariableTableSyntax.identity_rename]
  have hF : Derives Δ F := .hyp (Or.inl rfl)
  have hh := intro_instantiate w.castSucc a.castSucc b.castSucc A.castSucc t.castSucc (Fin.last m) g.castSucc u.castSucc (.conjI hu1 (.conjI hF hg1))
  have ho : Derives Δ (.ex (raised_coords% instantiateEnv 2 (w a b A t) (Fin.last (m+1)) g.castSucc.castSucc)) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, instantiateEnv_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hh
  exact of_eq (by simp only [Formula.raise, Formula.rename, instantiateEnv_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]) ho

theorem exists_pair {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a b A t : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (instantiateInput w a b A t)) :
    Derives Γ (existsInstantiate w a b A t) := by
  have hc := Derives.conjL (.conjL hi)
  obtain_object U from (SyntaxVariableTableExistence.identity_exists hZ true w a b hw hc) in Ξ : Γ
  move_facts (under · U) with [hw => hw1, hc => hc1 : SyntaxTermSyntax.contexts_rename]
  obtain_object G := SyntaxVariableTableSyntax.identity false w.castSucc.castSucc a.castSucc.castSucc b.castSucc.castSucc (Fin.last (m+1))
    from (SyntaxVariableTableExistence.identity_exists (ZFContext.under hZ U) false w.castSucc a.castSucc b.castSucc hw1 hc1) in Δ : Ξ
  have hZ2 := ZFContext.under (ZFContext.under hZ U) G
  carry_facts Δ via (under · G) with [hw1 ⇒ hw2 := (omega_rename w.castSucc Fin.castSucc),
    (under hi U) ⇒ hi2 normalize [Formula.raise, instantiateInput_rename]]
  have hU : Derives Ξ U := .hyp (Or.inl rfl)
  carry_facts Δ via (under · G) with [hU ⇒ hu2 normalize [U, Formula.raise, SyntaxVariableTableSyntax.identity_rename]]
  have hG : Derives Δ G := .hyp (Or.inl rfl)
  obtain_object hF : F := raised_coords% instantiateEnv 3 (w a b A t) (Fin.last (m+2)) (Fin.last (m+1)).castSucc
    from (raised_coords% (at_tables hZ2) 2 (w a b A t) (Fin.last m).castSucc (Fin.last (m+1)) hw2 hi2 hu2 hG) in Θ : Δ
  have ho := raised_coords% intro_instantiate_pair 3 (w a b A t) (Fin.last (m+2)) (Fin.last (m+1)).castSucc hF
  exact of_eq (by simp only [Formula.raise, existsInstantiate_rename]) ho
end PPAC.Migration.Internal.SyntaxTopInstantiateExistence
