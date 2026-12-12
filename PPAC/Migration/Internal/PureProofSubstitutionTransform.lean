import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.PureProofSubstitutionQueries
import PPAC.Migration.Internal.OriginalTransformExprQuery

/-! 原替换节点的确切mode3查询与独立程序双条件；模式数码在对象EX中取得。 -/
namespace PPAC.Migration.Internal.PureProofSubstitutionTransform
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax PureProofSubstitutionQueries
open SyntaxRenameQuerySyntax (of_eq)

theorem transform_query_at_mode {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z mode : Fin m) (env : Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 6 w env)) (hz : Derives Γ (empty z))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral 3 mode)) :
    Derives Γ ((OriginalTransformExprQuery.query substitutionTransform w env).iff
      (OriginalTransformRowSyntax.run 3 w mode z (env 3) (env 5) (env 1))) :=
  OriginalTransformExprQuery.transform_query_iff hZ 3 (.var 3) 5 1 w z mode (env 3) env hw hn hz hm (.conjI (environmentNat_at w env hn 3) (.eqRefl _))

theorem guarded_query_at_mode {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z mode : Fin m) (env : Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 6 w env)) (hz : Derives Γ (empty z))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral 3 mode))
    (hf : Derives Γ (PureSyntaxExprQuery.query substitutionFormula w env))
    (ha : Derives Γ (PureSyntaxExprQuery.query substitutionArguments w env)) :
    Derives Γ ((OriginalTransformExprQuery.query substitutionTransform w env).iff
      (FreeSubstProgramSyntax.executed w z (env 2) (env 0) (env 3) (env 5) (env 1))) :=
  SyntaxTypeLocalTransfer.iff_trans (transform_query_at_mode hZ w z mode env hw hn hz hm)
    (guarded_run_iff hZ w z mode env hw hn hz hm hf ha)

theorem guarded_query_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m) (env : Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 6 w env)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (PureSyntaxExprQuery.query substitutionFormula w env))
    (ha : Derives Γ (PureSyntaxExprQuery.query substitutionArguments w env)) :
    Derives Γ ((OriginalTransformExprQuery.query substitutionTransform w env).iff
      (FreeSubstProgramSyntax.executed w z (env 2) (env 0) (env 3) (env 5) (env 1))) := by
  with_zf hZ as hZ1 : obtain_object hB : B from (SyntaxNumerals.exists_numeral hZ 3 w hw) in Δ : Γ
  move_facts (under · B) with [hw => hw1, hn => hn1 : environmentNat_rename, hz => hz1 : empty_rename,
    hf => hf1 : PureSyntaxExprQuery.query_rename, ha => ha1 : PureSyntaxExprQuery.query_rename]
  have hout := guarded_query_at_mode hZ1 w.castSucc z.castSucc (Fin.last m) (fun i => (env i).castSucc) hw1 hn1 hz1 (.conjR hB) hf1 ha1
  exact of_eq (by simp only [Formula.raise, Formula.iff, Formula.rename, OriginalTransformExprQuery.query_rename, FreeSubstProgramSyntax.executed_rename]) hout

def bundle {m} (w : Fin m) (env : Fin 6 → Fin m) : Formula m :=
  (PureSyntaxExprQuery.query substitutionFormula w env).conj
    ((PureSyntaxExprQuery.query substitutionArguments w env).conj (OriginalTransformExprQuery.query substitutionTransform w env))

source_relation specification {m l} (w z : Fin m) (env : Fin 6 → Fin m) via ρ :=
  ⟪FormulaCodeSyntax.formulaCode(w, env @ 5, z, env @ 2)
    ∧ FreeSubstProgramSyntax.executed(w, z, env @ 2, env @ 0, env @ 3, env @ 5, env @ 1)⟫

theorem bundle_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z : Fin m) (env : Fin 6 → Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (environmentNat 6 w env)) (hz : Derives Γ (empty z)) :
    Derives Γ ((bundle w env).iff (specification w z env)) := by
  apply Derives.conjI
  · assume_object E : bundle w env with_fact hE
    have hZ1 := ZFContext.add hZ E
    have htype := Derives.impE (.conjL (substitution_formula_iff hZ1 w z env (add hw E) (add hn E) (add hz E))) (.conjL hE)
    have hout := Derives.impE (.conjL (guarded_query_iff hZ1 w z env (add hw E) (add hn E) (add hz E) (.conjL hE) (.conjL (.conjR hE)))) (.conjR (.conjR hE))
    exact .conjI htype hout
  · assume_object E : specification w z env with_fact hE
    have hZ1 := ZFContext.add hZ E
    have hf := Derives.impE (.conjR (substitution_formula_iff hZ1 w z env (add hw E) (add hn E) (add hz E))) (.conjL hE)
    have hlist := Derives.impE (.conjR (EmptyBoundFreeInputs.list_iff hZ1 w (env 2) z (env 0) (env 3) (add hw E) (add hz E))) (.conjL (.conjR hE))
    have ha := Derives.impE (.conjR (substitution_arguments_iff hZ1 w z env (add hw E) (add hn E) (add hz E))) hlist
    have hq := Derives.impE (.conjR (guarded_query_iff hZ1 w z env (add hw E) (add hn E) (add hz E) hf ha)) (.conjR hE)
    exact .conjI hf (.conjI ha hq)

end PPAC.Migration.Internal.PureProofSubstitutionTransform
