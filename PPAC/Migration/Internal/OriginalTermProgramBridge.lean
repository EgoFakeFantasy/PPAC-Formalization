import PPAC.Migration.Internal.OriginalTermScopeElimination

/-! 纯签名项的完整内部作用域桥；以实际恒等／位移／替换列表衔接既有独立项程序。 -/
namespace PPAC.Migration.Internal.OriginalTermProgramBridge
open Source SourceAlgebra SourceLogic OmegaSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem replace_on_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w depth a b c L I R n q : Fin m) (hw : Derives Γ (omega w))
    (hm : Derives Γ (OriginalTermTraceSyntax.metadata w depth L))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (hR : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a c))
    (hL : Derives Γ (SyntaxMixedImageCodeSyntax.termList w b a c L))
    (ht : Derives Γ (SyntaxTermSyntax.term w a b n)) :
    Derives Γ ((OriginalTermTraceSyntax.run true w depth L n q).iff (TermTransformProgramSyntax.run TermTransformProgramSyntax.termProgram w R L n q)) := by
  apply OriginalTermScopeElimination.eliminate w a b n _ ht
  intro bound
  let C := SyntaxTermSyntax.branchWitness bound w (SyntaxTermSyntax.limit bound a b) n
  let Δ := Context.add C (Context.image Formula.raise Γ)
  have hZ1 := ZFContext.under hZ C
  move_facts (under · C) with [hw => hw1, hm => hm1 : OriginalTermTraceSyntax.metadata_rename,
    hI => hI1 : SyntaxIdentityMapSyntax.identityCode_rename, hR => hR1 : IndexTermImageCodeSyntax.converted_rename,
    hL => hL1 : SyntaxMixedImageCodeSyntax.termList_rename]
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  have hbranch : Derives Δ ((Formula.mem (Fin.last m) (SyntaxTermSyntax.limit bound a.castSucc b.castSucc)).conj (SyntaxVariableSyntax.code bound w.castSucc (Fin.last m) n.castSucc)) := of_eq
    (by simp only [C, SyntaxTermSyntax.branchWitness, SyntaxTermSyntax.limit_map]) hC
  have ho := OriginalTermProgramPoint.replace_at_variable hZ1 bound w.castSucc depth.castSucc a.castSucc b.castSucc c.castSucc L.castSucc I.castSucc R.castSucc n.castSucc q.castSucc (Fin.last m) hw1 hm1 hI1 hR1 hL1 (.conjL hbranch) (.conjR hbranch)
  simpa only [Formula.raise, Formula.iff, Formula.rename, OriginalTermTraceSyntax.run_rename, TermTransformProgramSyntax.run_rename] using ho

theorem weaken_on_term {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w depth parameter a b B I J R S n q : Fin m) (hw : Derives Γ (omega w))
    (hm : Derives Γ (OriginalTermTraceSyntax.metadata w depth parameter))
    (hI : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a I))
    (hJ : Derives Γ (SyntaxFreeShiftSyntax.shiftCode w b B J))
    (hR : Derives Γ (IndexTermImageCodeSyntax.converted true w I R a a B))
    (hS : Derives Γ (IndexTermImageCodeSyntax.converted false w J S b a B))
    (ht : Derives Γ (SyntaxTermSyntax.term w a b n)) :
    Derives Γ ((OriginalTermTraceSyntax.run false w depth parameter n q).iff (TermTransformProgramSyntax.run TermTransformProgramSyntax.termProgram w R S n q)) := by
  apply OriginalTermScopeElimination.eliminate w a b n _ ht
  intro bound
  let C := SyntaxTermSyntax.branchWitness bound w (SyntaxTermSyntax.limit bound a b) n
  let Δ := Context.add C (Context.image Formula.raise Γ)
  have hZ1 := ZFContext.under hZ C
  move_facts (under · C) with [hw => hw1, hm => hm1 : OriginalTermTraceSyntax.metadata_rename,
    hI => hI1 : SyntaxIdentityMapSyntax.identityCode_rename, hJ => hJ1 : SyntaxFreeShiftSyntax.shiftCode_rename,
    hR => hR1 : IndexTermImageCodeSyntax.converted_rename, hS => hS1 : IndexTermImageCodeSyntax.converted_rename]
  have hC : Derives Δ C := .hyp (Or.inl rfl)
  have hbranch : Derives Δ ((Formula.mem (Fin.last m) (SyntaxTermSyntax.limit bound a.castSucc b.castSucc)).conj (SyntaxVariableSyntax.code bound w.castSucc (Fin.last m) n.castSucc)) := of_eq
    (by simp only [C, SyntaxTermSyntax.branchWitness, SyntaxTermSyntax.limit_map]) hC
  have ho := OriginalTermProgramPoint.weaken_at_variable hZ1 bound w.castSucc depth.castSucc parameter.castSucc a.castSucc b.castSucc B.castSucc I.castSucc J.castSucc R.castSucc S.castSucc n.castSucc q.castSucc (Fin.last m) hw1 hm1 hI1 hJ1 hR1 hS1 (.conjL hbranch) (.conjR hbranch)
  simpa only [Formula.raise, Formula.iff, Formula.rename, OriginalTermTraceSyntax.run_rename, TermTransformProgramSyntax.run_rename] using ho

end PPAC.Migration.Internal.OriginalTermProgramBridge
