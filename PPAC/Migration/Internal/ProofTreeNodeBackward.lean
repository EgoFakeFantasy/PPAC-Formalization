import PPAC.Migration.Internal.ProofTreeNodeForward

/-! 六类载荷、准确局部表与实际子Node构造原node0闭轨迹；无有效父节点假设。 -/
namespace PPAC.Migration.Internal.ProofTreeNodeBackward
open Source SourceAlgebra SourceLogic OmegaSyntax HornExprSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open YesMetaZFC.Automation
open ProofTreeBranchConstruction (shape)

theorem matrix_backward {m} {Γ : Context m} (test : Formula 1) (hZ : ZFContext.Evidence Γ) (kind : Fin 6)
    (w code : Fin m) (env : Fin ((shape kind).extra+2) → Fin m) (hw : Derives Γ (omega w))
    (hl : Derives Γ (ProofAllNodeSyntax.table test w code)) (hm : Derives Γ (ProofTreeNodeSyntax.matrix test kind w code env)) :
    Derives Γ (ProofTreeEntrySyntax.node test w code) := by
  let s := shape kind
  have hcode := ProofTreeConstructorFacts.range hZ (s.extra+2) s.tag w code env hw (.conjL (.conjR hm))
  have hi := SyntaxForestSyntax.intro_inputs 1 w (fun _ => code) (fun _ => hcode)
  obtain_object B := (Formula.mem (Fin.last m) w.castSucc).conj (SyntaxNodeSyntax.constructor 1 0 w.castSucc (fun _ => code.castSucc) (Fin.last m))
    from (SyntaxConstructors.exists_constructor hZ 1 0 w (fun _ => code) hw hi) in Δ : Γ
  have hZ1 := ZFContext.under hZ B
  move_facts (under · B) with [hw => hw1, hm => hm1 : ProofTreeNodeSyntax.matrix_rename,
    hl => hl1 : ProofAllTableRenaming.table_rename]
  have hnat1 := Derives.conjL hm1
  have hp := Derives.impE (.conjR (ProofTreeBranchHead.payload_iff hZ1 s w.castSucc code.castSucc (fun i => (env i).castSucc) hw1 hnat1)) (.conjL (.conjR hm1))
  have hB : Derives Δ B := .hyp (Or.inl rfl)
  have hh := Derives.impE (.conjR (ProofTreeBranchHead.node_iff hZ1 s w.castSucc (Fin.last m) code.castSucc (fun i => (env i).castSucc) hw1 hnat1 hp)) (.conjR hB)
  have hpre := Derives.impE (.conjR (ProofTreeChildren.children_iff test hZ1 s.children w.castSucc (fun i => (env i).castSucc) hw1 hnat1)) (.conjR (.conjR hm1))
  have hmat : Derives Δ (ProofTreeTracedStep.matrix test (ObjectProofTree.branch s false) w.castSucc (Fin.last m) (fun i => (env i).castSucc)) :=
    .conjI hh (.conjI HornRuleSyntax.truth_proved hpre)
  have hlocal := Derives.impE (.conjR (ProofTreeNodeTag.local_iff test hZ1 w.castSucc (Fin.last m) code.castSucc hw1 (.conjR hB))) hl1
  have ht := ProofTreeBranchConstruction.intro_branch test hZ1 kind false w.castSucc (Fin.last m) (fun i => (env i).castSucc) hw1 hnat1 hmat hlocal
  have ho : Derives Δ (ProofTreeEntrySyntax.node test w.castSucc code.castSucc) := by
    apply Derives.exI (Fin.last m)
    simpa only [ProofTreeEntrySyntax.node, Formula.instantiate, Formula.rename, SyntaxNodeSyntax.constructor_rename,
      ProofTreeTraceSyntax.condition_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq] using Derives.conjI (.conjR hB) ht
  exact of_eq (ProofTreeEntryFacts.node_rename test w code Fin.castSucc).symm ho

end PPAC.Migration.Internal.ProofTreeNodeBackward
