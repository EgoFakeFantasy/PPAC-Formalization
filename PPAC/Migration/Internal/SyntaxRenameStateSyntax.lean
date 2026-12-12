import PPAC.Migration.Internal.FormulaProofFamily
import PPAC.Migration.SourceFormulaDSL
import PPAC.Migration.Internal.SyntaxMapLiftFiber

/-! 完整公式重命名的七个内部自然状态字段；源码是递归索引，不混入状态。 -/
namespace PPAC.Migration.Internal.SyntaxRenameStateSyntax
open Source SourceAlgebra SourceLogic SyntaxForestSyntax SyntaxMapCodeSyntax FormulaCodeSyntax

def seven {m} (r s a b c d q : Fin m) : Fin 7 → Fin m := Fin.cases r (Fin.cases s (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases q (Fin.elim0)))))))

def cell {m} (w r s a b c d q h : Fin m) : Formula m := forest 7 w (seven r s a b c d q) h

source_relation legal {m n} (w r s a b c d q : Fin m) via ρ :=
  ⟪mapCode(w, a, c, r) ∧ mapCode(w, b, d, s) ∧ formulaCode(w, q, c, d)⟫

formula_proofs StateSyntax.state {
  def state {m} (w r s a b c d q h : Fin m) : Formula m := (cell w r s a b c d q h).conj (legal w r s a b c d q)

  def equalParams {m} (r s a b c d q r1 s1 a1 b1 c1 d1 q1 : Fin m) : Formula m :=
    (Formula.equal r r1).conj ((Formula.equal s s1).conj ((Formula.equal a a1).conj ((Formula.equal b b1).conj ((Formula.equal c c1).conj ((Formula.equal d d1).conj (Formula.equal q q1))))))

  def existsState {m} (w r s a b c d q : Fin m) : Formula m := .ex
    ((Formula.mem (Fin.last m) w.castSucc).conj (state w.castSucc r.castSucc s.castSucc a.castSucc b.castSucc c.castSucc d.castSucc q.castSucc (Fin.last m)))

  theorem seven_map {m n} (r s a b c d q : Fin m) (ρ : Fin m → Fin n) :
      (fun j => ρ (seven r s a b c d q j)) = seven (ρ r) (ρ s) (ρ a) (ρ b) (ρ c) (ρ d) (ρ q) := by
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases rfl (fun j => ?_) j
    refine Fin.cases rfl (fun j => ?_) j
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
}

derive_rename cell {m n} (w r s a b c d q h) with ρ using [forest_rename, seven_map]

derive_rename state {m n} (w r s a b c d q h) with ρ using [Formula.rename, cell_rename, legal_rename]

derive_rename existsState {m n} (w r s a b c d q) with ρ using
  [Formula.rename, state_rename, Formula.liftRen, Fin.lastCases_last, Fin.lastCases_castSucc]

theorem under_seven {m} {Γ : Context m} {P : Formula m} (hp : Derives Γ P) (B : Formula (m+7)) :
    Derives (Context.add B (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Γ))))))))) P.raise.raise.raise.raise.raise.raise.raise :=
  .weaken (fun _ h => Or.inr h) (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (Derives.rename Fin.castSucc (hp))))))))

theorem zf_under_seven {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (B : Formula (m+7)) :
    ZFContext.Evidence (Context.add B (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Γ))))))))) := ZFContext.add (ZFContext.rename (ZFContext.rename (ZFContext.rename (ZFContext.rename (ZFContext.rename (ZFContext.rename (ZFContext.rename (hZ) Fin.castSucc) Fin.castSucc) Fin.castSucc) Fin.castSucc) Fin.castSucc) Fin.castSucc) Fin.castSucc) B

theorem eliminate_seven {m} {Γ : Context m} (B : Formula (m+7)) (Q : Formula m)
    (he : Derives Γ (.ex (.ex (.ex (.ex (.ex (.ex (.ex (B)))))))))
    (hc : Derives (Context.add B (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Context.image Formula.raise (Γ))))))))) Q.raise.raise.raise.raise.raise.raise.raise) : Derives Γ Q := by
  apply Derives.exE he
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  apply Derives.exE (.hyp (Or.inl rfl))
  refine Derives.weaken ?_ hc
  rintro p (hp | ⟨s1, ⟨s2, ⟨s3, ⟨s4, ⟨s5, ⟨s6, hs, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩)
  · exact Or.inl hp
  · exact Or.inr ⟨s1, Or.inr ⟨s2, Or.inr ⟨s3, Or.inr ⟨s4, Or.inr ⟨s5, Or.inr ⟨s6, Or.inr hs, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩

end PPAC.Migration.Internal.SyntaxRenameStateSyntax
