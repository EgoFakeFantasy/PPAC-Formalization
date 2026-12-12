import PPAC.Migration.Internal.OriginalTransformRowSyntax

/-! Lift the original five-field row equation to an existential run, constructing
the internal row from numeric fields in the reverse direction. -/
namespace PPAC.Migration.Internal.OriginalTransformRowRun
open Source SourceAlgebra SourceLogic OmegaSyntax OriginalTransformRowSyntax
open SyntaxRenameQuerySyntax (of_eq)

theorem exists_row {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Nat)
    (w mode depth parameter input output : Fin m) (hw : Derives Γ (omega w))
    (hm : Derives Γ (.mem mode w)) (hd : Derives Γ (.mem depth w)) (hp : Derives Γ (.mem parameter w))
    (hn : Derives Γ (.mem input w)) (hq : Derives Γ (.mem output w)) :
    Derives Γ (.ex ((Formula.mem (Fin.last m) w.castSucc).conj
      (OriginalTransformRowSyntax.row kind w.castSucc mode.castSucc depth.castSucc parameter.castSucc input.castSucc output.castSucc (Fin.last m)))) := by
  have hs : ∀ i, Derives Γ (.mem (HornRowFields.five mode depth parameter input output i) w) := by
    intro i
    exact Fin.cases hm (fun a => Fin.cases hd (fun b => Fin.cases hp (fun c => Fin.cases hn (fun _ => hq) c) b) a) i
  have he := SyntaxConstructors.exists_constructor hZ 5 kind w (HornRowFields.five mode depth parameter input output) hw (SyntaxForestSyntax.intro_inputs 5 _ _ hs)
  exact of_eq (by simp only [SyntaxNodeSyntax.existsConstructor, OriginalTransformRowSyntax.row, FreeWeakenResultSyntax.five_map]) he

theorem run_iff {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind modeIndex : Nat)
    (w mode depth parameter input output : Fin m) (Q : Formula m) (liftedQ : Formula (m+1))
    (hQ : Formula.raise Q = liftedQ) (hw : Derives Γ (omega w))
    (hm : Derives Γ (SyntaxNumeralSyntax.numeral modeIndex mode))
    (hd : Derives Γ (.mem depth w)) (hp : Derives Γ (.mem parameter w))
    (hn : Derives (Context.add Q Γ) ((Formula.mem input w).conj (.mem output w)))
    (atRow : ∀ (E : Formula m) (B : Formula (m+1)),
      let Δ := Context.add B (Context.image Formula.raise (Context.add E Γ))
      ZFContext.Evidence Δ → Derives Δ (omega w.castSucc) →
      Derives Δ (SyntaxNumeralSyntax.numeral modeIndex mode.castSucc) →
      Derives Δ (row kind w.castSucc mode.castSucc depth.castSucc parameter.castSucc
        input.castSucc output.castSucc (Fin.last m)) →
      Derives Δ ((HornLookupConditionSyntax.condition w.castSucc (Fin.last m)).iff liftedQ)) :
    Derives Γ ((run kind w mode depth parameter input output).iff Q) := by
  let atWitness (E : Formula m) (B : Formula (m+1)) :=
    atRow E B (ZFContext.under (ZFContext.add hZ E) B)
      (of_eq (omega_rename w Fin.castSucc) (under (add hw E) B))
      (of_eq (SyntaxNumeralSyntax.numeral_rename modeIndex mode Fin.castSucc) (under (add hm E) B))
  let R := row kind w.castSucc mode.castSucc depth.castSucc parameter.castSucc
    input.castSucc output.castSucc (Fin.last m)
  apply Derives.conjImpI
  · let E := run kind w mode depth parameter input output
    let Ξ := Context.add E Γ
    obtain_object hB : B := R.conj (HornLookupConditionSyntax.condition w.castSucc (Fin.last m))
      from (.hyp (Or.inl rfl)) in Δ : Ξ
    exact of_eq hQ.symm (.impE (.conjL (atWitness E B (.conjL hB))) (.conjR hB))
  · let hZQ := ZFContext.add hZ Q
    have hmode := SyntaxNumerals.range hZQ modeIndex w mode (add hw Q) (add hm Q)
    have hex := exists_row hZQ kind w mode depth parameter input output
      (add hw Q) hmode (add hd Q) (add hp Q) (.conjL hn) (.conjR hn)
    let Ξ := Context.add Q Γ
    obtain_object hB : B := (Formula.mem (Fin.last m) w.castSucc).conj R from hex in Δ : Ξ
    have ho : Derives Δ liftedQ := of_eq hQ (under (Derives.hyp (Or.inl rfl) : Derives (Context.add Q Γ) Q) B)
    have ht := Derives.impE (.conjR (atWitness Q B (.conjR hB))) ho
    exact of_eq (run_rename kind w mode depth parameter input output Fin.castSucc).symm
      (intro_run kind _ _ _ _ _ _ _ (.conjR hB) ht)

end PPAC.Migration.Internal.OriginalTransformRowRun
