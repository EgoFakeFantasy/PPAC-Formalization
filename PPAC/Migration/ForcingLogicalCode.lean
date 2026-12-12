import PPAC.Migration.ForcingNegCode
import PPAC.Migration.ForcingExistCode

/-! Exact remaining native logical operations for the internal forcing-code
interpreter. The fixed source toBasic normalizations are preserved: OR becomes
NEG(AND(NEG left,NEG right)), IMP becomes NEG(AND(left,NEG right)), IFF is
the conjunction of the two implications, and ALL becomes NEG(EX(NEG child)).
Every intermediate is an object witness, constructed using the already proved
negative/existential operations and native AND. This is not yet a complete raw
recursive interpreter, uniform coded axiom forcing or the final Proof/Con. -/
namespace PPAC.Migration.ForcingLogicalCode
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open FormulaCodeSyntax (formulaCode formulaCode_rename)
set_option maxRecDepth 16384

source_relation private andCode {m l} (w a f N M Q : Fin m) via r :=
  FormulaCodeConstructSyntax.typedAt 2 5 w (SyntaxAtomSyntax.two N M) Q a f
  naturality_by simp only [andCode, FormulaCodeConstructSyntax.typedAt_rename, SyntaxAtomSyntax.two_map]
source_relation private existsAnd {m l} (w a f N M : Fin m) via r := ⟪∃ x, andCode(w, a, f, N, M, x)⟫
private theorem and_total {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w a f N M : Fin m)
    (hw : Derives Γ (omega w)) (hn : Derives Γ (formulaCode w N a f)) (hm : Derives Γ (formulaCode w M a f)) :
    Derives Γ (existsAnd w a f N M) := by
  have he := FormulaCodeConstruct.exists_of_fiber 2 5 w (SyntaxAtomSyntax.two N M) a f
    (FormulaCodeConstructors.binary0 hZ w a f N M hw (.conjI (.conjR (FormulaCodeProperties.guards w N a f hn)) (.conjI hn hm)))
  obtain_object hT : T := (Formula.mem (Fin.last m) w.castSucc).conj (andCode w.castSucc a.castSucc f.castSucc N.castSucc M.castSucc (Fin.last m))
    from he in Δ : Γ
  have ho : Derives Δ (existsAnd w.castSucc a.castSucc f.castSucc N.castSucc M.castSucc) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, andCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjR hT)
  exact of_eq (existsAnd_rename w a f N M Fin.castSucc).symm ho
private theorem and_type {m} {Γ : Context m} (w a f N M Q : Fin m)
    (h : Derives Γ (andCode w a f N M Q)) : Derives Γ (formulaCode w Q a f) := .conjR h

private structure BinaryInputs {m} (n : Nat) (Γ : Context m) (w a A f j N M : Fin m) : Prop where
  hw : Derives Γ (omega w)
  hs : Derives Γ (successor A a)
  hf : Derives Γ (SyntaxNumeralSyntax.numeral (n+2) f)
  hj : Derives Γ (SyntaxNumeralSyntax.numeral (n+1) j)
  hn : Derives Γ (formulaCode w N a f)
  hm : Derives Γ (formulaCode w M a f)
private theorem underBinaryInputs {n m} {Γ : Context m} {w a A f j N M : Fin m}
    (h : BinaryInputs n Γ w a A f j N M) (T : Formula (m+1)) :
    BinaryInputs n (Context.add T (Context.image Formula.raise Γ)) w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc := by
  exact ⟨of_eq (omega_rename w Fin.castSucc) (under h.hw T),
    of_eq (successor_rename A a Fin.castSucc) (under h.hs T),
    of_eq (SyntaxNumeralSyntax.numeral_rename (n+2) f Fin.castSucc) (under h.hf T),
    of_eq (SyntaxNumeralSyntax.numeral_rename (n+1) j Fin.castSucc) (under h.hj T),
    of_eq (formulaCode_rename w N a f Fin.castSucc) (under h.hn T),
    of_eq (formulaCode_rename w M a f Fin.castSucc) (under h.hm T)⟩

private structure AllInputs {m} (n : Nat) (Γ : Context m) (w a A B C f j N : Fin m) : Prop where
  hw : Derives Γ (omega w)
  ha : Derives Γ (Formula.mem a w)
  hA : Derives Γ (successor A a)
  hB : Derives Γ (successor B A)
  hC : Derives Γ (successor C B)
  hf : Derives Γ (SyntaxNumeralSyntax.numeral (n+2) f)
  hj : Derives Γ (SyntaxNumeralSyntax.numeral (n+1) j)
  hn : Derives Γ (formulaCode w N A f)
private theorem underAllInputs {n m} {Γ : Context m} {w a A B C f j N : Fin m}
    (h : AllInputs n Γ w a A B C f j N) (T : Formula (m+1)) :
    AllInputs n (Context.add T (Context.image Formula.raise Γ)) w.castSucc a.castSucc A.castSucc B.castSucc C.castSucc f.castSucc j.castSucc N.castSucc := by
  exact ⟨of_eq (omega_rename w Fin.castSucc) (under h.hw T),
    under h.ha T,
    of_eq (successor_rename A a Fin.castSucc) (under h.hA T),
    of_eq (successor_rename B A Fin.castSucc) (under h.hB T),
    of_eq (successor_rename C B Fin.castSucc) (under h.hC T),
    of_eq (SyntaxNumeralSyntax.numeral_rename (n+2) f Fin.castSucc) (under h.hf T),
    of_eq (SyntaxNumeralSyntax.numeral_rename (n+1) j Fin.castSucc) (under h.hj T),
    of_eq (formulaCode_rename w N A f Fin.castSucc) (under h.hn T)⟩

source_relation private impData {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) (v : Fin 2 → Fin m) via r :=
  ⟪ForcingNegCode.compiled(R, w, a, A, f, j, M, v @ 0) ∧ (andCode(w, a, f, N, v @ 0, v @ 1) ∧ ForcingNegCode.compiled(R, w, a, A, f, j, v @ 1, Q))⟫
private def impBody {n m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) : Formula (m+2) :=
  impData R (old 2 w) (old 2 a) (old 2 A) (old 2 f) (old 2 j) (old 2 N) (old 2 M) (old 2 Q) (slot 2)
source_relation private impCode {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) via r := existsMany 2 (impBody R w a A f j N M Q)
  naturality_by simp only [impCode, existsMany_rename, impBody, impData_rename, lift_old, lift_slot]
source_relation private existsImp {n m l} (R : Source.Formula (n+2)) (w a A f j N M : Fin m) via r :=
  ⟪∃ x, impCode(R, w, a, A, f, j, N, M, x)⟫

private theorem imp_stage2 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M u0 u1 : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    (h0 : Derives Γ (ForcingNegCode.compiled R w a A f j M u0))
    (h1 : Derives Γ (andCode w a f N u0 u1))
    : Derives Γ (existsImp R w a A f j N M) := by
  obtain_object hT : T from (ForcingNegCode.total hZ R w a A f j u1 h.hw h.hs h.hf h.hj (and_type w a f N u0 u1 h1)) in Δ : Γ
  move_facts (under · T) with [h0 => h0u : ForcingNegCode.compiled_rename, h1 => h1u]
  let v : Fin 2 → Fin (m+1) := Fin.cases u0.castSucc (Fin.cases u1.castSucc (fun i => Fin.elim0 i))
  have hd : Derives Δ (raised_coords% (impData R) 1 (w a A f j N M) (Fin.last m) v) := (.conjI h0u (.conjI h1u hT))
  have hc : Derives Δ (raised_coords% (impCode R) 1 (w a A f j N M) (Fin.last m)) := by
    apply HornBinderRules.intro_many 2 _ v
    exact of_eq (by simp only [impBody, impData_rename, assign_old, assign_slot]) hd
  have ho : Derives Δ (raised_coords% (existsImp R) 1 (w a A f j N M)) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, impCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc
  exact of_eq (existsImp_rename R w a A f j N M Fin.castSucc).symm ho

private theorem imp_stage1 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M u0 : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    (h0 : Derives Γ (ForcingNegCode.compiled R w a A f j M u0))
    : Derives Γ (existsImp R w a A f j N M) := by
  obtain_object hT : T from (and_total hZ w a f N u0 h.hw h.hn (ForcingNegCode.compiled_type R w a A f j M u0 h0)) in Δ : Γ
  have h0u := of_eq (ForcingNegCode.compiled_rename R w a A f j M u0 Fin.castSucc) (under h0 T)
  have ho := imp_stage2 (ZFContext.under hZ T) R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc u0.castSucc (Fin.last m) (underBinaryInputs h T) h0u hT
  exact of_eq (existsImp_rename R w a A f j N M Fin.castSucc).symm ho

private theorem imp_stage0 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    : Derives Γ (existsImp R w a A f j N M) := by
  obtain_object hT : T from (ForcingNegCode.total hZ R w a A f j M h.hw h.hs h.hf h.hj h.hm) in Δ : Γ
  have ho := imp_stage1 (ZFContext.under hZ T) R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc (Fin.last m) (underBinaryInputs h T)  hT
  exact of_eq (existsImp_rename R w a A f j N M Fin.castSucc).symm ho

private theorem imp_type {n m} {Γ : Context m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m)
    (h : Derives Γ (impCode R w a A f j N M Q)) : Derives Γ (formulaCode w Q a f) := by
  obtain_objects 2, hT : T := impBody R w a A f j N M Q from h in Δ : Γ
  exact of_eq (formulaCode_rename w Q a f (old 2)).symm (ForcingNegCode.compiled_type R (old 2 w) (old 2 a) (old 2 A) (old 2 f) (old 2 j) (slot 2 1) (old 2 Q) (.conjR (.conjR hT)))

source_relation private orData {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) (v : Fin 3 → Fin m) via r :=
  ⟪ForcingNegCode.compiled(R, w, a, A, f, j, N, v @ 0) ∧ (ForcingNegCode.compiled(R, w, a, A, f, j, M, v @ 1) ∧ (andCode(w, a, f, v @ 0, v @ 1, v @ 2) ∧ ForcingNegCode.compiled(R, w, a, A, f, j, v @ 2, Q)))⟫
private def orBody {n m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) : Formula (m+3) :=
  orData R (old 3 w) (old 3 a) (old 3 A) (old 3 f) (old 3 j) (old 3 N) (old 3 M) (old 3 Q) (slot 3)
source_relation private orCode {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) via r := existsMany 3 (orBody R w a A f j N M Q)
  naturality_by simp only [orCode, existsMany_rename, orBody, orData_rename, lift_old, lift_slot]
source_relation private existsOr {n m l} (R : Source.Formula (n+2)) (w a A f j N M : Fin m) via r :=
  ⟪∃ x, orCode(R, w, a, A, f, j, N, M, x)⟫

private theorem or_stage3 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M u0 u1 u2 : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    (h0 : Derives Γ (ForcingNegCode.compiled R w a A f j N u0))
    (h1 : Derives Γ (ForcingNegCode.compiled R w a A f j M u1))
    (h2 : Derives Γ (andCode w a f u0 u1 u2))
    : Derives Γ (existsOr R w a A f j N M) := by
  obtain_object hT : T from (ForcingNegCode.total hZ R w a A f j u2 h.hw h.hs h.hf h.hj (and_type w a f u0 u1 u2 h2)) in Δ : Γ
  move_facts (under · T) with [h0 => h0u : ForcingNegCode.compiled_rename, h1 => h1u : ForcingNegCode.compiled_rename,
    h2 => h2u]
  let v : Fin 3 → Fin (m+1) := Fin.cases u0.castSucc (Fin.cases u1.castSucc (Fin.cases u2.castSucc (fun i => Fin.elim0 i)))
  have hd : Derives Δ (raised_coords% (orData R) 1 (w a A f j N M) (Fin.last m) v) := (.conjI h0u (.conjI h1u (.conjI h2u hT)))
  have hc : Derives Δ (raised_coords% (orCode R) 1 (w a A f j N M) (Fin.last m)) := by
    apply HornBinderRules.intro_many 3 _ v
    exact of_eq (by simp only [orBody, orData_rename, assign_old, assign_slot]) hd
  have ho : Derives Δ (raised_coords% (existsOr R) 1 (w a A f j N M)) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, orCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc
  exact of_eq (existsOr_rename R w a A f j N M Fin.castSucc).symm ho

private theorem or_stage2 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M u0 u1 : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    (h0 : Derives Γ (ForcingNegCode.compiled R w a A f j N u0))
    (h1 : Derives Γ (ForcingNegCode.compiled R w a A f j M u1))
    : Derives Γ (existsOr R w a A f j N M) := by
  obtain_object hT : T := andCode w.castSucc a.castSucc f.castSucc u0.castSucc u1.castSucc (Fin.last m)
    from (and_total hZ w a f u0 u1 h.hw (ForcingNegCode.compiled_type R w a A f j N u0 h0) (ForcingNegCode.compiled_type R w a A f j M u1 h1)) in Δ : Γ
  move_facts (under · T) with [h0 => h0u : ForcingNegCode.compiled_rename, h1 => h1u : ForcingNegCode.compiled_rename]
  have ho := or_stage3 (ZFContext.under hZ T) R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc u0.castSucc u1.castSucc (Fin.last m) (underBinaryInputs h T) h0u h1u hT
  exact of_eq (existsOr_rename R w a A f j N M Fin.castSucc).symm ho

private theorem or_stage1 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M u0 : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    (h0 : Derives Γ (ForcingNegCode.compiled R w a A f j N u0))
    : Derives Γ (existsOr R w a A f j N M) := by
  obtain_object hT : T from (ForcingNegCode.total hZ R w a A f j M h.hw h.hs h.hf h.hj h.hm) in Δ : Γ
  have h0u := of_eq (ForcingNegCode.compiled_rename R w a A f j N u0 Fin.castSucc) (under h0 T)
  have ho := or_stage2 (ZFContext.under hZ T) R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc u0.castSucc (Fin.last m) (underBinaryInputs h T) h0u hT
  exact of_eq (existsOr_rename R w a A f j N M Fin.castSucc).symm ho

private theorem or_stage0 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    : Derives Γ (existsOr R w a A f j N M) := by
  obtain_object hT : T from (ForcingNegCode.total hZ R w a A f j N h.hw h.hs h.hf h.hj h.hn) in Δ : Γ
  have ho := or_stage1 (ZFContext.under hZ T) R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc (Fin.last m) (underBinaryInputs h T)  hT
  exact of_eq (existsOr_rename R w a A f j N M Fin.castSucc).symm ho

private theorem or_type {n m} {Γ : Context m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m)
    (h : Derives Γ (orCode R w a A f j N M Q)) : Derives Γ (formulaCode w Q a f) := by
  obtain_objects 3, hT : T := orBody R w a A f j N M Q from h in Δ : Γ
  exact of_eq (formulaCode_rename w Q a f (old 3)).symm (ForcingNegCode.compiled_type R (old 3 w) (old 3 a) (old 3 A) (old 3 f) (old 3 j) (slot 3 2) (old 3 Q) (.conjR (.conjR (.conjR hT))))

source_relation private iffData {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) (v : Fin 2 → Fin m) via r :=
  ⟪impCode(R, w, a, A, f, j, N, M, v @ 0) ∧ (impCode(R, w, a, A, f, j, M, N, v @ 1) ∧ andCode(w, a, f, v @ 0, v @ 1, Q))⟫
private def iffBody {n m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) : Formula (m+2) :=
  iffData R (old 2 w) (old 2 a) (old 2 A) (old 2 f) (old 2 j) (old 2 N) (old 2 M) (old 2 Q) (slot 2)
source_relation private iffCode {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) via r := existsMany 2 (iffBody R w a A f j N M Q)
  naturality_by simp only [iffCode, existsMany_rename, iffBody, iffData_rename, lift_old, lift_slot]
source_relation private existsIff {n m l} (R : Source.Formula (n+2)) (w a A f j N M : Fin m) via r :=
  ⟪∃ x, iffCode(R, w, a, A, f, j, N, M, x)⟫

private theorem iff_stage2 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M u0 u1 : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    (h0 : Derives Γ (impCode R w a A f j N M u0))
    (h1 : Derives Γ (impCode R w a A f j M N u1))
    : Derives Γ (existsIff R w a A f j N M) := by
  obtain_object hT : T from (and_total hZ w a f u0 u1 h.hw (imp_type R w a A f j N M u0 h0) (imp_type R w a A f j M N u1 h1)) in Δ : Γ
  move_facts (under · T) with [h0 => h0u, h1 => h1u]
  let v : Fin 2 → Fin (m+1) := Fin.cases u0.castSucc (Fin.cases u1.castSucc (fun i => Fin.elim0 i))
  have hd : Derives Δ (raised_coords% (iffData R) 1 (w a A f j N M) (Fin.last m) v) := (.conjI h0u (.conjI h1u hT))
  have hc : Derives Δ (raised_coords% (iffCode R) 1 (w a A f j N M) (Fin.last m)) := by
    apply HornBinderRules.intro_many 2 _ v
    exact of_eq (by simp only [iffBody, iffData_rename, assign_old, assign_slot]) hd
  have ho : Derives Δ (raised_coords% (existsIff R) 1 (w a A f j N M)) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, iffCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc
  exact of_eq (existsIff_rename R w a A f j N M Fin.castSucc).symm ho

private theorem iff_stage1 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M u0 : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    (h0 : Derives Γ (impCode R w a A f j N M u0))
    : Derives Γ (existsIff R w a A f j N M) := by
  obtain_object hT : T from (imp_stage0 hZ R w a A f j M N ⟨h.hw,h.hs,h.hf,h.hj,h.hm,h.hn⟩) in Δ : Γ
  have h0u := of_eq (impCode_rename R w a A f j N M u0 Fin.castSucc) (under h0 T)
  have ho := iff_stage2 (ZFContext.under hZ T) R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc u0.castSucc (Fin.last m) (underBinaryInputs h T) h0u hT
  exact of_eq (existsIff_rename R w a A f j N M Fin.castSucc).symm ho

private theorem iff_stage0 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (w a A f j N M : Fin m) (h : BinaryInputs n Γ w a A f j N M)
    : Derives Γ (existsIff R w a A f j N M) := by
  obtain_object hT : T from (imp_stage0 hZ R w a A f j N M ⟨h.hw,h.hs,h.hf,h.hj,h.hn,h.hm⟩) in Δ : Γ
  have ho := iff_stage1 (ZFContext.under hZ T) R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc (Fin.last m) (underBinaryInputs h T)  hT
  exact of_eq (existsIff_rename R w a A f j N M Fin.castSucc).symm ho

private theorem iff_type {n m} {Γ : Context m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m)
    (h : Derives Γ (iffCode R w a A f j N M Q)) : Derives Γ (formulaCode w Q a f) := by
  obtain_objects 2, hT : T := iffBody R w a A f j N M Q from h in Δ : Γ
  exact of_eq (formulaCode_rename w Q a f (old 2)).symm (and_type (old 2 w) (old 2 a) (old 2 f) (slot 2 0) (slot 2 1) (old 2 Q) (.conjR (.conjR hT)))

source_relation private allData {n m l} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N Q : Fin m) (v : Fin 2 → Fin m) via r :=
  ⟪ForcingNegCode.compiled(R, w, A, B, f, j, N, v @ 0) ∧ (ForcingExistCode.compiled(R, H, w, a, A, B, C, f, j, v @ 0, v @ 1) ∧ ForcingNegCode.compiled(R, w, a, A, f, j, v @ 1, Q))⟫
private def allBody {n m} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N Q : Fin m) : Formula (m+2) :=
  allData R H (old 2 w) (old 2 a) (old 2 A) (old 2 B) (old 2 C) (old 2 f) (old 2 j) (old 2 N) (old 2 Q) (slot 2)
source_relation private allCode {n m l} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N Q : Fin m) via r := existsMany 2 (allBody R H w a A B C f j N Q)
  naturality_by simp only [allCode, existsMany_rename, allBody, allData_rename, lift_old, lift_slot]
source_relation private existsAll {n m l} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N : Fin m) via r :=
  ⟪∃ x, allCode(R, H, w, a, A, B, C, f, j, N, x)⟫

private theorem all_stage2 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N u0 u1 : Fin m) (h : AllInputs n Γ w a A B C f j N)
    (h0 : Derives Γ (ForcingNegCode.compiled R w A B f j N u0))
    (h1 : Derives Γ (ForcingExistCode.compiled R H w a A B C f j u0 u1))
    : Derives Γ (existsAll R H w a A B C f j N) := by
  obtain_object hT : T := raised_coords% (ForcingNegCode.compiled R) 1 (w a A f j u1) (Fin.last m)
    from (ForcingNegCode.total hZ R w a A f j u1 h.hw h.hA h.hf h.hj (ForcingExistCode.compiled_type R H w a A B C f j u0 u1 h1)) in Δ : Γ
  have h0u := of_eq (ForcingNegCode.compiled_rename R w A B f j N u0 Fin.castSucc) (under h0 T)
  have h1u := of_eq (ForcingExistCode.compiled_rename R H w a A B C f j u0 u1 Fin.castSucc) (under h1 T)
  let v : Fin 2 → Fin (m+1) := Fin.cases u0.castSucc (Fin.cases u1.castSucc (fun i => Fin.elim0 i))
  have hd : Derives Δ (raised_coords% (allData R H) 1 (w a A B C f j N) (Fin.last m) v) := (.conjI h0u (.conjI h1u hT))
  have hc : Derives Δ (raised_coords% (allCode R H) 1 (w a A B C f j N) (Fin.last m)) := by
    apply HornBinderRules.intro_many 2 _ v
    exact of_eq (by simp only [allBody, allData_rename, assign_old, assign_slot]) hd
  have ho : Derives Δ (raised_coords% (existsAll R H) 1 (w a A B C f j N)) := by
    apply Derives.exI (Fin.last m)
    exact of_eq (by simp only [Formula.instantiate, allCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hc
  exact of_eq (existsAll_rename R H w a A B C f j N Fin.castSucc).symm ho

private theorem all_stage1 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N u0 : Fin m) (h : AllInputs n Γ w a A B C f j N)
    (h0 : Derives Γ (ForcingNegCode.compiled R w A B f j N u0))
    : Derives Γ (existsAll R H w a A B C f j N) := by
  obtain_object hT : T := raised_coords% (ForcingExistCode.compiled R H) 1 (w a A B C f j u0) (Fin.last m)
    from (ForcingExistCode.total hZ R H w a A B C f j u0 h.hw h.ha h.hA h.hB h.hC h.hf h.hj (ForcingNegCode.compiled_type R w A B f j N u0 h0)) in Δ : Γ
  have h0u := of_eq (ForcingNegCode.compiled_rename R w A B f j N u0 Fin.castSucc) (under h0 T)
  have ho := all_stage2 (ZFContext.under hZ T) R H w.castSucc a.castSucc A.castSucc B.castSucc C.castSucc f.castSucc j.castSucc N.castSucc u0.castSucc (Fin.last m) (underAllInputs h T) h0u hT
  exact of_eq (existsAll_rename R H w a A B C f j N Fin.castSucc).symm ho

private theorem all_stage0 {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N : Fin m) (h : AllInputs n Γ w a A B C f j N)
    : Derives Γ (existsAll R H w a A B C f j N) := by
  obtain_object hT : T from (ForcingNegCode.total hZ R w A B f j N h.hw h.hB h.hf h.hj h.hn) in Δ : Γ
  have ho := all_stage1 (ZFContext.under hZ T) R H w.castSucc a.castSucc A.castSucc B.castSucc C.castSucc f.castSucc j.castSucc N.castSucc (Fin.last m) (underAllInputs h T)  hT
  exact of_eq (existsAll_rename R H w a A B C f j N Fin.castSucc).symm ho

private theorem all_type {n m} {Γ : Context m} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N Q : Fin m)
    (h : Derives Γ (allCode R H w a A B C f j N Q)) : Derives Γ (formulaCode w Q a f) := by
  obtain_objects 2, hT : T := allBody R H w a A B C f j N Q from h in Δ : Γ
  exact of_eq (formulaCode_rename w Q a f (old 2)).symm (ForcingNegCode.compiled_type R (old 2 w) (old 2 a) (old 2 A) (old 2 f) (old 2 j) (slot 2 1) (old 2 Q) (.conjR (.conjR hT)))

abbrev implicationData {n m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  impData R w a A f j N M Q v

theorem implicationData_rename {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m)
    (v : Fin 2 → Fin m) (r : Fin m → Fin l) :
    (implicationData R w a A f j N M Q v).rename r =
      implicationData R (r w) (r a) (r A) (r f) (r j) (r N) (r M) (r Q) (r ∘ v) :=
  impData_rename R w a A f j N M Q v r

abbrev disjunctionData {n m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) (v : Fin 3 → Fin m) : Formula m :=
  orData R w a A f j N M Q v

theorem disjunctionData_rename {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m)
    (v : Fin 3 → Fin m) (r : Fin m → Fin l) :
    (disjunctionData R w a A f j N M Q v).rename r =
      disjunctionData R (r w) (r a) (r A) (r f) (r j) (r N) (r M) (r Q) (r ∘ v) :=
  orData_rename R w a A f j N M Q v r

abbrev biconditionalData {n m} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) (v : Fin 2 → Fin m) : Formula m :=
  iffData R w a A f j N M Q v

theorem biconditionalData_rename {n m l} (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m)
    (v : Fin 2 → Fin m) (r : Fin m → Fin l) :
    (biconditionalData R w a A f j N M Q v).rename r =
      biconditionalData R (r w) (r a) (r A) (r f) (r j) (r N) (r M) (r Q) (r ∘ v) :=
  iffData_rename R w a A f j N M Q v r

/-- The exact four native binary cases, in original tag order 5/6/7/8. -/
def binary {n m} (kind : Fin 4) (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) : Formula m :=
  Fin.cases (andCode w a f N M Q)
    (Fin.cases (orCode R w a A f j N M Q)
      (Fin.cases (impCode R w a A f j N M Q) (fun _ => iffCode R w a A f j N M Q))) kind

derive_rename binary {n m l} (kind : Fin 4) (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m) (r : Fin m → Fin l) by
  refine Fin.cases ?_ (fun i => ?_) kind
  · exact andCode_rename w a f N M Q r
  · refine Fin.cases ?_ (fun branchIndex => ?_) i
    · exact orCode_rename R w a A f j N M Q r
    · refine Fin.cases ?_ (fun _ => ?_) branchIndex
      · exact impCode_rename R w a A f j N M Q r
      · exact iffCode_rename R w a A f j N M Q r
def existsBinary {n m} (kind : Fin 4) (R : Source.Formula (n+2)) (w a A f j N M : Fin m) : Formula m := .ex
  (binary kind R w.castSucc a.castSucc A.castSucc f.castSucc j.castSucc N.castSucc M.castSucc (Fin.last m))

theorem binary_total {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (kind : Fin 4) (R : Source.Formula (n+2))
    (w a A f j N M : Fin m) (hw : Derives Γ (omega w)) (hs : Derives Γ (successor A a))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (n+2) f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral (n+1) j))
    (hn : Derives Γ (formulaCode w N a f)) (hm : Derives Γ (formulaCode w M a f)) : Derives Γ (existsBinary kind R w a A f j N M) := by
  refine Fin.cases ?_ (fun i => ?_) kind
  · exact and_total hZ w a f N M hw hn hm
  · refine Fin.cases ?_ (fun branchIndex => ?_) i
    · exact or_stage0 hZ R w a A f j N M ⟨hw,hs,hf,hj,hn,hm⟩
    · refine Fin.cases ?_ (fun _ => ?_) branchIndex
      · exact imp_stage0 hZ R w a A f j N M ⟨hw,hs,hf,hj,hn,hm⟩
      · exact iff_stage0 hZ R w a A f j N M ⟨hw,hs,hf,hj,hn,hm⟩
theorem binary_type {n m} {Γ : Context m} (kind : Fin 4) (R : Source.Formula (n+2)) (w a A f j N M Q : Fin m)
    (h : Derives Γ (binary kind R w a A f j N M Q)) : Derives Γ (formulaCode w Q a f) := by
  revert h
  refine Fin.cases ?_ (fun i => ?_) kind
  · intro h; exact and_type w a f N M Q h
  · refine Fin.cases ?_ (fun branchIndex => ?_) i
    · intro h; exact or_type R w a A f j N M Q h
    · refine Fin.cases ?_ (fun _ => ?_) branchIndex
      · intro h; exact imp_type R w a A f j N M Q h
      · intro h; exact iff_type R w a A f j N M Q h
/-- The native ALL case follows the pinned NEG/EX/NEG normalization. -/
def universal {n m} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N Q : Fin m) : Formula m :=
  allCode R H w a A B C f j N Q
theorem universal_rename {n m l} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N Q : Fin m) (r : Fin m → Fin l) :
    (universal R H w a A B C f j N Q).rename r = universal R H (r w) (r a) (r A) (r B) (r C) (r f) (r j) (r N) (r Q) :=
  allCode_rename R H w a A B C f j N Q r
def existsUniversal {n m} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N : Fin m) : Formula m :=
  existsAll R H w a A B C f j N

theorem universal_total {n m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (R : Source.Formula (n+2)) (H : Source.Formula (n+1))
    (w a A B C f j N : Fin m) (hw : Derives Γ (omega w)) (ha : Derives Γ (.mem a w))
    (hA : Derives Γ (successor A a)) (hB : Derives Γ (successor B A)) (hC : Derives Γ (successor C B))
    (hf : Derives Γ (SyntaxNumeralSyntax.numeral (n+2) f)) (hj : Derives Γ (SyntaxNumeralSyntax.numeral (n+1) j))
    (hn : Derives Γ (formulaCode w N A f)) : Derives Γ (existsUniversal R H w a A B C f j N) :=
  all_stage0 hZ R H w a A B C f j N ⟨hw,ha,hA,hB,hC,hf,hj,hn⟩
theorem universal_type {n m} {Γ : Context m} (R : Source.Formula (n+2)) (H : Source.Formula (n+1)) (w a A B C f j N Q : Fin m)
    (h : Derives Γ (universal R H w a A B C f j N Q)) : Derives Γ (formulaCode w Q a f) := all_type R H w a A B C f j N Q h

end PPAC.Migration.ForcingLogicalCode
