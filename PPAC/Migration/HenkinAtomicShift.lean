import PPAC.Migration.HenkinRelations
import PPAC.Migration.Internal.SyntaxWeakenFreeAtoms

namespace PPAC.Migration.HenkinAtomicShift
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAtoms
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
private def cons {α : Type} {n} (x : α) (xs : Fin n → α) : Fin (n+1) → α := Fin.cases x xs
local infixr:65 " ::: " => cons
private theorem map_cons {α β : Type} (f : α → β) {n} (x : α) (xs : Fin n → α) :
    (fun j => f ((x ::: xs) j)) = (f x ::: (fun j => f (xs j))) := by
  funext j
  exact Fin.cases rfl (fun _ => rfl) j
private theorem map_nil {α β : Type} (f : α → β) : (fun j => f (Fin.elim0 j)) = (Fin.elim0 : Fin 0 → β) :=
  funext (fun j => j.elim0)

def Identity (w a R : (V).Domain) := Source.Formula.Realize (V).mem (w ::: a ::: R ::: Fin.elim0) (SyntaxIdentityMapSyntax.identityCode 0 1 2)

theorem identity_at {m} (v : Fin m → (V).Domain) (w a R : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxIdentityMapSyntax.identityCode w a R) ↔ Identity (M := M) (v w) (v a) (v R) := by
  let r : Fin 3 → Fin m := w ::: a ::: R ::: Fin.elim0
  have e := SyntaxIdentityMapSyntax.identityCode_rename (0 : Fin 3) 1 2 r
  change _ = SyntaxIdentityMapSyntax.identityCode w a R at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Identity,map_cons,map_nil]

def ShiftCode (w b B S : (V).Domain) := Source.Formula.Realize (V).mem (w ::: b ::: B ::: S ::: Fin.elim0) (SyntaxFreeShiftSyntax.shiftCode 0 1 2 3)

theorem shiftcode_at {m} (v : Fin m → (V).Domain) (w b B S : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxFreeShiftSyntax.shiftCode w b B S) ↔ ShiftCode (M := M) (v w) (v b) (v B) (v S) := by
  let r : Fin 4 → Fin m := w ::: b ::: B ::: S ::: Fin.elim0
  have e := SyntaxFreeShiftSyntax.shiftCode_rename (0 : Fin 4) 1 2 3 r
  change _ = SyntaxFreeShiftSyntax.shiftCode w b B S at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,ShiftCode,map_cons,map_nil]

def Encoded (w g a b R : (V).Domain) := Source.Formula.Realize (V).mem (w ::: g ::: a ::: b ::: R ::: Fin.elim0) (SyntaxMapCodeSyntax.encoded 0 1 2 3 4)

theorem encoded_at {m} (v : Fin m → (V).Domain) (w g a b R : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxMapCodeSyntax.encoded w g a b R) ↔ Encoded (M := M) (v w) (v g) (v a) (v b) (v R) := by
  let r : Fin 5 → Fin m := w ::: g ::: a ::: b ::: R ::: Fin.elim0
  have e := SyntaxMapCodeSyntax.encoded_rename (0 : Fin 5) 1 2 3 4 r
  change _ = SyntaxMapCodeSyntax.encoded w g a b R at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Encoded,map_cons,map_nil]

def Renamed (w g h a b c d x y : (V).Domain) := Source.Formula.Realize (V).mem (w ::: g ::: h ::: a ::: b ::: c ::: d ::: x ::: y ::: Fin.elim0) (SyntaxRenameTermSyntax.renamed 0 1 2 3 4 5 6 7 8)

theorem renamed_at {m} (v : Fin m → (V).Domain) (w g h a b c d x y : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxRenameTermSyntax.renamed w g h a b c d x y) ↔ Renamed (M := M) (v w) (v g) (v h) (v a) (v b) (v c) (v d) (v x) (v y) := by
  let r : Fin 9 → Fin m := w ::: g ::: h ::: a ::: b ::: c ::: d ::: x ::: y ::: Fin.elim0
  have e := SyntaxRenameTermSyntax.renamed_rename (0 : Fin 9) 1 2 3 4 5 6 7 8 r
  change _ = SyntaxRenameTermSyntax.renamed w g h a b c d x y at e
  rw [← e,DefinableMinimaChoice.realize_rename]
  simp only [r,Renamed,map_cons,map_nil]

structure Frame (w a b B R S g h : (V).Domain) : Prop where
  idCode : Identity (M := M) w a R
  shiftCode : ShiftCode (M := M) w b B S
  idGraph : Encoded (M := M) w g a a R
  shiftGraph : Encoded (M := M) w h b B S

include hM in
theorem frame {w a b B} (ow : ConstructibleParameters.omegaValue (V).mem w) (aw : (V).mem a w) (bw : (V).mem b w)
    (su : (V).SuccessorOf B b) : ∃ R S g h, Frame (M := M) w a b B R S g h := by
  let v : Fin 4 → (V).Domain := w ::: a ::: b ::: B ::: Fin.elim0
  have out := SourceInterpretation.read v (SyntaxWeakenFreeLogicalInternal.actual_codes_exists (SourceInterpretation.zf hM v) 0 1 2 3
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp aw) (.hyp bw) (.hyp ((HenkinRebase.succ_at hM v 3 2).mpr su)))
  obtain ⟨R,S,hR,hS⟩ := out
  let e := Fin.lastCases (motive := fun _ => (V).Domain) S (Fin.lastCases (motive := fun _ => (V).Domain) R v)
  let w' := (0 : Fin 4).castSucc.castSucc
  let a' := (1 : Fin 4).castSucc.castSucc
  let b' := (2 : Fin 4).castSucc.castSucc
  let B' := (3 : Fin 4).castSucc.castSucc
  let R' := (Fin.last 4).castSucc
  let S' := Fin.last 5
  have idc := (identity_at e w' a' R').mp hR
  have shc := (shiftcode_at e w' b' B' S').mp hS
  obtain ⟨g,hg,_⟩ := hR
  obtain ⟨h,hh,_⟩ := hS
  have eg := (encoded_at (Fin.lastCases (motive := fun _ => (V).Domain) g e) w'.castSucc (Fin.last 6) a'.castSucc a'.castSucc R'.castSucc).mp hg
  have eh := (encoded_at (Fin.lastCases (motive := fun _ => (V).Domain) h e) w'.castSucc (Fin.last 6) b'.castSucc B'.castSucc S'.castSucc).mp hh
  exact ⟨R,S,g,h,idc,shc,eg,eh⟩

attribute [local irreducible] SyntaxVariableSyntax.code SyntaxRenameTermSyntax.renamed
  SyntaxFreeShiftSyntax.shiftCode SyntaxIdentityMapSyntax.identityCode SyntaxWeakenFreeSyntax.weakened

include hM
theorem rename_bound {w a b B R S g h k x} (f : Frame (M := M) w a b B R S g h)
    (ka : (V).mem k a) (vx : VariableCode (M := M) true w k x) :
    Renamed (M := M) w g h a b a B x x := by
  let v : Fin 10 → (V).Domain := w ::: a ::: b ::: B ::: R ::: S ::: g ::: h ::: k ::: x ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have eg : Source.Derives Γ (SyntaxMapCodeSyntax.encoded 0 6 1 1 4) := .hyp ((encoded_at v 0 6 1 1 4).mpr f.idGraph)
  have eh : Source.Derives Γ (SyntaxMapCodeSyntax.encoded 0 7 2 3 5) := .hyp ((encoded_at v 0 7 2 3 5).mpr f.shiftGraph)
  have diag := SyntaxIdentityCode.at_graph (SourceInterpretation.zf hM v) 0 1 4 6
    (.hyp ((identity_at v 0 1 4).mpr f.idCode)) eg
  have inside : Source.Derives Γ (.mem 8 1) := .hyp (by
    change (V).mem (v 8) (v 1)
    exact ka)
  have edge := SyntaxIdentityUnique.diagonal_edge 0 1 6 8 (.conjR eg) diag inside
  have varCode : Source.Derives Γ (SyntaxVariableSyntax.code true 0 8 9) := .hyp ((variable_at v true 0 8 9).mpr vx)
  have branch := SyntaxRenameTermSyntax.intro_branch true 0 6 1 9 9 8 8 inside edge varCode varCode
  exact (renamed_at v 0 6 7 1 2 1 3 9 9).mp (SourceInterpretation.read v
    (SyntaxRenameTermSyntax.intro_renamed true 0 6 7 1 2 1 3 9 9 (.conjI (.conjR eg) (.conjR eh)) branch))

theorem rename_name {w a b B R S g h r x X} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (rw' : (V).mem r w) (bw : (V).mem b w) (su : (V).SuccessorOf B b)
    (f : Frame (M := M) w a b B R S g h) (xv : NameTerm (M := M) w r b x) (Xv : NameTerm (M := M) w r B X) :
    Renamed (M := M) w g h a b a B x X := by
  obtain ⟨k,idx,vx⟩ := xv
  obtain ⟨K,idx',vx'⟩ := Xv
  have hw := ForcingSeparationTrace.source_omega hM (fun _ : Fin 1 => w) 0 ow
  obtain ⟨K',sk,kw⟩ := hw.1.2 k idx.1
  obtain rfl := HenkinIndex.unique hM ow rw' idx' (HenkinIndex.next hM ow rw' bw kw su sk idx)
  let v : Fin 12 → (V).Domain := w ::: a ::: b ::: B ::: R ::: S ::: g ::: h ::: k ::: K ::: x ::: X ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have eg : Source.Derives Γ (SyntaxMapCodeSyntax.encoded 0 6 1 1 4) := .hyp ((encoded_at v 0 6 1 1 4).mpr f.idGraph)
  have eh : Source.Derives Γ (SyntaxMapCodeSyntax.encoded 0 7 2 3 5) := .hyp ((encoded_at v 0 7 2 3 5).mpr f.shiftGraph)
  have kb : Source.Derives Γ (.mem 8 2) := .hyp (HenkinIndex.bound hM ow rw' idx)
  have edge := Source.Derives.impE (.conjR (SyntaxFreeShiftFiber.coded_edges zf 0 2 3 5 7 8 9
    (.hyp ((shiftcode_at v 0 2 3 5).mpr f.shiftCode)) eh)) (.conjI kb (.hyp ((HenkinRebase.succ_at hM v 9 8).mpr sk)))
  have branch := SyntaxRenameTermSyntax.intro_branch false 0 7 2 10 11 8 9 kb edge
    (.hyp ((var_at v 0 8 10).mpr vx)) (.hyp ((var_at v 0 9 11).mpr vx'))
  exact (renamed_at v 0 6 7 1 2 1 3 10 11).mp (SourceInterpretation.read v
    (SyntaxRenameTermSyntax.intro_renamed false 0 6 7 1 2 1 3 10 11 (.conjI (.conjR eg) (.conjR eh)) branch))

theorem atomic_shift {member : Bool} {w a b B R S g h x y X Y p q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (f : Frame (M := M) w a b B R S g h) (rx : Renamed (M := M) w g h a b a B x X)
    (ry : Renamed (M := M) w g h a b a B y Y) (hp : HenkinRelations.Atom (M := M) member w x y p)
    (hq : HenkinRelations.Atom (M := M) member w X Y q) : HenkinRebase.Shift (M := M) w a b p B q := by
  let v : Fin 14 → (V).Domain := w ::: a ::: b ::: B ::: R ::: S ::: g ::: h ::: x ::: y ::: X ::: Y ::: p ::: q ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have ow' : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have idc : Source.Derives Γ (SyntaxIdentityMapSyntax.identityCode 0 1 4) := .hyp ((identity_at v 0 1 4).mpr f.idCode)
  have shc : Source.Derives Γ (SyntaxFreeShiftSyntax.shiftCode 0 2 3 5) := .hyp ((shiftcode_at v 0 2 3 5).mpr f.shiftCode)
  have eg : Source.Derives Γ (SyntaxMapCodeSyntax.encoded 0 6 1 1 4) := .hyp ((encoded_at v 0 6 1 1 4).mpr f.idGraph)
  have eh : Source.Derives Γ (SyntaxMapCodeSyntax.encoded 0 7 2 3 5) := .hyp ((encoded_at v 0 7 2 3 5).mpr f.shiftGraph)
  have operands : Source.Derives Γ (SyntaxRenameKnownFieldsSyntax.equalOperands 0 6 7 1 2 1 3 8 9 10 11) :=
    .conjI (.hyp ((renamed_at v 0 6 7 1 2 1 3 8 10).mpr rx)) (.hyp ((renamed_at v 0 6 7 1 2 1 3 9 11).mpr ry))
  cases member with
  | false =>
    have e := SyntaxWeakenFreeAtoms.equality_iff zf 0 1 2 3 12 13 4 5 6 7 8 9 10 11 ow' idc shc eg eh
      (.hyp ((equality_at v 0 8 9 12).mpr hp)) (.hyp ((equality_at v 0 10 11 13).mpr hq))
    exact (HenkinRebase.shift_at v 0 1 2 12 3 13).mp (SourceInterpretation.read v (.impE (.conjR e) operands))
  | true =>
    obtain ⟨sym,hs,hm⟩ := hp
    obtain ⟨sym',hs',hm'⟩ := hq
    let e : Fin 16 → (V).Domain := sym' ::: sym ::: v
    let Θ := SourceInterpretation.valuation (V).mem e
    have lift {p : Source.Formula 14} (hp : Source.Derives Γ p) : Source.Derives Θ (p.rename (fun i => i.succ.succ)) :=
      .hyp ((DefinableMinimaChoice.realize_rename _ _ _ _).mpr (SourceInterpretation.read v hp))
    let up := fun i : Fin 14 => i.succ.succ
    have zfe := SourceInterpretation.zf hM e
    have omega := SyntaxRenameQuerySyntax.of_eq (OmegaSyntax.omega_rename _ up) (lift ow')
    have z₁ : Source.Derives Θ (SyntaxAtomSyntax.zeroScalar 2 1) := .hyp ((symbol_at e 2 1).mpr hs)
    have z₂ : Source.Derives Θ (SyntaxAtomSyntax.zeroScalar 2 0) := .hyp ((symbol_at e 2 0).mpr hs')
    have same := SyntaxConstructors.unique zfe 0 0 2 Fin.elim0 1 0 omega z₁ z₂
    have law := SyntaxWeakenFreeAtoms.membership_iff zfe 2 3 4 5 14 15 6 7 8 9 1 0 10 11 12 13 omega
      (SyntaxRenameQuerySyntax.of_eq (SyntaxIdentityMapSyntax.identityCode_rename _ _ _ up) (lift idc))
      (SyntaxRenameQuerySyntax.of_eq (SyntaxFreeShiftSyntax.shiftCode_rename _ _ _ _ up) (lift shc))
      (SyntaxRenameQuerySyntax.of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ up) (lift eg))
      (SyntaxRenameQuerySyntax.of_eq (SyntaxMapCodeSyntax.encoded_rename _ _ _ _ _ up) (lift eh))
      (.hyp ((member_at e 2 1 10 11 14).mpr hm)) (.hyp ((member_at e 2 0 12 13 15).mpr hm'))
    exact (HenkinRebase.shift_at e 2 3 4 14 5 15).mp (SourceInterpretation.read e (.impE (.conjR law)
      (.conjI z₁ (.conjI same (SyntaxRenameQuerySyntax.of_eq (SyntaxRenameKnownFieldsSyntax.equalOperands_rename _ _ _ _ _ _ _ _ _ _ _ up) (lift operands))))))
end PPAC.Migration.HenkinAtomicShift
