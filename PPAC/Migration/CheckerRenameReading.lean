import PPAC.Migration.CheckerRenameInduction
import PPAC.Migration.Internal.SyntaxRenameActualGraphs

namespace PPAC.Migration.CheckerRenameReading
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAtomicShift CheckerProgram CheckerRenameInduction CheckerRenameAssignment
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
attribute [local irreducible] NaturalRecursionSyntax.matrix CheckerBinary.reads SyntaxRenameJudgmentSyntax.renamed
  SyntaxMapLiftSyntax.codedLift SyntaxMapCodeSyntax.encoded FormulaCodeSyntax.formulaCode SyntaxLogicalSyntax.singleCode SyntaxLogicalSyntax.binaryCode
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local infixr:65 " ::: " => HenkinAtoms.cons

private def LiftCode (w a b R da db L : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: a ::: b ::: R ::: da ::: db ::: L ::: Fin.elim0) (SyntaxMapLiftSyntax.codedLift 0 1 2 3 4 5 6)

private theorem lift_code_at {m} (v : Fin m → (V).Domain) (w a b R da db L : Fin m) :
    Source.Formula.Realize (V).mem v (SyntaxMapLiftSyntax.codedLift w a b R da db L) ↔
      LiftCode (M := M) (v w) (v a) (v b) (v R) (v da) (v db) (v L) := by
  let r : Fin 7 → Fin m := w ::: a ::: b ::: R ::: da ::: db ::: L ::: Fin.elim0
  have eq := SyntaxMapLiftSyntax.codedLift_rename (0 : Fin 7) 1 2 3 4 5 6 r
  change _ = SyntaxMapLiftSyntax.codedLift w a b R da db L at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,LiftCode,map_cons,map_nil]

private theorem binder_view {m} (v : Fin m → (V).Domain) (all_ : Bool) (w R S a z b n q : Fin m)
    (row : Source.Formula.Realize (V).mem v
      (SyntaxRenameRecursiveSyntax.single (SyntaxLogicalSyntax.quantifierTag all_) true w R S a z b z n q)) :
    ∃ x y, HenkinExistential.Quantified (M := M) all_ (v w) x (v n) ∧ (V).mem x (v n) ∧
      HenkinExistential.Quantified (M := M) all_ (v w) y (v q) ∧ ∃ da db L,
        LiftCode (M := M) (v w) (v a) (v b) (v R) da db L ∧ Rename (M := M) (v w) L (v S) da (v z) db x y := by
  let r := @HornBinderSyntax.old m 2
  let ix := @HornBinderSyntax.slot m 2
  obtain ⟨e,h1,node⟩ := CheckerAtomReading.unpack 2 row
  have keep (i : Fin m) : e (r i) = v i := h1 i
  have lhs := (HenkinExistential.quantified_at e all_ (r w) (ix 0) (r n)).mp node.1
  have smaller : (V).mem (e (ix 0)) (e (r n)) := node.2.1
  have rhs := (HenkinExistential.quantified_at e all_ (r w) (ix 1) (r q)).mp node.2.2.1
  let s := @HornBinderSyntax.old (m+2) 3
  let j := @HornBinderSyntax.slot (m+2) 3
  obtain ⟨f,h2,data⟩ := CheckerAtomReading.unpack 3 node.2.2.2
  have saved (i : Fin (m+2)) : f (s i) = e i := h2 i
  have lift := (lift_code_at f (s (r w)) (s (r a)) (s (r b)) (s (r R)) (j 0) (j 1) (j 2)).mp data.1
  have child := (rename_at f (s (r w)) (j 2) (s (r S)) (j 0) (s (r z)) (j 1) (s (ix 0)) (s (ix 1))).mp data.2
  simp only [keep] at lhs smaller rhs
  simp only [saved,keep] at lift child
  exact ⟨_,_,lhs,smaller,rhs,_,_,_,lift,child⟩

private theorem binder {w z c Q B A n q a b r s R S t u}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ k, ¬ (V).mem k z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q)
    (sub : ∀ {x}, (V).mem x n → Agrees hM w z c A x)
    (er : Encoded (M := M) w r a b R) (es : Encoded (M := M) w s z z S)
    (ty : HenkinRebase.Typed (M := M) w a z n) (out : HenkinRebase.Typed (M := M) w b z q)
    (align : Aligned hM w a b r t u) (ht : (V).mem t A) (hu : (V).mem u A)
    (all_ : Bool) (row : Source.Formula.Realize (V).mem (w ::: R ::: S ::: r ::: s ::: a ::: z ::: b ::: n ::: q ::: Fin.elim0)
      (SyntaxRenameRecursiveSyntax.single (SyntaxLogicalSyntax.quantifierTag all_) true 0 1 2 5 6 7 6 8 9)) :
    Read (M := M) true w z a z n c t ↔ Read (M := M) true w z b z q c u := by
  let v : Fin 10 → (V).Domain := w ::: R ::: S ::: r ::: s ::: a ::: z ::: b ::: n ::: q ::: Fin.elim0
  let zfm := ModelTransfer.project_models_iff.mp hM
  have fn := (space t).mp ht
  have un := (space u).mp hu
  obtain ⟨x,y,pa,xn,pb,da,db,L,code,child⟩ := binder_view v all_ 0 1 2 5 6 7 8 9 row
  let k : Fin 8 → (V).Domain := w ::: r ::: a ::: b ::: R ::: da ::: db ::: L ::: Fin.elim0
  obtain ⟨G,advanced,new⟩ := SourceInterpretation.read k (SyntaxMapLift.at_source (SourceInterpretation.zf hM k) 0 1 2 3 4 5 6 7
    (.hyp ((encoded_at k 0 1 2 3 4).mpr er)) (.hyp ((lift_code_at k 0 2 3 4 5 6 7).mpr code)))
  let f : Fin 9 → (V).Domain := Fin.lastCases G k
  have sa := (HenkinRebase.succ_at hM f 5 2).mp advanced.2.1
  have sb := (HenkinRebase.succ_at hM f 6 3).mp advanced.2.2.1
  have aw : (V).mem a w := advanced.1.1.1
  have bw : (V).mem b w := advanced.1.1.2
  have point {Y T U} (yQ : (V).mem Y Q) (l : SetTheory.Internal.Senv_update_d I t a Y T)
      (d : SetTheory.Internal.Senv_update_d I u b Y U) :
      Read (M := M) true w z da z x c T ↔ Read (M := M) true w z db z y c U := by
    exact sub xn da db G s L S y T U ((encoded_at f 0 8 5 6 7).mp new) es
      child (lifted hM f 0 1 2 3 5 6 8 ow ez advanced align l d)
      ((space T).mpr (l.function_l I fn aw yQ)) ((space U).mpr (d.function_l I un bw yQ))
  cases all_ with
  | true =>
    refine (CheckerQuotient.universal_reading hM ow ez ty sa pa mdl fn).trans (Iff.trans ?_ (CheckerQuotient.universal_reading hM ow ez out sb pb mdl un).symm)
    constructor
    · intro all Y U yQ d
      obtain ⟨T,l,_⟩ := SetTheory.Internal.senv_update_exists_l I zfm fn aw yQ
      exact (point yQ l d).mp (all Y T yQ l)
    · intro all Y T yQ l
      obtain ⟨U,d,_⟩ := SetTheory.Internal.senv_update_exists_l I zfm un bw yQ
      exact (point yQ l d).mpr (all Y U yQ d)
  | false =>
    refine (CheckerQuotient.exists_reading hM ow ez ty sa pa mdl fn).trans (Iff.trans ?_ (CheckerQuotient.exists_reading hM ow ez out sb pb mdl un).symm)
    constructor
    · rintro ⟨Y,T,yQ,l,yes⟩
      obtain ⟨U,d,_⟩ := SetTheory.Internal.senv_update_exists_l I zfm un bw yQ
      exact ⟨Y,U,yQ,d,(point yQ l d).mp yes⟩
    · rintro ⟨Y,U,yQ,d,yes⟩
      obtain ⟨T,l,_⟩ := SetTheory.Internal.senv_update_exists_l I zfm fn aw yQ
      exact ⟨Y,T,yQ,l,(point yQ l d).mpr yes⟩

private theorem membership {m} (v : Fin m → (V).Domain) (w g s a z b n q : Fin m) {Q B c t u}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ k, ¬ (V).mem k (v z))
    (row : Source.Formula.Realize (V).mem v (SyntaxRenameAtomSyntax.membership w g s a z b z n q))
    (align : Aligned hM (v w) (v a) (v b) (v g) t u)
    (ty : HenkinRebase.Typed (M := M) (v w) (v a) (v z) (v n)) (out : HenkinRebase.Typed (M := M) (v w) (v b) (v z) (v q))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q) (un : (V).IsSetFunctionFromTo I u (v w) Q) :
    Read (M := M) true (v w) (v z) (v a) (v z) (v n) c t ↔ Read (M := M) true (v w) (v z) (v b) (v z) (v q) c u := by
  let r := @HornBinderSyntax.old m 5
  let j := @HornBinderSyntax.slot m 5
  obtain ⟨e,h,data⟩ := CheckerAtomReading.unpack 5 row
  have keep (i : Fin m) : e (r i) = v i := h i
  have val := CheckerRenameAtom.atom hM e (r w) (r g) (r s) (r a) (r z) (r b) (j 1) (j 2) (j 3) (j 4) (r n) (r q) false
    (by simpa only [keep] using ow) (by simpa only [keep] using ez)
    ⟨_,(member_at e (r w) (j 0) (j 1) (j 2) (r n)).mp data.2.1⟩ ⟨_,(member_at e (r w) (j 0) (j 3) (j 4) (r q)).mp data.2.2.1⟩ data.2.2.2.1 data.2.2.2.2
    (by simpa only [keep] using align) (by simpa only [keep] using ty) (by simpa only [keep] using out) mdl
    (by simpa only [keep] using fn) (by simpa only [keep] using un)
  simpa only [keep] using val

private theorem equality {m} (v : Fin m → (V).Domain) (w g s a z b n q : Fin m) {Q B c t u}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ k, ¬ (V).mem k (v z))
    (row : Source.Formula.Realize (V).mem v (SyntaxRenameAtomSyntax.equality w g s a z b z n q))
    (align : Aligned hM (v w) (v a) (v b) (v g) t u)
    (ty : HenkinRebase.Typed (M := M) (v w) (v a) (v z) (v n)) (out : HenkinRebase.Typed (M := M) (v w) (v b) (v z) (v q))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (fn : (V).IsSetFunctionFromTo I t (v w) Q) (un : (V).IsSetFunctionFromTo I u (v w) Q) :
    Read (M := M) true (v w) (v z) (v a) (v z) (v n) c t ↔ Read (M := M) true (v w) (v z) (v b) (v z) (v q) c u := by
  let r := @HornBinderSyntax.old m 4
  let j := @HornBinderSyntax.slot m 4
  obtain ⟨e,h,data⟩ := CheckerAtomReading.unpack 4 row
  have keep (i : Fin m) : e (r i) = v i := h i
  have val := CheckerRenameAtom.atom hM e (r w) (r g) (r s) (r a) (r z) (r b) (j 0) (j 1) (j 2) (j 3) (r n) (r q) true
    (by simpa only [keep] using ow) (by simpa only [keep] using ez)
    ((equality_at e (r w) (j 0) (j 1) (r n)).mp data.1) ((equality_at e (r w) (j 2) (j 3) (r q)).mp data.2.1) data.2.2.1 data.2.2.2
    (by simpa only [keep] using align) (by simpa only [keep] using ty) (by simpa only [keep] using out) mdl
    (by simpa only [keep] using fn) (by simpa only [keep] using un)
  simpa only [keep] using val

/-- The native rename judgment preserves the registered quotient reading for
every internally coded formula, on the actual decodings of its columns. -/
theorem preserves {w z c Q B A} (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ k, ¬ (V).mem k z)
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A w Q) :
    ∀ n, (V).mem n w → Agrees hM w z c A n := by
  apply CheckerRenameInduction.induction hM
  intro n nw earlier a b r s R S q t u er es ren align ht hu
  let v : Fin 10 → (V).Domain := w ::: R ::: S ::: r ::: s ::: a ::: z ::: b ::: n ::: q ::: Fin.elim0
  let zf := SourceInterpretation.zf hM v
  let Γ := SourceInterpretation.valuation (V).mem v
  let zfm := ModelTransfer.project_models_iff.mp hM
  have hw : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have rr : Source.Derives Γ (SyntaxRenameJudgmentSyntax.renamed 0 1 2 5 6 7 6 8 9) := .hyp ((rename_at v 0 1 2 5 6 7 8 9).mpr ren)
  have ty := (HenkinRebase.typed_at v 0 5 6 8).mp (SourceInterpretation.read v (SyntaxRenameRecursive.source_type zf 0 1 2 5 6 7 6 8 9 hw rr))
  have out := (HenkinRebase.typed_at v 0 7 6 9).mp (SourceInterpretation.read v (SyntaxRenameJudgment.target_type 0 1 2 5 6 7 6 8 9 rr))
  have rows := SourceInterpretation.read v (SyntaxRenameActualGraphs.cases_of_renamed zf 0 1 2 3 4 5 6 7 6 8 9 hw
    (.hyp ((encoded_at v 0 3 5 7 1).mpr er)) (.hyp ((encoded_at v 0 4 6 6 2).mpr es)) rr)
  have ordinal := (ForcingSeparationTrace.source_omega hM v 0 ((ConstructibleParameters.omega_at _ v 0).mpr ow)).isOrdinal zfm
  have sub {x} (xn : (V).mem x n) := earlier x (ordinal.transitive n nw x xn) xn
  have fn := (space t).mp ht
  have un := (space u).mp hu
  let Goal := Read (M := M) true w z a z n c t ↔ Read (M := M) true w z b z q c u
  have constant (bit : Bool) (row : Source.Formula.Realize (V).mem v (SyntaxRenameAtomSyntax.nullary bit 0 5 6 7 6 8 9)) : Goal := by
    have quote (j : Fin 10) (hd : Source.Formula.Realize (V).mem v (SyntaxNodeSyntax.constructor 0 (SyntaxAtomSyntax.nullaryTag bit) 0 Fin.elim0 j)) :
        HenkinAxioms.Quoted (M := M) (CheckerForcingConnectives.constant bit) w (v j) := by
      apply (HenkinAxioms.quote_at v (CheckerForcingConnectives.constant bit) 0 j).mp
      cases bit with
      | true => exact SourceInterpretation.read v (OriginalQuotationNodeFields.tree_of_constructor 1 [] 0 j Fin.elim0 (.eqRefl 0) (.hyp hd))
      | false => exact SourceInterpretation.read v (OriginalQuotationNodeFields.tree_of_constructor 0 [] 0 j Fin.elim0 (.eqRefl 0) (.hyp hd))
    exact (CheckerSeparation.constant_reading hM bit ow ez ty (quote 8 row.1.2) mdl fn).trans
      (CheckerSeparation.constant_reading hM bit ow ez out (quote 9 row.2.2) mdl un).symm
  have binary (k : Fin 4) (row : Source.Formula.Realize (V).mem v (SyntaxRenameRecursiveSyntax.binary k 0 1 2 5 6 7 6 8 9)) : Goal := by
    obtain ⟨x,y,X,Y,hd,xn,yn,hd',rx,ry⟩ := row
    let e : Fin 14 → (V).Domain := Fin.lastCases Y (Fin.lastCases X (Fin.lastCases y (Fin.lastCases x v)))
    have left := sub xn a b r s R S X t u er es ((rename_at e 0 1 2 5 6 7 10 12).mp rx) align ht hu
    have right := sub yn a b r s R S Y t u er es ((rename_at e 0 1 2 5 6 7 11 13).mp ry) align ht hu
    exact (CheckerQuotient.binary_reading hM k ow ez ty ((HenkinBinary.head_at e k 0 10 11 8).mp hd) mdl fn).trans
      ((ForcingSeparationTrace.binary_truth_congr k left right).trans
        (CheckerQuotient.binary_reading hM k ow ez out ((HenkinBinary.head_at e k 0 12 13 9).mp hd') mdl un).symm)
  rcases rows with (h | h) | h | h | h | h | h | h | h | h | h
  · exact constant false h
  · exact constant true h
  · exact membership hM v 0 3 4 5 6 7 8 9 ow ez h align ty out mdl fn un
  · exact equality hM v 0 3 4 5 6 7 8 9 ow ez h align ty out mdl fn un
  · obtain ⟨x,y,hn,xn,hq,body⟩ := h
    let e : Fin 12 → (V).Domain := Fin.lastCases y (Fin.lastCases x v)
    have eq := sub xn a b r s R S y t u er es ((rename_at e 0 1 2 5 6 7 10 11).mp body) align ht hu
    exact (CheckerQuotient.negation_reading hM ow ez ty ((CheckerSeparation.negation_at e 0 10 8).mp hn) mdl fn).trans
      ((not_congr eq).trans (CheckerQuotient.negation_reading hM ow ez out ((CheckerSeparation.negation_at e 0 11 9).mp hq) mdl un).symm)
  · exact binary 0 h
  · exact binary 1 h
  · exact binary 2 h
  · exact binary 3 h
  · exact binder hM ow ez mdl space sub er es ty out align ht hu true h
  · exact binder hM ow ez mdl space sub er es ty out align ht hu false h

end PPAC.Migration.CheckerRenameReading
