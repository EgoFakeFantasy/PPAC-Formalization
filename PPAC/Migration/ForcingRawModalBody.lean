import PPAC.Migration.ForcingRawGuardOpening
import PPAC.Migration.ForcingRawNegTail
import PPAC.Migration.ForcingOldParentInstance
import PPAC.Migration.ForcingConjunctionMono

/-! The two outer implications of the original negative and existential
compilers, queried in the actual fresh table of the opened parent. -/
namespace PPAC.Migration.ForcingRawModalBody
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxLogicalSyntax (singleCode singleCode_rename binaryCode binaryCode_rename)
open SyntaxMixedFormulaJudgmentSyntax (substituted substituted_rename)
set_option maxRecDepth 32768
attribute [local irreducible] NaturalRecursionSyntax.matrix

/-- Target witnesses are the member guard, inner implication, order guard
and tail. Both target constructors and all three raw queries are retained. -/
def nestedData {m} (kind : Fin 4) (w D S a f z T M O L I Y : Fin m) (v : Fin 4 → Fin m) : Formula m :=
  (ForcingFormulaDiagram.binaryData kind w D S a f z T M I Y (v 1) (v 0)).conj
    (ForcingFormulaDiagram.binaryData kind w D S a f z T O L (v 0) (v 2) (v 3))

derive_rename nestedData {m l} (kind : Fin 4) (w D S a f z T M O L I Y : Fin m) (v : Fin 4 → Fin m) (rho : Fin m → Fin l) by
  simp only [nestedData, Formula.rename, ForcingFormulaDiagram.binaryData_rename]

def nestedOutputs {m} (kind : Fin 4) (w D S a f z T M O L I Y : Fin m) : Formula m :=
  existsMany 4 (nestedData kind (old 4 w) (old 4 D) (old 4 S) (old 4 a) (old 4 f) (old 4 z) (old 4 T)
    (old 4 M) (old 4 O) (old 4 L) (old 4 I) (old 4 Y) (slot 4))

derive_rename nestedOutputs {m l} (kind : Fin 4) (w D S a f z T M O L I Y : Fin m) (rho : Fin m → Fin l) by
  simp only [nestedOutputs, existsMany_rename, nestedData_rename, lift_old, lift_slot]

private def four {m} (a b c d : Fin m) : Fin 4 → Fin m :=
  Fin.cases a (Fin.cases b (SyntaxAtomSyntax.two c d))

theorem nested_from_query {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma) (kind : Fin 4)
    (w D S a f z T M O L I X Y : Fin m) (hw : Derives Gamma (omega w))
    (houter : Derives Gamma (binaryCode kind w M I X))
    (hinner : Derives Gamma (binaryCode kind w O L I))
    (hq : Derives Gamma (substituted w D S a f z T X Y)) :
    Derives Gamma (nestedOutputs kind w D S a f z T M O L I Y) := by
  let E := ForcingFormulaDiagram.binaryBody kind w D S a f z T M I Y
  let Delta := Context.add E (raisedContext 2 Gamma)
  apply HornBinderRules.eliminate_many 2 E _
    (ForcingFormulaDiagram.binary_output hZ kind w D S a f z T X M I Y hw houter hq)
  have he : Derives Delta E := .hyp (Or.inl rfl)
  move_facts (HornBinderRules.under_body 2 · E) with [hw => hw2, hinner => hinner2 : binaryCode_rename]
  let F := ForcingFormulaDiagram.binaryBody kind (old 2 w) (old 2 D) (old 2 S)
    (old 2 a) (old 2 f) (old 2 z) (old 2 T) (old 2 O) (old 2 L) (slot 2 1)
  let Xi := Context.add F (raisedContext 2 Delta)
  apply HornBinderRules.eliminate_many 2 F _
    (ForcingFormulaDiagram.binary_output (HornBinderRules.zf_body 2 hZ E) kind
      (old 2 w) (old 2 D) (old 2 S) (old 2 a) (old 2 f) (old 2 z) (old 2 T)
      (old 2 I) (old 2 O) (old 2 L) (slot 2 1) hw2 hinner2 (.conjR (.conjR he)))
  have hf : Derives Xi F := .hyp (Or.inl rfl)
  have he4 := of_eq (ForcingFormulaDiagram.binaryData_rename kind (old 2 w) (old 2 D) (old 2 S)
    (old 2 a) (old 2 f) (old 2 z) (old 2 T) (old 2 M) (old 2 I) (old 2 Y)
    (slot 2 0) (slot 2 1) (old 2)) (HornBinderRules.under_body 2 he F)
  have out : Derives Xi (nestedOutputs kind (old 2 (old 2 w)) (old 2 (old 2 D)) (old 2 (old 2 S))
      (old 2 (old 2 a)) (old 2 (old 2 f)) (old 2 (old 2 z)) (old 2 (old 2 T))
      (old 2 (old 2 M)) (old 2 (old 2 O)) (old 2 (old 2 L)) (old 2 (old 2 I)) (old 2 (old 2 Y))) := by
    apply HornBinderRules.intro_many 4 _ (four (old 2 (slot 2 1)) (old 2 (slot 2 0)) (slot 2 0) (slot 2 1))
    exact of_eq (by simp only [nestedData_rename, assign_old, assign_slot]; rfl) (.conjI he4 hf)
  exact of_eq (by simp only [nestedOutputs_rename]) out

def data {m} (w D S a f z T M O L I Y : Fin m) (v : Fin 4 → Fin m) : Formula m :=
  nestedData 2 w D S a f z T M O L I Y v

theorem data_rename {m l} (w D S a f z T M O L I Y : Fin m) (v : Fin 4 → Fin m) (rho : Fin m → Fin l) :
    (data w D S a f z T M O L I Y v).rename rho =
      data (rho w) (rho D) (rho S) (rho a) (rho f) (rho z) (rho T)
        (rho M) (rho O) (rho L) (rho I) (rho Y) (fun i => rho (v i)) :=
  nestedData_rename 2 w D S a f z T M O L I Y v rho

def outputs {m} (w D S a f z T M O L I Y : Fin m) : Formula m :=
  nestedOutputs 2 w D S a f z T M O L I Y

theorem from_query {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (w D S a f z T M O L I X Y : Fin m) (hw : Derives Gamma (omega w))
    (houter : Derives Gamma (binaryCode 2 w M I X))
    (hinner : Derives Gamma (binaryCode 2 w O L I))
    (hq : Derives Gamma (substituted w D S a f z T X Y)) :
    Derives Gamma (outputs w D S a f z T M O L I Y) :=
  nested_from_query hZ 2 w D S a f z T M O L I X Y hw houter hinner hq

/-- Source constructor fields read from either literal compiler shell. -/
def shell {m} (w n M O L I X : Fin m) : Formula m :=
  (singleCode 9 w X n).conj ((binaryCode 2 w M I X).conj (binaryCode 2 w O L I))

private theorem at_opened {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (w z a f alpha b A B t R S n x Parent M O L I X : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (hp : Derives Gamma (ForcingFreshParentOpening.data w z a f alpha b A B t R S n x Parent v u))
    (hs : Derives Gamma (shell w n M O L I X)) :
    Derives Gamma (outputs w (u 7) (v 9) alpha f z B M O L I (u 8)) := by
  have src := Derives.conjL hp
  have hw := Derives.conjL src
  have all := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR src)))))))
  have raw := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR hp))))))))
  have eq := SyntaxLogicalFields.single_fields hZ 9 w x X n hw all (.conjL hs)
  have hq := SyntaxMixedFormulaJudgmentSubst.subst_n w (u 7) (v 9) alpha f z B x (u 8) X eq raw
  exact from_query hZ w (u 7) (v 9) alpha f z B M O L I X (u 8) hw (.conjL (.conjR hs)) (.conjR (.conjR hs)) hq

def guardData {k m} (Reln : Source.Formula (k+2)) (w D S a f z T P head M O L I Y : Fin m)
    (v : Fin 4 → Fin m) : Formula m :=
  (data w D S a f z T M O L I Y v).conj
    ((ForcingGuardOpening.result false Reln w z f T P S a head M (v 1)).conj
      (ForcingGuardOpening.result true Reln w z f T P S a head O (v 2)))

derive_rename guardData {k m l} (Reln : Source.Formula (k+2)) (w D S a f z T P head M O L I Y : Fin m) (v : Fin 4 → Fin m) (rho : Fin m → Fin l) by
  simp only [guardData, Formula.rename, data_rename, ForcingGuardOpening.result_rename]

def guarded {k m} (Reln : Source.Formula (k+2)) (w D S a f z T P head M O L I Y : Fin m) : Formula m :=
  existsMany 4 (guardData Reln (old 4 w) (old 4 D) (old 4 S) (old 4 a) (old 4 f) (old 4 z) (old 4 T)
    (old 4 P) (old 4 head) (old 4 M) (old 4 O) (old 4 L) (old 4 I) (old 4 Y) (slot 4))

derive_rename guarded {k m l} (Reln : Source.Formula (k+2)) (w D S a f z T P head M O L I Y : Fin m) (rho : Fin m → Fin l) by
  simp only [guarded, existsMany_rename, guardData_rename, lift_old, lift_slot]

theorem from_shell {k m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma) (Reln : Source.Formula (k+2))
    (w z a f alpha b A B t R S n x Parent own head M O L I X : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (hp : Derives Gamma (ForcingFreshParentOpening.data w z a f alpha b A B t R S n x Parent v u))
    (hs : Derives Gamma (shell w n M O L I X))
    (hh : Derives Gamma (SyntaxMixedImageHead.head w alpha f own head))
    (hm : Derives Gamma (ForcingGuardCode.compiled false Reln w alpha f head M))
    (ho : Derives Gamma (ForcingGuardCode.compiled true Reln w alpha f head O)) :
    Derives Gamma (guarded Reln w (u 7) (v 9) alpha f z B t head M O L I (u 8)) := by
  let F := data (old 4 w) (old 4 (u 7)) (old 4 (v 9)) (old 4 alpha) (old 4 f) (old 4 z) (old 4 B)
    (old 4 M) (old 4 O) (old 4 L) (old 4 I) (old 4 (u 8)) (slot 4)
  let Delta := Context.add F (raisedContext 4 Gamma)
  apply HornBinderRules.eliminate_many 4 F _
    (at_opened hZ w z a f alpha b A B t R S n x Parent M O L I X v u hp hs)
  have hF : Derives Delta F := .hyp (Or.inl rfl)
  have hZ4 := HornBinderRules.zf_body 4 hZ F
  move_facts (HornBinderRules.under_body 4 · F) with [hp => hp4 : ForcingFreshParentOpening.data_rename,
    hh => hh4 : SyntaxMixedImageHead.head_rename, hm => hm4 : ForcingGuardCode.compiled_rename,
    ho => ho4 : ForcingGuardCode.compiled_rename]
  have gM := ForcingRawGuardOpening.from_opened hZ4 false Reln
    (old 4 w) (old 4 z) (old 4 a) (old 4 f) (old 4 alpha) (old 4 b) (old 4 A) (old 4 B)
    (old 4 t) (old 4 R) (old 4 S) (old 4 n) (old 4 x) (old 4 Parent) (old 4 own) (old 4 head)
    (old 4 M) (slot 4 1) (fun i => old 4 (v i)) (fun i => old 4 (u i))
    (.conjI hp4 (.conjI hh4 (.conjI hm4 (.conjL (.conjR (.conjL hF))))))
  have gO := ForcingRawGuardOpening.from_opened hZ4 true Reln
    (old 4 w) (old 4 z) (old 4 a) (old 4 f) (old 4 alpha) (old 4 b) (old 4 A) (old 4 B)
    (old 4 t) (old 4 R) (old 4 S) (old 4 n) (old 4 x) (old 4 Parent) (old 4 own) (old 4 head)
    (old 4 O) (slot 4 2) (fun i => old 4 (v i)) (fun i => old 4 (u i))
    (.conjI hp4 (.conjI hh4 (.conjI ho4 (.conjL (.conjR (.conjR hF))))))
  have out : Derives Delta (guarded Reln (old 4 w) (old 4 (u 7)) (old 4 (v 9)) (old 4 alpha)
      (old 4 f) (old 4 z) (old 4 B) (old 4 t) (old 4 head) (old 4 M) (old 4 O) (old 4 L) (old 4 I) (old 4 (u 8))) := by
    apply HornBinderRules.intro_many 4 _ (slot 4)
    exact of_eq (by simp only [guardData_rename, assign_old, assign_slot]; rfl) (.conjI hF (.conjI gM gO))
  exact of_eq (guarded_rename Reln w (u 7) (v 9) alpha f z B t head M O L I (u 8) (old 4)).symm out

def negativeRecord {k m} (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m) : Formula m :=
  (ForcingFreshParentOpening.data w z a f alpha b A B t R S n x Parent v u).conj
    ((ForcingNegCode.data Reln w a alpha f j N n cv).conj
    ((ForcingNegCode.shellData w a alpha f (cv 3) (cv 4) (cv 2) n sv).conj
      (guarded Reln w (u 7) (v 9) alpha f z B t (cv 1) (cv 3) (cv 4) (sv 1) (sv 2) (u 8))))

derive_rename negativeRecord {k m l} (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m) (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m) (rho : Fin m → Fin l) by
  simp only [negativeRecord, Formula.rename, ForcingFreshParentOpening.data_rename, ForcingNegCode.data_rename, ForcingNegCode.shellData_rename,
    guarded_rename]

def negativeAt {k m} (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (cv : Fin 5 → Fin m) : Formula m :=
  existsMany 4 (negativeRecord Reln (old 4 w) (old 4 z) (old 4 a) (old 4 f) (old 4 alpha) (old 4 b) (old 4 A) (old 4 B) (old 4 t) (old 4 R) (old 4
    S) (old 4 j) (old 4 N) (old 4 n) (old 4 x) (old 4 Parent)
    (fun i => old 4 (v i)) (fun i => old 4 (u i)) (fun i => old 4 (cv i)) (slot 4))

derive_rename negativeAt {k m l} (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m) (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (rho : Fin m → Fin l) by
  simp only [negativeAt, existsMany_rename, negativeRecord_rename, lift_old, lift_slot]

def negative {k m} (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) : Formula m :=
  existsMany 5 (negativeAt Reln (old 5 w) (old 5 z) (old 5 a) (old 5 f) (old 5 alpha) (old 5 b) (old 5 A) (old 5 B) (old 5 t) (old 5 R) (old 5 S)
    (old 5 j) (old 5 N) (old 5 n) (old 5 x) (old 5 Parent) (fun i => old 5 (v i)) (fun i => old 5 (u i)) (slot 5))

derive_rename negative {k m l} (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m) (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (rho : Fin m → Fin l) by
  simp only [negative, existsMany_rename, negativeAt_rename, lift_old, lift_slot]

private theorem negative_at_records {k m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m)
    (v : Fin 10 → Fin m) (u : Fin 9 → Fin m) (cv : Fin 5 → Fin m) (sv : Fin 4 → Fin m)
    (hp : Derives Gamma (ForcingFreshParentOpening.data w z a f alpha b A B t R S n x Parent v u))
    (hc : Derives Gamma (ForcingNegCode.data Reln w a alpha f j N n cv))
    (hs : Derives Gamma (ForcingNegCode.shellData w a alpha f (cv 3) (cv 4) (cv 2) n sv)) :
    Derives Gamma (negativeRecord Reln w z a f alpha b A B t R S j N n x Parent v u cv sv) := by
  have head := Derives.conjL hc
  have hShell : Derives Gamma (shell w n (cv 3) (cv 4) (sv 1) (sv 2) (sv 3)) :=
    .conjI (.conjL (.conjR (.conjR (.conjR (.conjR hs))))) (.conjI (.conjL (.conjL (.conjR (.conjR (.conjR hs))))) (.conjL (.conjL (.conjR (.conjR
      hs)))))
  exact .conjI hp (.conjI hc (.conjI hs (from_shell hZ Reln w z a f alpha b A B t R S n x Parent
    (cv 0) (cv 1) (cv 3) (cv 4) (sv 1) (sv 2) (sv 3)
    v u hp hShell head (.conjL (.conjR (.conjR hc))) (.conjL (.conjR (.conjR (.conjR hc)))))))

/-- Read the literal outer constructors from the complete negative compiler. -/
theorem from_negative {k m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (Reln : Source.Formula (k+2)) (w z a f alpha b A B t R S j N n x Parent : Fin m) (v : Fin 10 → Fin m) (u : Fin 9 → Fin m)
    (hp : Derives Gamma (ForcingFreshParentOpening.data w z a f alpha b A B t R S n x Parent v u))
    (hc : Derives Gamma (ForcingNegCode.compiled Reln w a alpha f j N n)) :
    Derives Gamma (negative Reln w z a f alpha b A B t R S j N n x Parent v u) := by
  obtain_objects 5, he : E := ForcingNegCode.body Reln w a alpha f j N n from (.conjR hc) in Delta : Gamma
  obtain_objects 4, hf : F := ForcingNegCode.shellBody (old 5 w) (old 5 a) (old 5 alpha) (old 5 f) (slot 5 3) (slot 5 4) (slot 5 2) (old 5 n)
    from (.conjR (.conjR (.conjR (.conjR he)))) in Xi : Delta
  have hp1 := of_eq (ForcingFreshParentOpening.data_rename w z a f alpha b A B t R S n x Parent v u (old 5))
    (HornBinderRules.under_body 5 hp E)
  have hp2 := of_eq (ForcingFreshParentOpening.data_rename (old 5 w) (old 5 z) (old 5 a) (old 5 f) (old 5 alpha) (old 5 b) (old 5 A) (old 5 B)
    (old 5 t) (old 5 R) (old 5 S) (old 5 n) (old 5 x) (old 5 Parent)
    (fun i => old 5 (v i)) (fun i => old 5 (u i)) (old 4)) (HornBinderRules.under_body 4 hp1 F)
  have he2 : Derives Xi (ForcingNegCode.data Reln (old 4 (old 5 w)) (old 4 (old 5 a)) (old 4 (old 5 alpha)) (old 4 (old 5 f)) (old 4 (old 5 j))
    (old 4 (old 5 N)) (old 4 (old 5 n)) (fun i => old 4 (slot 5 i))) :=
    of_eq (by simp only [E, ForcingNegCode.body, ForcingNegCode.data_rename])
    (HornBinderRules.under_body 4 he F)
  have record := negative_at_records (HornBinderRules.zf_body 4 (HornBinderRules.zf_body 5 hZ E) F)
    Reln (old 4 (old 5 w)) (old 4 (old 5 z)) (old 4 (old 5 a)) (old 4 (old 5 f)) (old 4 (old 5 alpha)) (old 4 (old 5 b)) (old 4 (old 5 A)) (old 4
      (old 5 B)) (old 4 (old 5 t)) (old 4 (old 5 R)) (old 4 (old 5 S)) (old 4 (old 5 j)) (old 4 (old 5 N)) (old 4 (old 5 n)) (old 4 (old 5 x))
      (old 4 (old 5 Parent))
    (fun i => old 4 (old 5 (v i))) (fun i => old 4 (old 5 (u i))) (fun i => old 4 (slot 5 i)) (slot 4) hp2 he2 hf
  have mid : Derives Xi (negativeAt Reln (old 4 (old 5 w)) (old 4 (old 5 z)) (old 4 (old 5 a)) (old 4 (old 5 f)) (old 4 (old 5 alpha)) (old 4 (old
    5 b)) (old 4 (old 5 A)) (old 4 (old 5 B)) (old 4 (old 5 t)) (old 4 (old 5 R)) (old 4 (old 5 S)) (old 4 (old 5 j)) (old 4 (old 5 N)) (old 4
    (old 5 n)) (old 4 (old 5 x)) (old 4 (old 5 Parent))
      (fun i => old 4 (old 5 (v i))) (fun i => old 4 (old 5 (u i))) (fun i => old 4 (slot 5 i))) := by
    apply HornBinderRules.intro_many 4 _ (slot 4)
    exact of_eq (by simp only [negativeRecord_rename, assign_old, assign_slot]) record
  have out : Derives Xi (negative Reln (old 4 (old 5 w)) (old 4 (old 5 z)) (old 4 (old 5 a)) (old 4 (old 5 f)) (old 4 (old 5 alpha)) (old 4 (old 5
    b)) (old 4 (old 5 A)) (old 4 (old 5 B)) (old 4 (old 5 t)) (old 4 (old 5 R)) (old 4 (old 5 S)) (old 4 (old 5 j)) (old 4 (old 5 N)) (old 4 (old
    5 n)) (old 4 (old 5 x)) (old 4 (old 5 Parent))
      (fun i => old 4 (old 5 (v i))) (fun i => old 4 (old 5 (u i)))) := by
    apply HornBinderRules.intro_many 5 _ (fun i => old 4 (slot 5 i))
    exact of_eq (by simp only [negativeAt_rename, assign_old, assign_slot]) mid
  exact of_eq (by simp only [negative_rename]) out

theorem member_atom_at_index {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (w index D S a f c T head P i V q Y sym carrier : Fin m)
    (hw : Derives Gamma (omega w)) (natural : Derives Gamma (.mem index w))
    (hhead : Derives Gamma (SyntaxVariableSyntax.code true w index head))
    (boundField : Derives Gamma (StructuralListFieldSyntax.field w D index P))
    (hi : Derives Gamma (.mem i w)) (hvalue : Derives Gamma (StructuralListFieldSyntax.field w S i V))
    (hsrc : Derives Gamma (ForcingMemberGuard.data w head q i sym carrier))
    (hq : Derives Gamma (substituted w D S a f c T q Y)) :
    Derives Gamma (ForcingMemberGuardOpening.result w P V Y) := by
  have hl := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w D S a f c T q Y hw hq)
  let E := ForcingFormulaAtoms.atomBody true w sym D S a f c T head carrier Y
  let Delta := Context.add E (raisedContext 2 Gamma)
  apply HornBinderRules.eliminate_many 2 E _
    (ForcingFormulaAtoms.atom_output hZ true w sym D S a f c T q head carrier Y hw (.conjR (.conjR hsrc)) hq)
  have he : Derives Delta E := .hyp (Or.inl rfl)
  have hZ2 := HornBinderRules.zf_body 2 hZ E
  move_facts (HornBinderRules.under_body 2 · E) with [hw => hw2,
    hl => hl2 : SyntaxMixedImageCodeSyntax.termLists_rename, hhead => hh2 : SyntaxVariableSyntax.code_rename,
    hsrc => hc2 : ForcingMemberGuard.data_rename]
  have fieldP := Derives.conjR (Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 true
    (old 2 w) (old 2 D) (old 2 S) (old 2 a) (old 2 f) (old 2 c) (old 2 T)
    (old 2 head) (slot 2 0) (old 2 index) hw2 hl2 hh2)) (.conjL (.conjR he)))
  have fieldV := Derives.conjR (Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ2 false
    (old 2 w) (old 2 D) (old 2 S) (old 2 a) (old 2 f) (old 2 c) (old 2 T)
    (old 2 carrier) (slot 2 1) (old 2 i) hw2 hl2 (.conjL (.conjR hc2)))) (.conjR (.conjR he)))
  have eP := StructuralListFieldValues.unique hZ2 (old 2 w) (old 2 D) (old 2 index) (slot 2 0) (old 2 P)
    hw2 (HornBinderRules.under_body 2 natural E)
    fieldP (of_eq (StructuralListFieldSyntax.field_rename w D index P (old 2)) (HornBinderRules.under_body 2 boundField E))
  have eV := StructuralListFieldValues.unique hZ2 (old 2 w) (old 2 S) (old 2 i) (slot 2 1) (old 2 V)
    hw2 (HornBinderRules.under_body 2 hi E) fieldV
    (of_eq (StructuralListFieldSyntax.field_rename w S i V (old 2)) (HornBinderRules.under_body 2 hvalue E))
  have code := SyntaxRenameAtomicSubst.member_y (old 2 w) (old 2 sym) (old 2 P) (slot 2 1) (old 2 Y) (old 2 V) eV
    (SyntaxRenameAtomicSubst.member_x (old 2 w) (old 2 sym) (slot 2 0) (slot 2 1) (old 2 Y) (old 2 P) eP (.conjL he))
  have out : Derives Delta (ForcingMemberGuardOpening.result (old 2 w) (old 2 P) (old 2 V) (old 2 Y)) := by
    apply Derives.exI (old 2 sym)
    exact of_eq (by simp only [Formula.instantiate, Formula.rename, SyntaxAtomSyntax.zeroScalar_rename,
      SyntaxAtomSyntax.memberCode_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) (.conjI (.conjL hc2) code)
  exact of_eq (ForcingMemberGuardOpening.result_rename w P V Y (old 2)).symm out

theorem member_atom_at {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (w z D S a f c T head P i V q Y sym carrier : Fin m)
    (hw : Derives Gamma (omega w)) (hz : Derives Gamma (empty z))
    (hhead : Derives Gamma (SyntaxVariableSyntax.code true w z head))
    (hzero : Derives Gamma (StructuralListFieldSyntax.field w D z P))
    (hi : Derives Gamma (.mem i w)) (hvalue : Derives Gamma (StructuralListFieldSyntax.field w S i V))
    (hsrc : Derives Gamma (ForcingMemberGuard.data w head q i sym carrier))
    (hq : Derives Gamma (substituted w D S a f c T q Y)) :
    Derives Gamma (ForcingMemberGuardOpening.result w P V Y) :=
  member_atom_at_index hZ w z D S a f c T head P i V q Y sym carrier hw
    (OmegaStructureAlgebra.zero_member w z (ZFContext.arithmetic hZ).base.extensionality hw hz) hhead hzero hi hvalue hsrc hq

theorem member_atom {m} {Gamma : Context m} (hZ : ZFContext.Evidence Gamma)
    (w z D S a f T head P i V q Y sym carrier : Fin m)
    (hw : Derives Gamma (omega w)) (hz : Derives Gamma (empty z))
    (hhead : Derives Gamma (SyntaxVariableSyntax.code true w z head))
    (hzero : Derives Gamma (StructuralListFieldSyntax.field w D z P))
    (hi : Derives Gamma (.mem i w)) (hvalue : Derives Gamma (StructuralListFieldSyntax.field w S i V))
    (hsrc : Derives Gamma (ForcingMemberGuard.data w head q i sym carrier))
    (hq : Derives Gamma (substituted w D S a f z T q Y)) :
    Derives Gamma (ForcingMemberGuardOpening.result w P V Y) :=
  member_atom_at hZ w z D S a f z T head P i V q Y sym carrier hw hz hhead hzero hi hvalue hsrc hq


end PPAC.Migration.ForcingRawModalBody
