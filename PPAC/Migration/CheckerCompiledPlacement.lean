import PPAC.Migration.CheckerRenameReading
import PPAC.Migration.SchemaAxiomCompilation

namespace PPAC.Migration.CheckerCompiledPlacement
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAtomicShift CheckerProgram CheckerRenameAssignment CheckerRenameInduction
open SchemaIndexSyntax (sourceScope targetScope)
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
attribute [local irreducible] SyntaxMapCodeSyntax.encoded ProjectCompilerCodeSyntax.compiled SyntaxRenameJudgmentSyntax.renamed
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local notation "I" => KuratowskiZF.interpretation hM
local notation "Put" => SetTheory.Internal.Senv_update_d I
local infixr:65 " ::: " => HenkinAtoms.cons

/-- The two valuations in one of the three original schema occurrences. -/
def Layout (site : Fin 3) (b : (V).Domain) (sc : Fin 4 → (V).Domain) (base narrow wide : (V).Domain) : Prop :=
  match site.val with
  | 0 => ∃ A D X u v, Put base b A u ∧ Put u (sc 0) D v ∧ Put base b X narrow ∧ Put v (sc 1) X wide
  | 1 => ∃ A X Y u s t, Put base b A u ∧ Put base b X s ∧ Put u (sc 0) X t ∧ Put s (sc 0) Y narrow ∧ Put t (sc 1) Y wide
  | _ => ∃ A D X Y u v s t, Put base b A u ∧ Put u (sc 0) D v ∧ Put base b X s ∧ Put v (sc 1) X t ∧
      Put s (sc 0) Y narrow ∧ Put t (sc 2) Y wide

private theorem alignment {m} (v : Fin m → (V).Domain) (site : Fin 3) (w count g : Fin m) (sc : Fin 4 → Fin m) {z base narrow wide}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x z) (cw : (V).mem (v count) (v w))
    (state : Source.Formula.Realize (V).mem v (SchemaIndexSyntax.state site w count sc g))
    (slots : Layout hM site (v count) (v ∘ sc) base narrow wide) :
    Aligned hM (v w) (v (sourceScope site sc)) (v (targetScope site sc)) (v g) narrow wide := by
  have cases : site = 0 ∨ site = 1 ∨ site = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · obtain ⟨_,_,_,_,_,p0,p1,s0,d0⟩ := slots
    exact CheckerSchemaPlacement.separation hM v w count g sc ow ez cw state p0 p1 s0 d0
  · obtain ⟨_,_,_,_,_,_,p0,s0,d0,s1,d1⟩ := slots
    exact CheckerSchemaPlacement.collection_left hM v w count g sc ow ez state p0 s0 d0 s1 d1
  · obtain ⟨_,_,_,_,_,_,_,_,p0,p1,s0,d0,s1,d1⟩ := slots
    exact CheckerSchemaPlacement.collection_right hM v w count g sc ow ez cw state p0 p1 s0 d0 s1 d1

def Compiled (w body a pred : (V).Domain) := Source.Formula.Realize (V).mem (w ::: body ::: a ::: pred ::: Fin.elim0)
  (ProjectCompilerCodeSyntax.compiled 0 1 2 3)

theorem compiled_at {m} (v : Fin m → (V).Domain) (w body a pred : Fin m) :
    Source.Formula.Realize (V).mem v (ProjectCompilerCodeSyntax.compiled w body a pred) ↔
      Compiled (M := M) (v w) (v body) (v a) (v pred) := by
  let r : Fin 4 → Fin m := w ::: body ::: a ::: pred ::: Fin.elim0
  have eq := ProjectCompilerCodeSyntax.compiled_rename (0 : Fin 4) 1 2 3 r
  change _ = ProjectCompilerCodeSyntax.compiled w body a pred at eq
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Compiled,map_cons,map_nil]

include hM in
theorem unique {w body a p q} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (one : Compiled (M := M) w body a p) (two : Compiled (M := M) w body a q) : p = q := by
  let v := w ::: body ::: a ::: p ::: q ::: Fin.elim0
  exact SourceInterpretation.read v (ProjectCompilerUnique.unique_outputs (SourceInterpretation.zf hM v) 0 1 2 3 4
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((compiled_at v 0 1 2 3).mpr one)) (.hyp ((compiled_at v 0 1 2 4).mpr two)))

/-- Recover the original compiled matrix and read its relocated code at the
corresponding valuation in the very same coded model. -/
theorem at_site {m} (v : Fin m → (V).Domain) (site : Fin 3) (w count z body out : Fin m) (sc : Fin 4 → Fin m) {c Q B A}
    (ow : ConstructibleParameters.omegaValue (V).mem (v w)) (ez : ∀ x, ¬ (V).mem x (v z)) (cw : (V).mem (v count) (v w))
    (mdl : SetTheory.Internal.Smdl_d I c Q B) (space : (V).IsFunctionSpace I A (v w) Q)
    (row : Source.Formula.Realize (V).mem v (SchemaAxiomCompilation.compiledMatrix site w count z body out sc)) :
    ∃ pred, Compiled (M := M) (v w) (v body) (v (sourceScope site sc)) pred ∧
      HenkinRebase.Typed (M := M) (v w) (v (sourceScope site sc)) (v z) pred ∧
      ∀ base t u, (V).mem t A → (V).mem u A → Layout hM site (v count) (v ∘ sc) base t u →
        (Read (M := M) true (v w) (v z) (v (sourceScope site sc)) (v z) pred c t ↔
          Read (M := M) true (v w) (v z) (v (targetScope site sc)) (v z) (v out) c u) := by
  obtain ⟨pred,raw,sys⟩ := row
  let e := Fin.lastCases (motive := fun _ => (V).Domain) pred v
  let r (i : Fin m) := HornBinderSyntax.old 3 i.castSucc
  let last := HornBinderSyntax.old 3 (Fin.last m)
  let k := @HornBinderSyntax.slot (m+1) 3
  obtain ⟨f,keep,data⟩ := CheckerAtomReading.unpack 3 sys
  have kept (i : Fin m) : f (r i) = v i := (keep i.castSucc).trans (Fin.lastCases_castSucc ..)
  have atPred : f last = pred := (keep (Fin.last m)).trans (Fin.lastCases_last ..)
  let scopes (i : Fin 4) := r (sc i)
  have ss : sourceScope site scopes = r (sourceScope site sc) := SchemaIndexSyntax.sourceScope_map site sc r
  have ts : targetScope site scopes = r (targetScope site sc) := SchemaIndexSyntax.targetScope_map site sc r
  have state : Source.Formula.Realize (V).mem f (SchemaIndexSyntax.state site (r w) (r count) scopes (k 0)) := data.1.1.1
  have er := (encoded_at f (r w) (k 0) (sourceScope site scopes) (targetScope site scopes) (k 1)).mp data.1.1.2
  have idc := (identity_at f (r w) (r z) (k 2)).mp data.1.2.1
  have original := data.2
  simp only [SchemaIndexSyntax.sourceScope_map,SchemaIndexSyntax.targetScope_map] at original
  have ren := (rename_at f (r w) (k 1) (k 2) (r (sourceScope site sc)) (r z) (r (targetScope site sc)) last (r out)).mp original
  simp only [atPred,ss,ts,kept] at er ren idc
  let vals := v w ::: f (k 1) ::: f (k 2) ::: v (sourceScope site sc) ::: v z ::: v (targetScope site sc) ::: pred ::: v out ::: Fin.elim0
  let zf := SourceInterpretation.zf hM vals
  have hw : Source.Derives (SourceInterpretation.valuation (V).mem vals) (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ vals 0).mpr ow)
  have ty := SyntaxRenameRecursive.source_type zf 0 1 2 3 4 5 4 6 7 hw (.hyp ((rename_at vals 0 1 2 3 4 5 6 7).mpr ren))
  have pw : (V).mem pred (v w) := SourceInterpretation.read vals (.conjL (FormulaCodeProperties.guards 0 6 3 4 ty))
  have compiled := (compiled_at e w.castSucc body.castSucc (sourceScope site sc).castSucc (Fin.last m)).mp raw
  simp only [e,Fin.lastCases_castSucc,Fin.lastCases_last] at compiled
  refine ⟨pred,compiled,(HenkinRebase.typed_at vals 0 3 4 6).mp (SourceInterpretation.read vals ty),?_⟩
  obtain ⟨s,enc,_⟩ := idc
  let iv := v w ::: v z ::: f (k 2) ::: Fin.elim0
  let iv' := Fin.lastCases (motive := fun _ => (V).Domain) s iv
  have es := (encoded_at iv' 0 3 1 1 2).mp enc
  intro base t u ht hu slots
  have lay : Layout hM site (f (r count)) (f ∘ scopes) base t u := by simpa only [Function.comp_def,scopes,kept] using slots
  have align := alignment hM f site (r w) (r count) (k 0) scopes (by simpa only [kept] using ow) ez (by simpa only [kept] using cw) state lay
  simp only [ss,ts,kept] at align
  exact CheckerRenameReading.preserves hM ow ez mdl space pred pw _ _ _ _ _ _ _ t u er es ren align ht hu

end PPAC.Migration.CheckerCompiledPlacement
