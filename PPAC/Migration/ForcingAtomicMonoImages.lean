import PPAC.Migration.ForcingAtomicMonoTemplate
import PPAC.Migration.ForcingAtomicMono
import PPAC.Migration.ForcingAtomicLaws
import PPAC.Migration.ForcingBasicSetAxioms
import PPAC.Migration.ForcingRawModalBody
import PPAC.Migration.ForcingExistDomainSource

/-! Build the shared atomic instance from the actual condition and argument
images, using the original typed Cons producer and field readback. -/
namespace PPAC.Migration.ForcingAtomicMonoImages
open Internal Source SourceAlgebra SourceLogic OmegaSyntax HornBinderSyntax
open SyntaxRenameQuerySyntax (of_eq)
open SyntaxNumeralSyntax (numeral numeral_rename)
open SyntaxMixedImageCodeSyntax (termList termList_rename)
open StructuralListFieldSyntax (field field_rename)
open NativeProofQuotation (eliminate_objects)
open SyntaxCodedMixedTermSyntax (substituted substituted_rename)
open SyntaxMixedFormulaJudgmentSyntax renaming substituted → mixed, substituted_rename → mixed_rename
open ForcingAtomicMonoTemplate (Part depth boundMap freeMap boundIndex freeIndex)
open YesMetaZFC.SetTheory.Definitional.Project (fo_bound_context fo_bound_variable)
open InternalProofBackground (implication implication_rename)
set_option maxRecDepth 32768
set_option maxHeartbeats 800000
attribute [local irreducible] NaturalRecursionSyntax.matrix

private inductive Prefix {m} (Γ : Context m) (w z b f S : Fin m) :
    List (Fin m) → Fin m → Fin m → Prop
  | base (typed : Derives Γ (termList w f z b S)) : Prefix Γ w z b f S [] f S
  | cons {xs : List (Fin m)} {a L h A V : Fin m}
      (tail : Prefix Γ w z b f S xs a L)
      (head : Derives Γ (SyntaxTermSyntax.term w z b h))
      (next : Derives Γ (successor A a))
      (node : Derives Γ (StructuralListSyntax.consCode w h L V))
      (typed : Derives Γ (termList w A z b V)) : Prefix Γ w z b f S (h :: xs) A V

private theorem Prefix.typed {m} {Γ : Context m} {w z b f S a L : Fin m} {xs : List (Fin m)}
    (h : Prefix Γ w z b f S xs a L) : Derives Γ (termList w a z b L) := by
  cases h with
  | base h => exact h
  | cons _ _ _ _ h => exact h

private theorem Prefix.map {m l} {Γ : Context m} {Δ : Context l} {w z b f S a L : Fin m}
    {xs : List (Fin m)} (h : Prefix Γ w z b f S xs a L)
    (r : Fin m → Fin l) (carry : ∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) :
    Prefix Δ (r w) (r z) (r b) (r f) (r S) (xs.map r) (r a) (r L) := by
  induction h with
  | base h => exact .base (of_eq (termList_rename w f z b S r) (carry h))
  | @cons _ a L h A V _ head next node typed ih =>
    exact .cons ih (of_eq (SyntaxTermSyntax.term_rename w z b h r) (carry head))
      (of_eq (successor_rename A a r) (carry next))
      (of_eq (StructuralListSyntax.consCode_rename w h L V r) (carry node))
      (of_eq (termList_rename w A z b V r) (carry typed))

private theorem Prefix.length_numeral {m k} {Γ : Context m} {w z b f S a L : Fin m}
    {xs : List (Fin m)} (h : Prefix Γ w z b f S xs a L) (hf : Derives Γ (numeral k f)) :
    Derives Γ (numeral (k+xs.length) a) := by
  induction h with
  | base _ => exact hf
  | @cons xs a L h A V _ _ next _ _ ih =>
    exact SyntaxNumeralSyntax.intro_succ (k+xs.length) A a ih next

private theorem list_natural {m} {Γ : Context m} (w z b a L : Fin m)
    (h : Derives Γ (termList w a z b L)) : Derives Γ (.mem L w) := .conjL (.conjL (.conjR (.conjR h)))

theorem with_cons {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b a h L : Fin m)
    (hw : Derives Γ (omega w)) (hh : Derives Γ (SyntaxTermSyntax.term w z b h))
    (hl : Derives Γ (termList w a z b L)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (A V : Fin l), ZFContext.Evidence Δ →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) →
      Derives Δ (successor A (r a)) → Derives Δ (StructuralListSyntax.consCode (r w) (r h) (r L) V) →
      Derives Δ (termList (r w) A (r z) (r b) V) → Derives Δ (out.rename r)) : Derives Γ out := by
  apply InternalProofTemplates.eliminate_successor hZ w a hw (.conjL hl) out
  intro l Δ r A hZ1 lift hA
  move_facts lift with [hw => hw1, hh => hh1 : SyntaxTermSyntax.term_rename, hl => hl1 : termList_rename]
  have he := StructuralConsCore.exists_cons hZ1 (r w) (r h) (r L) hw1
    (SyntaxTerms.range hZ1 (r w) (r z) (r b) (r h) hw1 hh1)
    (list_natural (r w) (r z) (r b) (r a) (r L) hl1)
  apply eliminate_objects hZ1 1 (fun s vs => (Formula.mem (vs 0) (s (r w))).conj
    (StructuralListSyntax.consCode (s (r w)) (s (r h)) (s (r L)) (vs 0))) he (out.rename r)
  intro l' Δ' s vs hZ2 move hV
  let ρ := fun i => s (r i)
  have carry {p : Formula m} (proof : Derives Γ p) : Derives Δ' (p.rename ρ) :=
    of_eq (rename_comp p r s) (move (lift proof))
  have hA2 := of_eq (successor_rename A (r a) s) (move hA)
  have hNew := TypedArgumentListConstruction.cons_list hZ2 (ρ w) (ρ a) (s A) (ρ z) (ρ b) (ρ h) (ρ L) (vs 0)
    (of_eq (omega_rename w ρ) (carry hw)) (of_eq (SyntaxTermSyntax.term_rename w z b h ρ) (carry hh))
    (of_eq (termList_rename w a z b L ρ) (carry hl)) (.conjR hV) hA2
  exact of_eq (rename_comp out r s).symm (use ρ (s A) (vs 0) hZ2 carry hA2 (.conjR hV) hNew)

private theorem with_prefix {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (w z b f S : Fin m)
    (xs : List (Fin m)) (hw : Derives Γ (omega w)) (hl : Derives Γ (termList w f z b S))
    (heads : ∀ h ∈ xs, Derives Γ (SyntaxTermSyntax.term w z b h)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a L : Fin l), ZFContext.Evidence Δ →
      (∀ {p : Formula m}, Derives Γ p → Derives Δ (p.rename r)) →
      Prefix Δ (r w) (r z) (r b) (r f) (r S) (xs.map r) a L → Derives Δ (out.rename r)) :
    Derives Γ out := by
  induction xs with
  | nil =>
    exact of_eq (Reverse.source_rename_id out)
      (use id f S hZ (fun p => of_eq (Reverse.source_rename_id _).symm p) (.base hl))
  | cons h xs ih =>
    apply ih (fun t ht => heads t (List.mem_cons_of_mem h ht))
    intro l Δ r a L hZ1 lift hPrefix
    have hw1 := of_eq (omega_rename w r) (lift hw)
    have hh1 := of_eq (SyntaxTermSyntax.term_rename w z b h r) (lift (heads h List.mem_cons_self))
    apply with_cons hZ1 (r w) (r z) (r b) a (r h) L hw1 hh1 hPrefix.typed (out.rename r)
    intro l' Δ' s A V hZ2 move hA hV ht
    let ρ := fun i => s (r i)
    have carry {p : Formula m} (proof : Derives Γ p) : Derives Δ' (p.rename ρ) :=
      of_eq (rename_comp p r s) (move (lift proof))
    have pref : Prefix Δ' (ρ w) (ρ z) (ρ b) (ρ f) (ρ S) ((h :: xs).map ρ) A V := by
      have tail := hPrefix.map s move
      rw [List.map_map] at tail
      exact .cons tail (of_eq (SyntaxTermSyntax.term_rename w z b h ρ)
        (carry (heads h List.mem_cons_self))) hA hV ht
    exact of_eq (rename_comp out r s).symm (use ρ A V hZ2 carry pref)

private theorem Prefix.front {m} {Γ : Context m} {w z b f S A V : Fin m}
    {xs : List (Fin m)} (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (h : Prefix Γ w z b f S xs A V) (j : Fin xs.length) (i : Fin m)
    (hi : Derives Γ (numeral j.val i)) : Derives Γ (field w V i xs[j]) := by
  let n := xs.length
  have hn : xs.length ≤ n := Nat.le_refl _
  clear_value n
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
   revert hn
   cases h with
   | base _ => exact Fin.elim0 j
   | @cons xs a L head _ _ tail hh hs hc ht =>
    intro hn
    revert hi
    refine Fin.cases ?_ (fun j => ?_) j
    · intro hi
      exact StructuralListFieldCons.zero_value hZ w head L V i hw
        (SyntaxTerms.range hZ w z b head hw hh) (list_natural w z b a L tail.typed) hc hi
    · intro hi
      let E := (numeral j.val (Fin.last m)).conj (successor i.castSucc (Fin.last m))
      let Δ := Context.add E (Context.image Formula.raise Γ)
      apply SyntaxNumeralSyntax.eliminate_succ j.val i _ hi
      have hE : Derives Δ E := .hyp (Or.inl rfl)
      have hZ1 := ZFContext.under hZ E
      have hw1 := of_eq (omega_rename w Fin.castSucc) (under hw E)
      have tail1 := tail.map Fin.castSucc (fun p => under p E)
      let j' : Fin (xs.map (Fin.castSucc : Fin m → Fin (m+1))).length :=
        Fin.cast (List.length_map Fin.castSucc).symm j
      have hf := ih xs.length (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
        hZ1 hw1 tail1 j' (Fin.last m) (.conjL hE) (by simp only [List.length_map, Nat.le_refl])
      have ho := StructuralListFieldCons.successor_backward hZ1 w.castSucc head.castSucc L.castSucc V.castSucc
        (Fin.last m) i.castSucc (xs[j]).castSucc hw1
        (SyntaxTerms.range hZ1 w.castSucc z.castSucc b.castSucc head.castSucc hw1
          (of_eq (SyntaxTermSyntax.term_rename w z b head Fin.castSucc) (under hh E)))
        (list_natural w.castSucc z.castSucc b.castSucc a.castSucc L.castSucc tail1.typed)
        (SyntaxNumerals.range hZ1 j.val w.castSucc (Fin.last m) hw1 (.conjL hE)) (.conjR hE)
        (of_eq (StructuralListSyntax.consCode_rename w head L V Fin.castSucc) (under hc E))
        (of_eq (congrArg (field w.castSucc L.castSucc (Fin.last m)) (List.getElem_map Fin.castSucc)) hf)
      exact of_eq (by simp only [Formula.raise, field_rename] <;> rfl) ho

private theorem Prefix.tail_field {m j} {Γ : Context m} {w z b f S A V : Fin m}
    {xs : List (Fin m)} (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (h : Prefix Γ w z b f S xs A V) (i v Y : Fin m)
    (hi : Derives Γ (numeral j i)) (hv : Derives Γ (numeral (j+xs.length) v))
    (hy : Derives Γ (field w S i Y)) : Derives Γ (field w V v Y) := by
  let n := xs.length
  have hn : xs.length ≤ n := Nat.le_refl _
  clear_value n
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
   revert hn
   cases h with
   | base _ =>
    intro _
    have he := SyntaxNumerals.unique hZ j i v hi hv
    let Q := field w.castSucc S.castSucc (Fin.last m) Y.castSucc
    exact of_eq (by simp only [Q, Formula.instantiate, field_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (Derives.eqSubst Q he (of_eq (by simp only [Q, Formula.instantiate, field_rename,
        Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hy))
   | @cons xs a L head _ _ tail hh hs hc ht =>
    intro hn
    let E := (numeral (j+xs.length) (Fin.last m)).conj (successor v.castSucc (Fin.last m))
    let Δ := Context.add E (Context.image Formula.raise Γ)
    apply SyntaxNumeralSyntax.eliminate_succ (j+xs.length) v _ hv
    have hE : Derives Δ E := .hyp (Or.inl rfl)
    have hZ1 := ZFContext.under hZ E
    have hw1 := of_eq (omega_rename w Fin.castSucc) (under hw E)
    have tail1 := tail.map Fin.castSucc (fun p => under p E)
    have hf := ih xs.length (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn)
      hZ1 hw1 tail1 i.castSucc (Fin.last m) Y.castSucc
      (of_eq (numeral_rename j i Fin.castSucc) (under hi E))
      (of_eq (by simp only [List.length_map]) (.conjL hE))
      (of_eq (field_rename w S i Y Fin.castSucc) (under hy E))
      (by simp only [List.length_map, Nat.le_refl])
    exact of_eq (by simp only [Formula.raise, field_rename])
      (StructuralListFieldCons.successor_backward hZ1 w.castSucc head.castSucc L.castSucc V.castSucc
        (Fin.last m) v.castSucc Y.castSucc hw1
        (SyntaxTerms.range hZ1 w.castSucc z.castSucc b.castSucc head.castSucc hw1
          (of_eq (SyntaxTermSyntax.term_rename w z b head Fin.castSucc) (under hh E)))
        (list_natural w.castSucc z.castSucc b.castSucc a.castSucc L.castSucc tail1.typed)
        (SyntaxNumerals.range hZ1 (j+xs.length) w.castSucc (Fin.last m) hw1 (.conjL hE)) (.conjR hE)
        (of_eq (StructuralListSyntax.consCode_rename w head L V Fin.castSucc) (under hc E)) hf)

private def width (k : Nat) (part : Part) (bound : Bool) : Nat :=
  if bound then depth part else k+2

private def destination (k : Nat) (part : Part) : (bound : Bool) →
    Fin (width k part bound) → Fin (k+7)
  | true => boundIndex k part
  | false => freeIndex k part

private def routeBody {m} (src dst : Nat) (w D L : Fin m) (i p value : Fin m) : Formula m :=
  ((numeral src i).conj ((numeral dst p).conj (field w D i value))).imp (field w L p value)

def route {m} (src dst : Nat) (w D L : Fin m) : Formula m :=
  OriginalUniversalBlock.allMany 3
    (routeBody src dst (old 3 w) (old 3 D) (old 3 L) (slot 3 0) (slot 3 1) (slot 3 2))

private theorem route_body_rename {m l} (src dst : Nat) (w D L i p value : Fin m)
    (r : Fin m → Fin l) :
    (routeBody src dst w D L i p value).rename r =
      routeBody src dst (r w) (r D) (r L) (r i) (r p) (r value) := by
  simp only [routeBody, Formula.rename, numeral_rename, field_rename]

derive_rename route {m l} (src dst : Nat) (w D L : Fin m) (r : Fin m → Fin l) by
  simp only [route, OriginalUniversalBlock.allMany_rename, route_body_rename, lift_old, lift_slot]

theorem use_route {m} {Γ : Context m} (src dst : Nat) (w D L i p v : Fin m)
    (h : Derives Γ (route src dst w D L)) (hi : Derives Γ (numeral src i))
    (hp : Derives Γ (numeral dst p)) (hv : Derives Γ (field w D i v)) : Derives Γ (field w L p v) := by
  have hBody : Derives Γ (routeBody src dst w D L i p v) := of_eq
    (by simp only [route_body_rename, assign_old, assign_slot]; rfl)
    (OriginalUniversalBlock.at_many 3 _ (SetLanguage.args3 i p v) h)
  exact .impE hBody (.conjI hi (.conjI hp hv))

theorem intro_route {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ) (src dst : Nat) (w D L : Fin m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (i p v : Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename r)) →
      Derives Δ (numeral src i) → Derives Δ (numeral dst p) → Derives Δ (field (r w) (r D) i v) →
      Derives Δ (field (r w) (r L) p v)) : Derives Γ (route src dst w D L) := by
  apply OriginalUniversalBlock.intro_many 3
  apply Derives.impI
  let r : Fin m → Fin (m+3) := old 3
  let i : Fin (m+3) := slot 3 0
  let p : Fin (m+3) := slot 3 1
  let v : Fin (m+3) := slot 3 2
  let E := (numeral src i).conj ((numeral dst p).conj (field (r w) (r D) i v))
  have hE : Derives (Context.add E (raisedContext 3 Γ)) E := .hyp (Or.inl rfl)
  exact use r i p v (HornBinderRules.zf_body 3 hZ E) (fun proof => HornBinderRules.under_body 3 proof E)
    (.conjL hE) (.conjL (.conjR hE)) (.conjR (.conjR hE))

private theorem route_tail {m} {Γ : Context m} {w z b f S g L : Fin m} {xs : List (Fin m)}
    (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (pref : Prefix Γ w z b f S xs g L) (j : Nat) : Derives Γ (route j (j+xs.length) w S L) := by
  apply intro_route hZ j (j+xs.length) w S L
  intro l Δ r i p v hZ1 lift hi hp hv
  have hp' : Derives Δ (numeral (j+(xs.map r).length) p) :=
    of_eq (congrArg (fun n => numeral (j+n) p) (List.length_map r).symm) hp
  exact (pref.map r lift).tail_field hZ1 (of_eq (omega_rename w r) (lift hw)) i p v hi hp' hv

private theorem route_forest {m n} {Γ : Context m} {w z b f S g L : Fin m} {xs : List (Fin m)}
    (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (pref : Prefix Γ w z b f S xs g L) (j : Fin n) (p : Fin xs.length) (D : Fin m) (terms : Fin n → Fin m)
    (same : terms j = xs[p]) (hD : Derives Γ (SyntaxForestSyntax.forest n w terms D)) :
    Derives Γ (route j.val p.val w D L) := by
  apply intro_route hZ j.val p.val w D L
  intro l Δ r i index v hZ1 lift hi hp hv
  move_facts lift with [hw => hw1, hD => hD1 : SyntaxForestSyntax.forest_rename]
  have hvEq := eq_symm (Derives.impE (.conjL (SyntaxForestFieldValues.field_at hZ1 n (r w)
    (fun j => r (terms j)) (r D) j i v hw1 hD1 hi)) hv)
  let p' : Fin (xs.map r).length := Fin.cast (List.length_map r).symm p
  have hFront := Prefix.front hZ1 hw1 (pref.map r lift) p' index hp
  have hNew : Derives Δ (field (r w) (r L) index (r xs[p])) :=
    of_eq (congrArg (field (r w) (r L) index) (List.getElem_map r)) hFront
  exact StructuralListFieldSyntax.output_subst (r w) (r L) index (r xs[p]) v
    (of_eq (congrArg (fun x => Formula.equal (r x) v) same) hvEq) hNew

private theorem var_index {n : Nat} (i : Fin n) : (fo_bound_variable i).index = i.val :=
  ProjectNativeRenaming.variable_index (fun _ : Fin 1 => i) (fo_bound_variable 0)

private theorem context_length (n : Nat) : (fo_bound_context n).length = n :=
  List.length_replicate

private theorem static_field {n g m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (σ : NativeSubstitutionSyntax.Mapping (fo_bound_context n) [] (fo_bound_context g))
    (j : Fin n) (dest : Fin g) (w L i value : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (numeral j.val i))
    (hσ : σ (fo_bound_variable j) = .fvar (fo_bound_variable dest))
    (hL : Derives Γ (TermImageQuotationSyntax.images (NativeSubstitutionImages.images (fo_bound_context n) σ) w L))
    (hv : Derives Γ (field w L i value)) :
    Derives Γ (PureQuotationSyntax.term (bound := []) (.fvar (fo_bound_variable dest)) w value) := by
  let j' := NativeSubstitutionImages.entryIndex σ (fo_bound_variable j)
  have hi' : Derives Γ (numeral j'.val i) := of_eq (by simp only [j', NativeSubstitutionImages.entryIndex, var_index]) hi
  have hf := Derives.impE (.conjL (TermImageQuotationFields.field_at hZ _ w L j' i value hw hL hi')) hv
  exact of_eq (by rw [NativeSubstitutionImages.get_image, hσ]) hf

private structure SlotRouting where
  bound : Nat
  free : Nat
  target : Nat
  boundSlot : Fin bound → Fin target
  freeSlot : Fin free → Fin target
  boundMap : NativeSubstitutionSyntax.Mapping (fo_bound_context bound) [] (fo_bound_context target)
  freeMap : NativeSubstitutionSyntax.Mapping (fo_bound_context free) [] (fo_bound_context target)
  boundAt : ∀ i, boundMap (fo_bound_variable i) = .fvar (fo_bound_variable (boundSlot i))
  freeAt : ∀ i, freeMap (fo_bound_variable i) = .fvar (fo_bound_variable (freeSlot i))

private abbrev SlotRouting.width (s : SlotRouting) (bound : Bool) : Nat :=
  if bound then s.bound else s.free

private def SlotRouting.destination (s : SlotRouting) :
    (bound : Bool) → Fin (s.width bound) → Fin s.target
  | false => s.freeSlot
  | true => s.boundSlot

private theorem quoted_image {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (s : SlotRouting) (bound : Bool) (j : Fin (s.width bound)) (w a f z g R S i t : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (numeral j.val i))
    (he : Derives Γ (NativeSubstitutionSyntax.environment s.boundMap s.freeMap w a f z g R S))
    (hv : Derives Γ (field w (SyntaxIndexMapSyntax.selectMap bound R S) i t)) :
    Derives Γ (PureQuotationSyntax.term (bound := [])
      (.fvar (fo_bound_variable (s.destination bound j))) w t) := by
  cases bound with
  | false =>
    exact static_field hZ s.freeMap j (s.freeSlot j) w S i t hw hi
      (s.freeAt j) (.conjR (.conjL he)) hv
  | true =>
    exact static_field hZ s.boundMap j (s.boundSlot j) w R i t hw hi
      (s.boundAt j) (.conjL (.conjL he)) hv

private theorem term_at_index {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (s : SlotRouting) (bound : Bool) (j : Fin (s.width bound))
    (w a f z g b R S B L D V x i t y o : Fin m)
    (hw : Derives Γ (omega w)) (hi : Derives Γ (numeral j.val i))
    (hx : Derives Γ (SyntaxVariableSyntax.code bound w i x))
    (he : Derives Γ (NativeSubstitutionSyntax.environment s.boundMap s.freeMap w a f z g R S))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hd : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z b D V))
    (hr : Derives Γ (route j.val (s.destination bound j).val w (SyntaxIndexMapSyntax.selectMap bound D V) L))
    (h1 : Derives Γ (substituted w R S a f z g x t))
    (h2 : Derives Γ (substituted w B L z g z b t y))
    (h3 : Derives Γ (substituted w D V a f z b x o)) : Derives Γ (.equal y o) := by
  have ht := Derives.conjR (Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound
    w R S a f z g x t i hw (.conjR he) hx)) h1)
  have ho := Derives.conjR (Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ bound
    w D V a f z b x o i hw hd hx)) h3)
  let dest := s.destination bound j
  have hquote := quoted_image hZ s bound j w a f z g R S i t hw hi he ht
  apply eliminate_objects hZ 1 (fun r xs => (Formula.mem (xs 0) (r w)).conj (numeral dest.val (xs 0)))
    (SyntaxNumerals.exists_numeral hZ dest.val w hw) (.equal y o)
  intro l Δ r xs hZ1 lift hp
  let p := xs 0
  move_facts lift with [hw => hw1, hi => hi1 : numeral_rename, hquote => ht1 : PureQuotationSyntax.term_rename]
  have hv := OriginalQuotationVariableFields.variable_of_tree hZ1 false dest.val (r w) p (r t) hw1 (.conjR hp)
    (of_eq (by simp only [PureQuotationSyntax.term, PureSyntaxQuotation.termTree, var_index]; rfl) ht1)
  have hy1 := Derives.conjR (Derives.impE (.conjL (SyntaxCodedMixedTermFields.at_field hZ1 false
    (r w) (r B) (r L) (r z) (r g) (r z) (r b) (r t) (r y) p hw1
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename w z g z b B L r) (lift hm)) hv))
    (of_eq (substituted_rename w B L z g z b t y r) (lift h2)))
  let list := SyntaxIndexMapSyntax.selectMap bound D V
  have ho1 := use_route j.val dest.val (r w) (r list) (r L) (r i) p (r o)
    (of_eq (route_rename j.val dest.val w list L r) (lift hr)) hi1 (.conjR hp)
    (of_eq (field_rename w list i o r) (lift ho))
  exact StructuralListFieldValues.unique hZ1 (r w) (r L) p (r y) (r o) hw1 (.conjL hp) hy1 ho1

private theorem compare_terms {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (s : SlotRouting) (w a f z g b R S B L D V x t y o : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral s.bound a))
    (hf : Derives Γ (numeral s.free f))
    (he : Derives Γ (NativeSubstitutionSyntax.environment s.boundMap s.freeMap w a f z g R S))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hd : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z b D V))
    (hr : ∀ bound (j : Fin (s.width bound)),
      Derives Γ (route j.val (s.destination bound j).val w (SyntaxIndexMapSyntax.selectMap bound D V) L))
    (h1 : Derives Γ (substituted w R S a f z g x t))
    (h2 : Derives Γ (substituted w B L z g z b t y))
    (h3 : Derives Γ (substituted w D V a f z b x o)) : Derives Γ (.equal y o) := by
  apply OriginalTermScopeElimination.eliminate w a f x (.equal y o)
    (SyntaxCodedMixedTermTyping.source_type w R S a f z g x t h1)
  intro bound
  let limit := SyntaxTermSyntax.limit bound a f
  let E := SyntaxTermSyntax.branchWitness bound w limit x
  let Δ := Context.add E (Context.image Formula.raise Γ)
  let r : Fin m → Fin (m+1) := Fin.castSucc
  let i := Fin.last m
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hLimit : Derives Γ (numeral (s.width bound) limit) := by
    cases bound with
    | false => exact hf
    | true => exact ha
  have hZ1 := ZFContext.under hZ E
  move_facts (under · E) with [hw => hw1, hLimit => hlim1 : numeral_rename]
  have hBelow := Derives.impE (.conjL (SyntaxNumeralMembers.member_iff hZ1 _ (r limit) i hlim1)) (.conjL hE)
  apply Derives.impE _ hBelow
  apply SyntaxPositionSyntax.below_imp
  intro j
  apply Derives.impI
  let N := numeral j.val i
  have hroute := of_eq (route_rename j.val (s.destination bound j).val w
    (SyntaxIndexMapSyntax.selectMap bound D V) L r) (under (hr bound j) E)
  have hr1 : Derives Δ (route j.val (s.destination bound j).val (r w)
      (SyntaxIndexMapSyntax.selectMap bound (r D) (r V)) (r L)) :=
    of_eq (by cases bound <;> rfl) hroute
  exact term_at_index (ZFContext.add hZ1 N) s bound j (r w) (r a) (r f) (r z) (r g) (r b)
    (r R) (r S) (r B) (r L) (r D) (r V) (r x) i (r t) (r y) (r o)
    (add hw1 N) (.hyp (Or.inl rfl)) (add (.conjR hE) N)
    (add (of_eq (NativeSubstitutionSyntax.environment_rename s.boundMap s.freeMap w a f z g R S r)
      (under he E)) N)
    (add (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename w z g z b B L r) (under hm E)) N)
    (add (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename w a f z b D V r) (under hd E)) N)
    (add hr1 N)
    (add (of_eq (substituted_rename w R S a f z g x t r) (under h1 E)) N)
    (add (of_eq (substituted_rename w B L z g z b t y r) (under h2 E)) N)
    (add (of_eq (substituted_rename w D V a f z b x o r) (under h3 E)) N)

private def four {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

private theorem term_diagram {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (s : SlotRouting) (w a f z g b R S B L D V Ia If R0 S0 : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral s.bound a))
    (hf : Derives Γ (numeral s.free f))
    (he : Derives Γ (NativeSubstitutionSyntax.environment s.boundMap s.freeMap w a f z g R S))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hd : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z b D V))
    (hr : ∀ bound (j : Fin (s.width bound)),
      Derives Γ (route j.val (s.destination bound j).val w (SyntaxIndexMapSyntax.selectMap bound D V) L))
    (hia : Derives Γ (SyntaxIdentityMapSyntax.identityCode w a Ia))
    (hif : Derives Γ (SyntaxIdentityMapSyntax.identityCode w f If))
    (hi : Derives Γ (IndexTermImageCodeSyntax.environment w Ia If R0 S0 a f a f)) :
    Derives Γ (ForcingTermDiagram.diagram w (four a a z z) (four f f g b) (four R0 R B D) (four S0 S L V)) := by
  apply OriginalUniversalBlock.intro_many 5
  apply Derives.impI
  let r : Fin m → Fin (m+5) := old 5
  let as := four (r a) (r a) (r z) (r z)
  let fs := four (r f) (r f) (r g) (r b)
  let rs := four (r R0) (r R) (r B) (r D)
  let ss := four (r S0) (r S) (r L) (r V)
  let x : Fin (m+5) := slot 5 0
  let u : Fin (m+5) := slot 5 1
  let t : Fin (m+5) := slot 5 2
  let y : Fin (m+5) := slot 5 3
  let o : Fin (m+5) := slot 5 4
  let E := (ForcingTermDiagram.step (r w) as fs rs ss 0 x u).conj
    ((ForcingTermDiagram.step (r w) as fs rs ss 1 u t).conj
      ((ForcingTermDiagram.step (r w) as fs rs ss 2 t y).conj (ForcingTermDiagram.step (r w) as fs rs ss 3 x o)))
  let Δ := Context.add E (raisedContext 5 Γ)
  have hE : Derives Δ E := .hyp (Or.inl rfl)
  have hZ1 := HornBinderRules.zf_body 5 hZ E
  have lift {p : Formula m} (h : Derives Γ p) : Derives Δ (p.rename r) := HornBinderRules.under_body 5 h E
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have eq := ForcingBinderFormula.identity_term_output hZ1 (r w) (r a) (r f) (r Ia) (r If) (r R0) (r S0)
    x u hw1 (of_eq (SyntaxIdentityMapSyntax.identityCode_rename w a Ia r) (lift hia))
    (of_eq (SyntaxIdentityMapSyntax.identityCode_rename w f If r) (lift hif))
    (of_eq (IndexTermImageCodeSyntax.environment_rename w Ia If R0 S0 a f a f r) (lift hi)) (.conjL hE)
  have hFirst := SyntaxMixedFormulaAtomicSubst.term_source (r w) (r R) (r S) (r a) (r f) (r z) (r g)
    u t x (eq_symm eq) (.conjL (.conjR hE))
  refine compare_terms hZ1 s (r w) (r a) (r f) (r z) (r g) (r b) (r R) (r S) (r B) (r L) (r D) (r V)
    x t y o hw1 (of_eq (numeral_rename s.bound a r) (lift ha))
    (of_eq (numeral_rename s.free f r) (lift hf))
    (of_eq (NativeSubstitutionSyntax.environment_rename s.boundMap s.freeMap w a f z g R S r) (lift he))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename w z g z b B L r) (lift hm))
    (of_eq (SyntaxMixedImageCodeSyntax.termLists_rename w a f z b D V r) (lift hd))
    ?_ hFirst (.conjL (.conjR (.conjR hE))) (.conjR (.conjR (.conjR hE)))
  intro bound j
  exact of_eq (by
    rw [route_rename]
    cases bound <;> rfl) (lift (hr bound j))

private theorem at_paths {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (s : SlotRouting) (w a f z g b R S B L D V N Q Y O : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral s.bound a))
    (hf : Derives Γ (numeral s.free f))
    (he : Derives Γ (NativeSubstitutionSyntax.environment s.boundMap s.freeMap w a f z g R S))
    (hr : ∀ bound (j : Fin (s.width bound)),
      Derives Γ (route j.val (s.destination bound j).val w (SyntaxIndexMapSyntax.selectMap bound D V) L))
    (h1 : Derives Γ (mixed w R S a f z g N Q))
    (h2 : Derives Γ (mixed w B L z g z b Q Y))
    (h3 : Derives Γ (mixed w D V a f z b N O)) : Derives Γ (.equal Y O) := by
  apply ForcingAtomicMono.with_identity_images hZ w a f hw
    (SyntaxNumerals.range hZ s.bound w a hw ha) (SyntaxNumerals.range hZ s.free w f hw hf) (.equal Y O)
  intro l Δ r Ia If R0 S0 hZ1 lift hIa hIf hEnv
  move_facts lift with [hw => hw1, h1 => hFirst : mixed_rename, h2 => hSecond : mixed_rename,
    h3 => hDirect : mixed_rename]
  have ht := SyntaxMixedFormulaJudgmentTyping.source_type hZ1 (r w) (r R) (r S) (r a) (r f)
    (r z) (r g) (r N) (r Q) hw1 hFirst
  have hRefl := SyntaxIdentityInduction.reflexive hZ1 (r w) Ia If (r a) (r f) (r N) hw1 hIa hIf ht
  have hId := Derives.impE (.conjL (IndexFormulaRenameBridge.rename_iff hZ1 (r w) Ia If R0 S0
    (r a) (r f) (r a) (r f) (r N) (r N) hw1 hEnv)) hRefl
  have hLists := Derives.conjL (SyntaxMixedFormulaJudgment.legal (r w) (r B) (r L) (r z) (r g) (r z) (r b)
    (r Q) (r Y) hSecond)
  have hDirectLists := Derives.conjL (SyntaxMixedFormulaJudgment.legal (r w) (r D) (r V) (r a) (r f) (r z) (r b)
    (r N) (r O) hDirect)
  have hRoutes bound (j : Fin (s.width bound)) : Derives Δ
      (route j.val (s.destination bound j).val (r w) (SyntaxIndexMapSyntax.selectMap bound (r D) (r V)) (r L)) :=
    of_eq (by rw [route_rename]; cases bound <;> rfl) (lift (hr bound j))
  have hDiagram := term_diagram hZ1 s (r w) (r a) (r f) (r z) (r g) (r b)
    (r R) (r S) (r B) (r L) (r D) (r V) Ia If R0 S0 hw1
    (of_eq (numeral_rename s.bound a r) (lift ha)) (of_eq (numeral_rename s.free f r) (lift hf))
    (of_eq (NativeSubstitutionSyntax.environment_rename s.boundMap s.freeMap w a f z g R S r) (lift he))
    hLists hDirectLists hRoutes hIa hIf hEnv
  exact ForcingFormulaInduction.cancel hZ1 (r w) (four (r a) (r a) (r z) (r z))
    (four (r f) (r f) (r g) (r b)) (four R0 (r R) (r B) (r D)) (four S0 (r S) (r L) (r V))
    (r N) (r N) (r Q) (r Y) (r O) hw1 hDiagram hId hFirst hSecond hDirect

private theorem align_routed_leaf {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (s : SlotRouting)
    (F : PureSyntaxQuotation.Fm (fo_bound_context s.bound) (fo_bound_context s.free))
    (w a f z g b B L D V N Q Y O : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral s.bound a))
    (hf : Derives Γ (numeral s.free f)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (numeral s.target g))
    (hn : Derives Γ (PureQuotationSyntax.formula F w N))
    (hq : Derives Γ (PureQuotationSyntax.formula (F.substituteMapped s.boundMap s.freeMap) w Q))
    (hr : ∀ bound (j : Fin (s.width bound)),
      Derives Γ (route j.val (s.destination bound j).val w (SyntaxIndexMapSyntax.selectMap bound D V) L))
    (h2 : Derives Γ (mixed w B L z g z b Q Y))
    (h3 : Derives Γ (mixed w D V a f z b N O)) : Derives Γ (.equal Y O) := by
  let σ : NativeSubstitutionSyntax.Mapping (fo_bound_context s.bound) [] (fo_bound_context s.target) := s.boundMap
  let τ : NativeSubstitutionSyntax.Mapping (fo_bound_context s.free) [] (fo_bound_context s.target) := s.freeMap
  have hExists := NativeSubstitutionEnvironment.exists_environment hZ σ τ w a f z g hw
    (of_eq (congrArg (numeral · a) (context_length _).symm) ha)
    (of_eq (congrArg (numeral · f) (context_length _).symm) hf) hz
    (of_eq (congrArg (numeral · g) (context_length _).symm) hg)
  apply eliminate_objects hZ 2 (fun r xs =>
    NativeSubstitutionSyntax.environment σ τ (r w) (r a) (r f) (r z) (r g) (xs 0) (xs 1))
    hExists (.equal Y O)
  intro l Δ r xs hZ1 lift he
  move_facts lift with [hw => hw1, ha => ha1 : numeral_rename, hf => hf1 : numeral_rename, hz => hz1 : empty_rename,
    hg => hg1 : numeral_rename, hn => hn1 : PureQuotationSyntax.formula_rename,
    hq => hq1 : PureQuotationSyntax.formula_rename]
  have hValue := NativeFormulaQuotationValue.at_candidate hZ1 F σ τ (r w) (xs 0) (xs 1)
    (r a) (r f) (r z) (r g) (r N) (r Q) hw1
    (of_eq (congrArg (numeral · (r a)) (context_length _).symm) ha1)
    (of_eq (congrArg (numeral · (r f)) (context_length _).symm) hf1) hz1
    (of_eq (congrArg (numeral · (r g)) (context_length _).symm) hg1) he hn1 hq1
  refine at_paths hZ1 s (r w) (r a) (r f) (r z) (r g) (r b) (xs 0) (xs 1) (r B) (r L)
    (r D) (r V) (r N) (r Q) (r Y) (r O) hw1 ha1 hf1 he ?_ (.conjL hValue)
    (of_eq (mixed_rename w B L z g z b Q Y r) (lift h2))
    (of_eq (mixed_rename w D V a f z b N O r) (lift h3))
  intro bound j
  exact of_eq (by rw [route_rename]; cases bound <;> rfl) (lift (hr bound j))

private theorem mixed_routed_leaf {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (s : SlotRouting)
    (F : PureSyntaxQuotation.Fm (fo_bound_context s.bound) (fo_bound_context s.free))
    (w a f z g b B L D V N Q O : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral s.bound a))
    (hf : Derives Γ (numeral s.free f)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (numeral s.target g))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hn : Derives Γ (PureQuotationSyntax.formula F w N))
    (hq : Derives Γ (PureQuotationSyntax.formula (F.substituteMapped s.boundMap s.freeMap) w Q))
    (hr : ∀ bound (j : Fin (s.width bound)),
      Derives Γ (route j.val (s.destination bound j).val w (SyntaxIndexMapSyntax.selectMap bound D V) L))
    (hDirect : Derives Γ (mixed w D V a f z b N O)) : Derives Γ (mixed w B L z g z b Q O) := by
  let quoted := F.substituteMapped s.boundMap s.freeMap
  have hType := PureQuotationFormulaTyping.formula_type hZ quoted w z g Q hw hz
    (of_eq (congrArg (numeral · g) (context_length _).symm) hg) hq
  have hExists := SyntaxMixedFormulaOutputInduction.actual_exists hZ w B L z g z b Q hw (.conjI hType hm)
  apply eliminate_objects hZ 1 (fun r xs => mixed (r w) (r B) (r L) (r z) (r g) (r z) (r b) (r Q) (xs 0))
    hExists (mixed w B L z g z b Q O)
  intro l Δ r xs hZ1 lift hY
  have hEq := align_routed_leaf hZ1 s F (r w) (r a) (r f) (r z) (r g) (r b) (r B) (r L)
    (r D) (r V) (r N) (r Q) (xs 0) (r O) (of_eq (omega_rename w r) (lift hw))
    (of_eq (numeral_rename s.bound a r) (lift ha)) (of_eq (numeral_rename s.free f r) (lift hf))
    (of_eq (empty_rename z r) (lift hz)) (of_eq (numeral_rename s.target g r) (lift hg))
    (of_eq (PureQuotationSyntax.formula_rename F w N r) (lift hn))
    (of_eq (PureQuotationSyntax.formula_rename quoted w Q r) (lift hq))
    (fun bound j => of_eq (by rw [route_rename]; cases bound <;> rfl) (lift (hr bound j)))
    hY (of_eq (mixed_rename w D V a f z b N O r) (lift hDirect))
  exact of_eq (mixed_rename w B L z g z b Q O r).symm
    (SyntaxMixedFormulaJudgmentSubst.subst_q (r w) (r B) (r L) (r z) (r g) (r z) (r b) (r Q)
      (xs 0) (r O) hEq hY)

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

attribute [local irreducible] SyntaxMixedFormulaJudgmentSyntax.substituted
  InternalProofBackground.implication ForcingProofContext.layoutData

private abbrev congruenceQuote {n : Nat} (F : Formula n) :
    PureSyntaxQuotation.Fm [] (fo_bound_context n) :=
  Syntax.formula (fun i => .fvar (fo_bound_variable i)) F

private def variableRouting {n k g} (bd : Fin n → Fin g) (fr : Fin k → Fin g) : SlotRouting :=
  ⟨n, k, g, bd, fr,
    ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (bd i))),
    ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (fr i))),
    ForcingRelationSource.mapping_at _, ForcingRelationSource.mapping_at _⟩

/-- Place the two variable contexts of a mixed quotation in one free context. -/
def routedQuote {n k g} (bd : Fin n → Fin g) (fr : Fin k → Fin g)
    (F : PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context k)) : PureSyntaxQuotation.Fm [] (fo_bound_context g) :=
  F.substituteMapped (variableRouting bd fr).boundMap (variableRouting bd fr).freeMap

theorem routed_formula {d n k g} (bd : Fin n → Fin g) (fr : Fin k → Fin g)
    (roles : Fin d → Syntax.Tm (fo_bound_context n) (fo_bound_context k)) (F : Formula d) :
    routedQuote bd fr (Syntax.formula roles F) = Syntax.formula (fun i => (roles i).substituteMapped
      (ForcingRelationSource.mapping (fun t => .fvar (fo_bound_variable (bd t))))
      (ForcingRelationSource.mapping (fun t => .fvar (fo_bound_variable (fr t))))) F :=
  Syntax.substitute _ _ _ _

/-- Compare against an actual flat query when the common term list has
already been built by the caller. -/
theorem compare_at_flat_assignment {m n k g} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (bd : Fin n → Fin g) (fr : Fin k → Fin g)
    (F : PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context k))
    {w z b a f width emptyArgs flat D S raw code result value : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (ha : Derives Γ (numeral n a)) (hf : Derives Γ (numeral k f)) (hWidth : Derives Γ (numeral g width))
    (bound : ∀ i, Derives Γ (route i.val (bd i).val w D flat))
    (free : ∀ i, Derives Γ (route i.val (fr i).val w S flat))
    (source : Derives Γ (PureQuotationSyntax.formula F w raw))
    (target : Derives Γ (PureQuotationSyntax.formula (routedQuote bd fr F) w code))
    (query : Derives Γ (mixed w D S a f z b raw result))
    (atFlat : Derives Γ (mixed w emptyArgs flat z width z b code value)) :
    Derives Γ (.equal value result) := by
  refine align_routed_leaf zf (variableRouting bd fr) F _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hw ha hf hz hWidth source target ?_ atFlat query
  intro which i
  cases which
  · exact free i
  · exact bound i

private abbrev atomicFlatRouting (k : Nat) : SlotRouting :=
  let bound := fun i : Fin 2 => i.castLE (Nat.le_add_left 2 (k+2))
  let free := fun i : Fin (k+2) => i.addNat 2
  ⟨2, k+2, k+4, bound, free,
    ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (bound i))),
    ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (free i))),
    ForcingRelationSource.mapping_at _, ForcingRelationSource.mapping_at _⟩

theorem route_compose {m} {Γ : Context m} (zf : ZFContext.Evidence Γ) {w D E L : Fin m} {i j k : Nat}
    (hw : Derives Γ (omega w)) (first : Derives Γ (route i j w D E)) (last : Derives Γ (route j k w E L)) :
    Derives Γ (route i k w D L) := by
  refine eliminate_objects zf 1 (fun r v => (Formula.mem (v 0) (r w)).conj (numeral j (v 0)))
    (SyntaxNumerals.exists_numeral zf j w hw) _ ?_
  intro l Δ r v zf₁ move middle
  apply of_eq (route_rename _ _ _ _ _ r).symm
  apply intro_route zf₁
  intro d Θ s src dst value _ up hs hd read
  let e := s ∘ r
  have pass {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (up (move h))
  have mid := of_eq (numeral_rename _ _ s) (up (.conjR middle))
  exact use_route _ _ _ _ _ _ _ _ (of_eq (route_rename _ _ _ _ _ e) (pass last)) mid hd
    (use_route _ _ _ _ _ _ _ _ (of_eq (route_rename _ _ _ _ _ e) (pass first)) hs mid read)

/-- In the original term forest the right operand precedes the left operand.
The parameter, carrier and selected-condition slots follow those two terms. -/
def atomicFlatRename (k : Nat) : Fin (k+4) → Fin (k+4) :=
  let slots := atomicFlatRouting k
  Fin.lastCases (slots.boundSlot 0) (Fin.lastCases (slots.boundSlot 1) slots.freeSlot)

theorem atomicFlatRename_base {k : Nat} (i : Fin (k+2)) :
    atomicFlatRename k i.castSucc.castSucc = i.addNat 2 := by
  simp only [atomicFlatRename, Fin.lastCases_castSucc] <;> rfl

private theorem atomicFlat_transport {k : Nat} (F : Formula (k+4)) :
    let s := atomicFlatRouting k
    (Syntax.formula (ForcingAtomicCode.sourceRoles k) F).substituteMapped s.boundMap s.freeMap =
      congruenceQuote (F.rename (atomicFlatRename k)) := by
  dsimp only [atomicFlatRouting]
  rw [Syntax.substitute, congruenceQuote, Syntax.rename]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [ForcingAtomicCode.sourceRoles, atomicFlatRename, Fin.lastCases_last,
      YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
    exact ForcingRelationSource.mapping_at _ (0 : Fin 2)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [ForcingAtomicCode.sourceRoles, atomicFlatRename, Fin.lastCases_castSucc,
        Fin.lastCases_last, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
      exact ForcingRelationSource.mapping_at _ (1 : Fin 2)
    · simp only [ForcingAtomicCode.sourceRoles, atomicFlatRename, Fin.lastCases_castSucc,
        YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]

def AtomicSuffix {m : Nat} (Γ : Context m) (k : Nat) (w S L : Fin m) : Prop :=
  ∀ i : Fin (k+2), Derives Γ (route i.val (i.val+2) w S L)

theorem AtomicSuffix.map {m l k : Nat} {Γ : Context m} {Δ : Context l} {w S L : Fin m}
    (routes : AtomicSuffix Γ k w S L) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) : AtomicSuffix Δ k (r w) (r S) (r L) :=
  fun i => of_eq (route_rename _ _ _ _ _ r) (carry (routes i))

def AtomicOperands {m : Nat} (Γ : Context m) (w D L : Fin m) : Prop :=
  ∀ i : Fin 2, Derives Γ (route i.val i.val w D L)

theorem AtomicOperands.map {m l : Nat} {Γ : Context m} {Δ : Context l} {w D L : Fin m}
    (operands : AtomicOperands Γ w D L) (r : Fin m → Fin l)
    (carry : ∀ {F}, Derives Γ F → Derives Δ (F.rename r)) : AtomicOperands Δ (r w) (r D) (r L) :=
  fun i => of_eq (route_rename _ _ _ _ _ r) (carry (operands i))

/-- The actual two-argument term list and the flat list name the same
substitution for any source formula with the atomic template's slot order. -/
theorem flatten_atomic_template_query {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Formula (k+4)) (w t f z g b B L D S N C Q : Fin m)
    (hw : Derives Γ (omega w)) (ht : Derives Γ (numeral 2 t))
    (hf : Derives Γ (numeral (k+2) f)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (numeral (k+4) g))
    (args : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (routes : AtomicSuffix Γ k w S L) (operands : AtomicOperands Γ w D L)
    (quote : Derives Γ (PureQuotationSyntax.formula (Syntax.formula (ForcingAtomicCode.sourceRoles k) F) w N))
    (flat : Derives Γ (PureQuotationSyntax.formula (congruenceQuote (F.rename (atomicFlatRename k))) w C))
    (direct : Derives Γ (mixed w D S t f z b N Q)) : Derives Γ (mixed w B L z g z b C Q) := by
  let slots := atomicFlatRouting k
  refine mixed_routed_leaf hZ slots _ w t f z g b B L D S N C Q hw ht hf hz hg args quote
    (of_eq (congrArg (fun T => PureQuotationSyntax.formula T w C) (atomicFlat_transport F).symm) flat)
    ?_ direct
  intro bound i
  cases bound
  · exact routes i
  · exact operands i

theorem reindex_free_query {k width m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Formula (k+2)) (dest : Fin (k+2) → Fin width) (w z f g b B S L N C Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f)) (hg : Derives Γ (numeral width g))
    (routes : ∀ i, Derives Γ (route i.val (dest i).val w S L))
    (oldQuote : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source F) w N))
    (newQuote : Derives Γ (PureQuotationSyntax.formula (congruenceQuote (F.rename dest)) w C))
    (oldAt : Derives Γ (mixed w B S z f z b N Q))
    (newAt : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L)) :
    Derives Γ (mixed w B L z g z b C Q) := by
  let terms : Fin (k+2) → Syntax.Tm [] (fo_bound_context width) := fun i => .fvar (fo_bound_variable (dest i))
  let s : SlotRouting := ⟨0, k+2, width, Fin.elim0, dest, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping terms, (fun i => i.elim0), ForcingRelationSource.mapping_at _⟩
  have transport : (ForcingRelationSource.source F).substituteMapped s.boundMap s.freeMap =
      congruenceQuote (F.rename dest) := by
    rw [congruenceQuote, Syntax.rename]
    exact ForcingRelationSource.source_substitute F terms
  refine mixed_routed_leaf hZ s (ForcingRelationSource.source F) w z f z g b B L B S N C Q hw
    hz hf hz hg newAt oldQuote (of_eq (congrArg (fun G => PureQuotationSyntax.formula G w C) transport.symm) newQuote)
    ?_ oldAt
  intro bound i
  cases bound
  · exact routes i
  · exact i.elim0

/-- The existing free slots follow the two prefixed operands in the actual
atom table. A query on those slots keeps the same output code. -/
theorem atomic_suffix_query {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Formula (k+2)) (w z f g b B S L N C Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f)) (hg : Derives Γ (numeral (k+4) g))
    (routes : AtomicSuffix Γ k w S L)
    (oldQuote : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source F) w N))
    (newQuote : Derives Γ (PureQuotationSyntax.formula (congruenceQuote (F.rename (fun i => i.addNat 2))) w C))
    (oldAt : Derives Γ (mixed w B S z f z b N Q))
    (newAt : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L)) :
    Derives Γ (mixed w B L z g z b C Q) :=
  reindex_free_query hZ F (fun i => i.addNat 2) w z f g b B S L N C Q
    hw hz hf hg routes oldQuote newQuote oldAt newAt

/-- Read the two operand images from the actual atom execution and prefix
them to its unchanged free table. The flat quotation substitutes to the
same query code, by the existing internal routing and substitution uniqueness. -/
theorem with_flat_atomic_query {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w a f z b D S x y Q B : Fin m) (row : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hB : Derives Γ (termList w z z b B))
    (run : Derives Γ (ForcingAtomicMono.directData equality R w a f z b D S x y Q row))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g L N : Fin l), ZFContext.Evidence Δ →
      (∀ {J : Formula m}, Derives Γ J → Derives Δ (J.rename r)) →
      Derives Δ (numeral (k+4) g) → Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) →
      AtomicSuffix Δ k (r w) (r S) L →
      AtomicOperands Δ (r w) (r (row 4)) L →
      Derives Δ (PureQuotationSyntax.formula
        (congruenceQuote ((ForcingAtomicCode.sourceTemplate equality R).rename (atomicFlatRename k))) (r w) N) →
      Derives Δ (mixed (r w) (r B) L (r z) g (r z) (r b) N (r Q)) → Derives Δ (out.rename r)) : Derives Γ out := by
  have hTwo := Derives.conjL run
  have hAtom := Derives.conjL (.conjR run)
  have hX := Derives.conjL (.conjR (.conjR run))
  have hY := Derives.conjL (.conjR (.conjR (.conjR run)))
  have hPair := Derives.conjL (.conjR (.conjR (.conjR (.conjR run))))
  have hAt := Derives.conjR (.conjR (.conjR (.conjR (.conjR run))))
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ hAt)
  let terms : Fin 2 → Fin m := SyntaxAtomSyntax.two (row 3) (row 2)
  refine with_prefix hZ w z b f S (List.ofFn terms) hw (.conjR tables) ?_ out ?_
  · intro term atTerms
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp atTerms
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun t => Fin.elim0 t) j) i
    · exact SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _ hY
    · exact SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _ hX
  intro l Δ r g L hZ₁ carry pref
  have omega₁ := of_eq (omega_rename _ r) (carry hw)
  have width : Derives Δ (numeral (k+4) g) := by
    simpa only [List.length_map, List.length_ofFn] using pref.length_numeral
      (of_eq (numeral_rename _ _ r) (carry hf))
  have args : Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) :=
    .conjI (of_eq (termList_rename _ _ _ _ _ r) (carry hB)) pref.typed
  let F := ForcingAtomicCode.template equality R
  let A := congruenceQuote ((ForcingAtomicCode.sourceTemplate equality R).rename (atomicFlatRename k))
  refine ProjectCompilerQuotation.eliminate_quotations hZ₁ 1 (fun _ => PureSyntaxQuotation.formulaTree A)
    (r w) omega₁ (out.rename r) ?_
  intro l₁ Δ₁ t codes hZ₂ move quotes
  let e := t ∘ r
  have pass {J : Formula m} (p : Derives Γ J) : Derives Δ₁ (J.rename e) :=
    of_eq (rename_comp J r t) (move (carry p))
  have omega₂ := of_eq (omega_rename _ e) (pass hw)
  move_facts move with [args => args₂ : SyntaxMixedImageCodeSyntax.termLists_rename, width => width₂ : numeral_rename]
  have routes : AtomicSuffix Δ₁ k (e w) (e S) (t L) := fun i =>
    of_eq (route_rename _ _ _ _ _ t) (move (route_tail hZ₁ omega₁ pref i.val))
  have operands : AtomicOperands Δ₁ (e w) (e (row 4)) (t L) := by
    intro i
    let p : Fin ((List.ofFn terms).map r).length := Fin.cast (by simp) i
    have same : (r ∘ terms) i = ((List.ofFn terms).map r)[p] := by
      simp only [Fin.getElem_fin, p, Fin.val_cast, List.getElem_map, List.getElem_ofFn, Function.comp_apply]
    have pair := of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (carry hPair)
    have h := route_forest hZ₁ omega₁ pref i p (r (row 4)) (r ∘ terms) same pair
    simpa only [e, p, Fin.val_cast, Function.comp_apply] using of_eq (route_rename _ _ _ _ _ t) (move h)
  have actual := flatten_atomic_template_query hZ₂ (ForcingAtomicCode.sourceTemplate equality R)
    (e w) (e (row 0)) (e f) (e z) (t g) (e b)
    (e B) (t L) (e (row 4)) (e S) (e (row 1)) (codes 0) (e Q) omega₂
    (of_eq (numeral_rename _ _ e) (pass hTwo)) (of_eq (numeral_rename _ _ e) (pass hf))
    (of_eq (empty_rename _ e) (pass hz)) width₂ args₂ routes operands
    (of_eq (congrArg (fun T => PureQuotationSyntax.formula T (e w) (e (row 1)))
      (ForcingAtomicCode.template_as_source equality R))
      (of_eq (PureQuotationSyntax.formula_rename F _ _ e) (pass hAtom))) (quotes 0)
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (pass hAt))
  exact of_eq (rename_comp out r t).symm (use e (t g) (t L) (codes 0) hZ₂ pass width₂ args₂
    routes operands (quotes 0) actual)

private theorem name_args_base_field {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w f j z b S I Name Whole Graph Args i value : Fin m) (index : Fin k)
    (hData : Derives Γ (ForcingExistDomainImages.data k w f j z b S I Name Whole Graph Args))
    (hi : Derives Γ (numeral index.val i)) :
    Derives Γ ((field w Args i value).iff (field w S i value)) := by
  have inp := Derives.conjL hData
  have hI := Derives.conjL (.conjR inp)
  have hj := Derives.conjL (.conjR (.conjR inp))
  have ne := SyntaxNumerals.different hZ index.val k (Nat.ne_of_lt index.isLt) i I hi hI
  have hiIn := SyntaxNumerals.less hZ index.val (k+1) (Nat.lt_succ_of_lt index.isLt) i j hi hj
  have fields := ForcingExistDomainImages.field_iff hZ w f j z b S I Name Whole Graph Args i value hData hiIn
  apply Derives.conjI
  · apply Derives.impI
    have choice := Derives.impE (add (.conjL fields) _) (.hyp (Or.inl rfl))
    exact .disjE choice (.botE (.impE (add (add ne _) _) (.conjL (.hyp (Or.inl rfl)))))
      (.conjR (.hyp (Or.inl rfl)))
  · apply Derives.impI
    exact .impE (add (.conjR fields) _) (.disjR (.conjI (add ne _) (.hyp (Or.inl rfl))))

/-- The domain arguments share the ground parameters and use one actual
operand in their final slot. Retain their original proof-query output. -/
theorem atomic_domain_query {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Formula (k+1)) (operand : Fin 2) (terms : Fin 2 → Fin m)
    (w z f j g b B Base Selected L D I Whole Graph Args condition N C Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hg : Derives Γ (numeral (k+4) g))
    (suffix : AtomicSuffix Γ k w Selected L) (operands : AtomicOperands Γ w D L)
    (forest : Derives Γ (SyntaxForestSyntax.forest 2 w terms D))
    (args : Derives Γ (ForcingExistDomainImages.data k w f j z b Base I (terms operand) Whole Graph Args))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j condition Selected))
    (oldQuote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source F) w N))
    (newQuote : Derives Γ (PureQuotationSyntax.formula (congruenceQuote (F.rename
      (Fin.lastCases (operand.castLE (by omega)) (fun i : Fin k => i.castSucc.castSucc.addNat 2)))) w C))
    (oldAt : Derives Γ (mixed w B Args z j z b N Q))
    (newTables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L)) :
    Derives Γ (mixed w B L z g z b C Q) := by
  let dest : Fin (k+1) → Fin (k+4) :=
    Fin.lastCases (operand.castLE (by omega)) (fun i : Fin k => i.castSucc.castSucc.addNat 2)
  let image : Fin (k+1) → Syntax.Tm [] (fo_bound_context (k+4)) := fun i => .fvar (fo_bound_variable (dest i))
  let s : SlotRouting := ⟨0, k+1, k+4, Fin.elim0, dest, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping image, (fun i => i.elim0), ForcingRelationSource.mapping_at _⟩
  have shape : (ForcingExistDomainSource.source F).substituteMapped s.boundMap s.freeMap =
      congruenceQuote (F.rename dest) := by
    rw [ForcingExistDomainSource.source, congruenceQuote, Syntax.substitute, Syntax.rename]
    exact congrArg (fun ι => Syntax.formula ι F) (funext (ForcingRelationSource.mapping_at image))
  have hj := Derives.conjL (.conjR (.conjR (.conjL args)))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjL args))))
  refine mixed_routed_leaf hZ s (ForcingExistDomainSource.source F) w z j z g b B L B Args N C Q hw
    hz hj hz hg newTables oldQuote (of_eq (congrArg (fun K => PureQuotationSyntax.formula K w C) shape.symm) newQuote)
    ?_ oldAt
  have freeRoute (i : Fin (k+1)) : Derives Γ (route i.val (dest i).val w Args L) := by
    refine Fin.lastCases ?_ (fun parameter => ?_) i
    · simp only [dest, Fin.lastCases_last, Fin.val_last]
      change Derives Γ (route k operand.val w Args L)
      apply intro_route hZ k operand.val w Args L
      intro l Δ r src dst value hZ₁ carry atSrc atDst lookup
      move_facts carry with [args => args₁ : ForcingExistDomainImages.data_rename, hj => hj₁ : numeral_rename,
        hw => hw₁]
      have sameIdx := SyntaxNumerals.unique hZ₁ k src (r I) atSrc (.conjL (.conjR (.conjL args₁)))
      have srcIn := SyntaxNumerals.less hZ₁ k (k+1) (Nat.lt_succ_self k) src (r j) atSrc hj₁
      have options := Derives.impE (.conjL (ForcingExistDomainImages.field_iff hZ₁
        (r w) (r f) (r j) (r z) (r b) (r Base) (r I) (r (terms operand)) (r Whole) (r Graph) (r Args)
        src value args₁ srcIn)) lookup
      have sameTerm : Derives Δ (.equal value (r (terms operand))) :=
        .disjE options (.conjR (.hyp (Or.inl rfl)))
          (.botE (.impE (.conjL (.hyp (Or.inl rfl))) (add sameIdx _)))
      have atOperand := Derives.impE (.conjR (SyntaxForestFieldValues.field_at hZ₁ 2 (r w) (r ∘ terms)
        (r D) operand dst value hw₁ (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (carry forest)) atDst)) sameTerm
      exact use_route _ _ (r w) (r D) (r L) dst dst value ((operands.map r carry) operand) atDst atDst atOperand
    · simp only [dest, Fin.lastCases_castSucc, Fin.val_castSucc, Fin.val_addNat]
      apply intro_route hZ parameter.val (parameter.val+2) w Args L
      intro l Δ r src dst value hZ₁ carry atSrc atDst lookup
      have args₁ := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (carry args)
      have oldField := Derives.impE (.conjL (name_args_base_field hZ₁ (r w) (r f) (r j) (r z) (r b)
        (r Base) (r I) (r (terms operand)) (r Whole) (r Graph) (r Args) src value parameter args₁ atSrc)) lookup
      move_facts carry with [hf => hf₁ : numeral_rename, hj => hj₁ : numeral_rename]
      have srcIn := SyntaxNumerals.less hZ₁ parameter.val (k+2) (by omega) src (r f) atSrc hf₁
      have different := SyntaxNumerals.different hZ₁ parameter.val (k+1) (by omega) src (r j) atSrc hj₁
      have update := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (carry updated)
      have sameField := Derives.impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b)
        (r Base) (r j) (r condition) (r Selected) src value update srcIn)) (.disjR (.conjI different oldField))
      exact use_route _ _ (r w) (r Selected) (r L) src dst value
        ((suffix.map r carry) parameter.castSucc.castSucc) atSrc atDst sameField
  intro bound i
  cases bound
  · exact freeRoute i
  · exact i.elim0


/-- Redirect the original carrier slot to a ground parameter carrying the
same term in the actual base table. The condition replacement preserves both. -/
theorem carrier_query_on_ground_slot {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Source.Formula (k+2)) (index : Fin k)
    (w z f j b S B condition Selected i c term N C Q : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hj : Derives Γ (numeral (k+1) j)) (hi : Derives Γ (numeral index.val i)) (hc : Derives Γ (numeral k c))
    (ground : Derives Γ (field w S i term)) (carrier : Derives Γ (field w S c term))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b S j condition Selected))
    (hN : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source F) w N))
    (hC : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source
      (F.rename (fun t => if t.val = k then index.castSucc.castSucc else t))) w C))
    (query : Derives Γ (mixed w B Selected z f z b N Q)) :
    Derives Γ (mixed w B Selected z f z b C Q) := by
  let dest : Fin (k+2) → Fin (k+2) := fun t => if t.val = k then index.castSucc.castSucc else t
  let terms : Fin (k+2) → Syntax.Tm [] (fo_bound_context (k+2)) := fun t => .fvar (fo_bound_variable t)
  let routing : SlotRouting := ⟨0, k+2, k+2, Fin.elim0, dest, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (terms ∘ dest), (fun t => t.elim0), ForcingRelationSource.mapping_at _⟩
  have transport : (ForcingRelationSource.source F).substituteMapped routing.boundMap routing.freeMap =
      ForcingRelationSource.source (F.rename dest) := by
    rw [ForcingRelationSource.source_substitute, ForcingRelationSource.source, Syntax.rename]
    rfl
  have lists := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w B Selected z f z b N Q hw query)
  refine mixed_routed_leaf hZ routing (ForcingRelationSource.source F) w z f z f b B Selected B Selected N C Q hw
    hz hf hz hf lists hN (of_eq (congrArg (fun form => PureQuotationSyntax.formula form w C) transport.symm) hC) ?_ query
  intro bound slot
  cases bound
  · change Derives Γ (route slot.val (dest slot).val w Selected Selected)
    by_cases isCarrier : slot.val = k
    · simp only [dest, isCarrier, ↓reduceIte, Fin.val_castSucc]
      refine intro_route hZ k index.val w Selected Selected ?_
      intro l Δ r source target value hZ1 lift numSource numTarget lookup
      move_facts lift with [updated => update : ForcingReflexiveImages.replacement_rename,
        hf => hWidth : numeral_rename, hj => last : numeral_rename]
      have preserve (n : Nat) (hn : n < k+1) (ix : Fin l) (hNum : Derives Δ (numeral n ix))
          (hField : Derives Δ (field (r w) (r S) ix (r term))) : Derives Δ (field (r w) (r Selected) ix (r term)) := by
        have hMem := SyntaxNumerals.less hZ1 n (k+2) (by omega) ix (r f) hNum hWidth
        have hNe := SyntaxNumerals.different hZ1 n (k+1) (Nat.ne_of_lt hn) ix (r j) hNum last
        exact .impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b)
          (r S) (r j) (r condition) (r Selected) ix (r term) update hMem)) (.disjR (.conjI hNe hField))
      move_facts lift with [hc => numCarrier : numeral_rename, hi => numGround : numeral_rename]
      have atSource := preserve k (by omega) source numSource
        (StructuralListFieldSyntax.index_subst (r w) (r S) (r c) source (r term)
          (SyntaxNumerals.unique hZ1 k (r c) source numCarrier numSource)
          (of_eq (field_rename _ _ _ _ r) (lift carrier)))
      have atTarget := preserve index.val (by have := index.isLt; omega) target numTarget
        (StructuralListFieldSyntax.index_subst (r w) (r S) (r i) target (r term)
          (SyntaxNumerals.unique hZ1 index.val (r i) target numGround numTarget)
          (of_eq (field_rename _ _ _ _ r) (lift ground)))
      have same := StructuralListFieldValues.unique hZ1 (r w) (r Selected) source (r term) value
        (of_eq (omega_rename _ r) (lift hw))
        (SyntaxNumerals.range hZ1 k (r w) source (of_eq (omega_rename _ r) (lift hw)) numSource) atSource lookup
      exact StructuralListFieldSyntax.output_subst (r w) (r Selected) target (r term) value same atTarget
    · simp only [dest, isCarrier, ↓reduceIte]
      apply intro_route hZ slot.val slot.val w Selected Selected
      intro l Δ r source target value hZ1 _ hSource hTarget hLookup
      exact StructuralListFieldSyntax.index_subst (r w) (r Selected) source target value
        (SyntaxNumerals.unique hZ1 slot.val source target hSource hTarget) hLookup
  · exact Fin.elim0 slot

end PPAC.Migration.ForcingAtomicMonoImages
