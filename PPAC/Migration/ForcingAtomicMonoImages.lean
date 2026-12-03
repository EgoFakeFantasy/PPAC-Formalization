import PPAC.Migration.ForcingAtomicMonoTemplate
import PPAC.Migration.ForcingAtomicMono
import PPAC.Migration.ForcingAtomicLaws
import PPAC.Migration.ForcingBasicSetAxioms
import PPAC.Migration.ForcingRawModalBody
import PPAC.Migration.ForcingRelationWeakening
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
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hh1 := of_eq (SyntaxTermSyntax.term_rename w z b h r) (lift hh)
  have hl1 := of_eq (termList_rename w a z b L r) (lift hl)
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

theorem route_rename {m l} (src dst : Nat) (w D L : Fin m) (r : Fin m → Fin l) :
    (route src dst w D L).rename r = route src dst (r w) (r D) (r L) := by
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

-- Preserve the old term list and expose every supplied head in its
-- actual position of the new list.
theorem with_fixed_term_prefix {m n k} {Γ : Context m} {w z b size prior : Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (width : Derives Γ (numeral k size))
    (args : Derives Γ (termList w size z b prior))
    (head : Fin n → Fin m) (typedHead : ∀ i, Derives Γ (SyntaxTermSyntax.term w z b (head i)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a L : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (numeral (k+n) a) → Derives Δ (termList (r w) a (r z) (r b) L) →
      (∀ (i : Fin n) (p : Fin l), Derives Δ (numeral i.val p) → Derives Δ (field (r w) L p (r (head i)))) →
      (∀ i : Fin k, Derives Δ (route i.val (i.val+n) (r w) (r prior) L)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_prefix zf w z b size prior (List.ofFn head) hw args ?_ out ?_
  · intro h member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact typedHead i
  intro l Δ r a L zf₁ move prefix_
  have wt := of_eq (omega_rename _ r) (move hw)
  have len : ((List.ofFn head).map r).length = n := by simp only [List.length_map, List.length_ofFn]
  have sizeAt := prefix_.length_numeral (of_eq (numeral_rename _ _ r) (move width))
  refine use r a L zf₁ move (len ▸ sizeAt) prefix_.typed ?_ ?_
  · intro i p numer
    let j := Fin.cast len.symm i
    simpa only [j, Fin.val_cast, Fin.getElem_fin, List.getElem_map, List.getElem_ofFn] using
      prefix_.front zf₁ wt j p numer
  · intro i
    simpa only [len] using route_tail zf₁ wt prefix_ i.val

/-- Extend the actual raised challenge table by the same filtered name
and pair that occur in the membership proof. -/
theorem with_pair_prefix_assignment {m} {Γ : Context m} {w z b width prior pair filtered one : Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (h1 : Derives Γ (SyntaxNumeralSyntax.numeral 1 one))
    (h48 : Derives Γ (SyntaxNumeralSyntax.numeral 48 width))
    (args : Derives Γ (SyntaxMixedImageCodeSyntax.termList w width z b prior))
    (pairType : Derives Γ (SyntaxTermSyntax.term w z b pair))
    (filterType : Derives Γ (SyntaxTermSyntax.term w z b filtered))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (size flat : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (SyntaxNumeralSyntax.numeral 50 size) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termList (r w) size (r z) (r b) flat) →
      Derives Δ (StructuralListFieldSyntax.field (r w) flat (r z) (r filtered)) →
      Derives Δ (StructuralListFieldSyntax.field (r w) flat (r one) (r pair)) →
      (∀ i : Fin 48, Derives Δ (route i.val (i.val+2) (r w) (r prior) flat)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_prefix zf w z b width prior [filtered, pair] hw args ?_ out ?_
  · intro term atHead
    simp only [List.mem_cons, List.not_mem_nil, or_false] at atHead
    rcases atHead with rfl | rfl
    · exact filterType
    · exact pairType
  intro l Δ r size flat zf₁ move pref
  have omega' := of_eq (omega_rename _ r) (move hw)
  have zero := of_eq (empty_rename _ r) (move hz)
  have one' := of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h1)
  have length := pref.length_numeral (of_eq (SyntaxNumeralSyntax.numeral_rename _ _ r) (move h48))
  exact use r size flat zf₁ move length pref.typed
    (pref.front zf₁ omega' ⟨0, by simp⟩ (r z) zero)
    (pref.front zf₁ omega' ⟨1, by simp⟩ (r one) one')
    (fun i => route_tail zf₁ omega' pref i.val)

private theorem route_head {m} {Γ : Context m} {w z b f S g L : Fin m} {xs : List (Fin m)}
    (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (pref : Prefix Γ w z b f S xs g L) (j : Nat) (p : Fin xs.length) (D i0 : Fin m)
    (hi0 : Derives Γ (numeral j i0)) (hv0 : Derives Γ (field w D i0 xs[p])) :
    Derives Γ (route j p.val w D L) := by
  apply intro_route hZ j p.val w D L
  intro l Δ r i index v hZ1 lift hi hp hv
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hi1 := of_eq (numeral_rename j i0 r) (lift hi0)
  have eq := SyntaxNumerals.unique hZ1 j (r i0) i hi1 hi
  have hOld := StructuralListFieldSyntax.index_subst (r w) (r D) (r i0) i (r xs[p]) eq
    (of_eq (field_rename w D i0 xs[p] r) (lift hv0))
  have hvEq := StructuralListFieldValues.unique hZ1 (r w) (r D) i (r xs[p]) v hw1
    (SyntaxNumerals.range hZ1 j (r w) i hw1 hi) hOld hv
  let p' : Fin (xs.map r).length := Fin.cast (List.length_map r).symm p
  have hFront := Prefix.front hZ1 hw1 (pref.map r lift) p' index hp
  have hNew : Derives Δ (field (r w) (r L) index (r xs[p])) :=
    of_eq (congrArg (field (r w) (r L) index) (List.getElem_map r)) hFront
  exact StructuralListFieldSyntax.output_subst (r w) (r L) index (r xs[p]) v hvEq hNew

private theorem route_overwrite_tail {k m} {Γ : Context m} {w z b f S g L : Fin m} {xs : List (Fin m)}
    (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (pref : Prefix Γ w z b f S xs g L) (j : Fin (k+2)) (hj : j.val ≠ k+1) (J h V : Fin m)
    (hf : Derives Γ (numeral (k+2) f)) (hJ : Derives Γ (numeral (k+1) J))
    (hV : Derives Γ (ForcingReflexiveImages.replacement w f z b S J h V)) :
    Derives Γ (route j.val (j.val+xs.length) w V L) := by
  apply intro_route hZ j.val (j.val+xs.length) w V L
  intro l Δ r i p v hZ1 lift hi hp hv
  have hf1 := of_eq (numeral_rename (k+2) f r) (lift hf)
  have hJ1 := of_eq (numeral_rename (k+1) J r) (lift hJ)
  have hV1 := of_eq (ForcingReflexiveImages.replacement_rename w f z b S J h V r) (lift hV)
  have hDiff := SyntaxNumerals.different hZ1 j.val (k+1) hj i (r J) hi hJ1
  have hChoice := Derives.impE (.conjL (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b)
    (r S) (r J) (r h) (r V) i v hV1 (SyntaxNumeralMembers.index_member hZ1 (k+2) j (r f) i hf1 hi))) hv
  have hRoute := of_eq (route_rename j.val (j.val+xs.length) w S L r) (lift (route_tail hZ hw pref j.val))
  apply Derives.disjE hChoice
  · exact .botE (.impE (add hDiff _) (.conjL (.hyp (Or.inl rfl))))
  · exact use_route j.val (j.val+xs.length) (r w) (r S) (r L) i p v
      (add hRoute _) (add hi _) (add hp _) (.conjR (.hyp (Or.inl rfl)))

private theorem route_overwrite_head {k m} {Γ : Context m} {w z b f S g L : Fin m} {xs : List (Fin m)}
    (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (pref : Prefix Γ w z b f S xs g L) (p : Fin xs.length) (J V : Fin m)
    (hf : Derives Γ (numeral (k+2) f)) (hJ : Derives Γ (numeral (k+1) J))
    (hV : Derives Γ (ForcingReflexiveImages.replacement w f z b S J xs[p] V)) :
    Derives Γ (route (k+1) p.val w V L) := by
  have hi := SyntaxNumeralMembers.index_member hZ (k+2) (Fin.last (k+1)) f J hf hJ
  have hField := Derives.impE (.conjR (ForcingReflexiveImages.field_iff w f z b S J xs[p] V J xs[p] hV hi))
    (.disjL (.conjI (.eqRefl J) (.eqRefl xs[p])))
  exact route_head hZ hw pref (k+1) p V J hJ hField

private theorem route_forest {m n} {Γ : Context m} {w z b f S g L : Fin m} {xs : List (Fin m)}
    (hZ : ZFContext.Evidence Γ) (hw : Derives Γ (omega w))
    (pref : Prefix Γ w z b f S xs g L) (j : Fin n) (p : Fin xs.length) (D : Fin m) (terms : Fin n → Fin m)
    (same : terms j = xs[p]) (hD : Derives Γ (SyntaxForestSyntax.forest n w terms D)) :
    Derives Γ (route j.val p.val w D L) := by
  apply intro_route hZ j.val p.val w D L
  intro l Δ r i index v hZ1 lift hi hp hv
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hD1 := of_eq (SyntaxForestSyntax.forest_rename n w terms D r) (lift hD)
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

private def monoRouting (k : Nat) (part : Part) : SlotRouting :=
  ⟨depth part, k+2, k+7, boundIndex k part, freeIndex k part, boundMap k part, freeMap k part,
    ForcingAtomicMonoTemplate.bound_map_at k part, ForcingRelationSource.mapping_at _⟩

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
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hi1 := of_eq (numeral_rename j.val i r) (lift hi)
  have ht1 := of_eq (PureQuotationSyntax.term_rename (.fvar (fo_bound_variable dest)) w t r) (lift hquote)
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
  have hw1 := of_eq (omega_rename w r) (under hw E)
  have hlim1 := of_eq (numeral_rename (s.width bound) limit r) (under hLimit E)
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
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hFirst := of_eq (mixed_rename w R S a f z g N Q r) (lift h1)
  have hSecond := of_eq (mixed_rename w B L z g z b Q Y r) (lift h2)
  have hDirect := of_eq (mixed_rename w D V a f z b N O r) (lift h3)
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
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have ha1 := of_eq (numeral_rename s.bound a r) (lift ha)
  have hf1 := of_eq (numeral_rename s.free f r) (lift hf)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have hg1 := of_eq (numeral_rename s.target g r) (lift hg)
  have hn1 := of_eq (PureQuotationSyntax.formula_rename F w N r) (lift hn)
  have hq1 := of_eq (PureQuotationSyntax.formula_rename (F.substituteMapped s.boundMap s.freeMap) w Q r) (lift hq)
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

private theorem mixed_leaf {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (part : Part) (w a f z g b B L D V N Q O : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral (depth part) a))
    (hf : Derives Γ (numeral (k+2) f)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (numeral (k+7) g))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hn : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicMonoTemplate.leaf equality Reln part) w N))
    (hq : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicMonoTemplate.nativeLeaf equality Reln part) w Q))
    (hr : ∀ bound (j : Fin (width k part bound)),
      Derives Γ (route j.val (destination k part bound j).val w (SyntaxIndexMapSyntax.selectMap bound D V) L))
    (hDirect : Derives Γ (mixed w D V a f z b N O)) : Derives Γ (mixed w B L z g z b Q O) := by
  exact mixed_routed_leaf hZ (monoRouting k part) (ForcingAtomicMonoTemplate.leaf equality Reln part)
    w a f z g b B L D V N Q O hw ha hf hz hg hm hn
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w Q)
      (ForcingAtomicMonoTemplate.leaf_transport equality Reln part).symm) hq)
    (by intro bound; cases bound <;> exact hr _) hDirect

private theorem with_implication {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z g b B L X Y N P Q : Fin m)
    (hw : Derives Γ (omega w))
    (hi : Derives Γ (SyntaxMixedFormulaOutputSyntax.input w B L z g z b N))
    (hN : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w X Y N))
    (hP : Derives Γ (mixed w B L z g z b X P)) (hQ : Derives Γ (mixed w B L z g z b Y Q))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (F : Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename r)) →
      Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) (r P) (r Q) F) →
      Derives Δ (mixed (r w) (r B) (r L) (r z) (r g) (r z) (r b) (r N) F) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  have pN := SyntaxMixedFormulaOutput.output_natural w B L z g z b X P hP
  have qN := SyntaxMixedFormulaOutput.output_natural w B L z g z b Y Q hQ
  have he := SyntaxConstructors.exists_constructor hZ 2 7 w (SyntaxAtomSyntax.two P Q) hw
    (.conjI pN (.conjI qN (.eqRefl w)))
  apply eliminate_objects hZ 1 (fun r xs => (Formula.mem (xs 0) (r w)).conj
    (SyntaxLogicalSyntax.binaryCode 2 (r w) (r P) (r Q) (xs 0))) he out
  intro l Δ r xs hZ1 lift hCode
  have iff := SyntaxMixedFormulaEndpoints.binary_iff hZ1 2 (r w) (r B) (r L) (r z) (r g) (r z) (r b)
    (r N) (xs 0) (r X) (r Y) (r P) (r Q) (of_eq (omega_rename w r) (lift hw))
    (of_eq (SyntaxMixedFormulaOutputSyntax.input_rename w B L z g z b N r) (lift hi))
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename 2 w X Y N r) (lift hN)) (.conjR hCode)
  exact use r (xs 0) hZ1 lift (.conjR hCode) (.impE (.conjR iff) (.conjI
    (of_eq (mixed_rename w B L z g z b X P r) (lift hP))
    (of_eq (mixed_rename w B L z g z b Y Q r) (lift hQ))))

theorem with_chain {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z g b B L last : Fin m) (n : Nat) (source heads : Fin n → Fin m) (tails : Fin (n+1) → Fin m)
    (hw : Derives Γ (omega w))
    (hi : ∀ i : Fin n, Derives Γ (SyntaxMixedFormulaOutputSyntax.input w B L z g z b (tails i.castSucc)))
    (hc : ∀ i : Fin n, Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w (source i) (tails i.succ) (tails i.castSucc)))
    (hh : ∀ i : Fin n, Derives Γ (mixed w B L z g z b (source i) (heads i)))
    (he : Derives Γ (mixed w B L z g z b (tails (Fin.last n)) last)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (values : Fin (n+1) → Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename r)) →
      values (Fin.last n) = r last →
      (∀ i : Fin n, Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) (r (heads i)) (values i.succ) (values i.castSucc))) →
      Derives Δ (mixed (r w) (r B) (r L) (r z) (r g) (r z) (r b) (r (tails 0)) (values 0)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  induction n generalizing m with
  | zero =>
    exact of_eq (Reverse.source_rename_id out) (use id (fun _ => last) hZ
      (fun h => of_eq (Reverse.source_rename_id _).symm h) rfl (fun i => Fin.elim0 i) he)
  | succ n ih =>
    apply ih hZ w z g b B L last (fun i => source i.succ) (fun i => heads i.succ) (fun i => tails i.succ)
      hw (fun i => hi i.succ) (fun i => hc i.succ) (fun i => hh i.succ) he out
    intro l Δ r vs hZ1 lift hLast hCtor hTail
    have hw1 := of_eq (omega_rename w r) (lift hw)
    have hIn := of_eq (SyntaxMixedFormulaOutputSyntax.input_rename w B L z g z b (tails 0) r) (lift (hi 0))
    have hNode := of_eq (SyntaxLogicalSyntax.binaryCode_rename 2 w (source 0) (tails (0 : Fin (n+1)).succ)
      (tails 0) r) (lift (hc 0))
    have hHead := of_eq (mixed_rename w B L z g z b (source 0) (heads 0) r) (lift (hh 0))
    apply with_implication hZ1 (r w) (r z) (r g) (r b) (r B) (r L) (r (source 0))
      (r (tails (0 : Fin (n+1)).succ)) (r (tails 0)) (r (heads 0)) (vs 0) hw1 hIn hNode hHead hTail (out.rename r)
    intro l' Δ' s F hZ2 move hF hMix
    let ρ := fun j => s (r j)
    let values : Fin (n+1+1) → Fin l' := Fin.cases F (fun i => s (vs i))
    have carry {φ : Formula m} (h : Derives Γ φ) : Derives Δ' (φ.rename ρ) :=
      of_eq (rename_comp φ r s) (move (lift h))
    have hLast' : values (Fin.last (n+1)) = ρ last := congrArg s hLast
    have hNodes (i : Fin (n+1)) :
        Derives Δ' (SyntaxLogicalSyntax.binaryCode 2 (ρ w) (ρ (heads i)) (values i.succ) (values i.castSucc)) := by
      refine Fin.cases hF (fun j => ?_) i
      exact of_eq (SyntaxLogicalSyntax.binaryCode_rename 2 (r w) (r (heads j.succ)) (vs j.succ) (vs j.castSucc) s)
        (move (hCtor j))
    exact of_eq (rename_comp out r s).symm (use ρ values hZ2 carry hLast' hNodes hMix)

private def leafSlot (i : Fin 5) : Fin 9 := i.castAdd 4

private def tailSlot : Fin 5 → Fin 9 :=
  Fin.lastCases (leafSlot 4) (fun i : Fin 4 => i.natAdd 5)

private def masterTrees {k} (equality : Bool) (Reln : Formula (k+2)) :
    Fin 9 → YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree := fun i =>
  Fin.addCases (motive := fun _ : Fin (5+4) => YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.NatPacket.Tree)
    (fun i : Fin 5 => PureSyntaxQuotation.formulaTree
      (ForcingAtomicMonoTemplate.nativeLeaf equality Reln (ForcingAtomicMonoTemplate.partAt i)))
    (fun i : Fin 4 => PureSyntaxQuotation.formulaTree (ForcingAtomicMonoTemplate.tail equality Reln i.castSucc)) i

private theorem master_leaf {k} (equality : Bool) (Reln : Formula (k+2)) (i : Fin 5) :
    masterTrees equality Reln (leafSlot i) =
      PureSyntaxQuotation.formulaTree (ForcingAtomicMonoTemplate.nativeLeaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) :=
  by rw [masterTrees, leafSlot, Fin.addCases_left]

private theorem master_tail {k} (equality : Bool) (Reln : Formula (k+2)) (i : Fin 5) :
    masterTrees equality Reln (tailSlot i) = PureSyntaxQuotation.formulaTree (ForcingAtomicMonoTemplate.tail equality Reln i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [tailSlot, Fin.lastCases_last, master_leaf]
    rfl
  · rw [tailSlot, Fin.lastCases_castSucc, masterTrees, Fin.addCases_right]

private abbrev test : Formula 1 := OriginalAxiomCodeTest.test false

attribute [local irreducible] SyntaxMixedFormulaJudgmentSyntax.substituted
  InternalProofBackground.implication ForcingProofContext.layoutData

private theorem at_shared_instance {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2)) (w z f g b B L Extra Pre Fp Fq : Fin m)
    (H layout : Fin 6 → Fin m) (a D V N : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f)) (hg : Derives Γ (numeral (k+7) g))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (ha : ∀ i, Derives Γ (numeral (depth (ForcingAtomicMonoTemplate.partAt i)) (a i)))
    (hn : ∀ i, Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicMonoTemplate.leaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) w (N i)))
    (hr : ∀ i bound (j : Fin (width k (ForcingAtomicMonoTemplate.partAt i) bound)),
      Derives Γ (route j.val (destination k (ForcingAtomicMonoTemplate.partAt i) bound j).val
        w (SyntaxIndexMapSyntax.selectMap bound (D i) (V i)) L))
    (hd : ∀ i, Derives Γ (mixed w (D i) (V i) (a i) f z b (N i)
      (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i)))
    (hExtra : Derives Γ (FormulaCodeSyntax.formulaCode w Extra z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (hFp : Derives Γ (implication test w z b (layout 3) Fp)) :
    Derives Γ (implication test w z b (layout 3) Fq) := by
  let out := implication test w z b (layout 3) Fq
  apply ProjectCompilerQuotation.eliminate_quotations hZ 9 (masterTrees equality Reln) w hw out
  intro l Δ r qs hZ1 lift hQuotes
  let head := ForcingAtomicMono.heads Pre Fp H
  let hCode := fun i => qs (leafSlot i)
  let tCode := fun i => qs (tailSlot i)
  let PartAt := ForcingAtomicMonoTemplate.partAt
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have hf1 := of_eq (numeral_rename (k+2) f r) (lift hf)
  have hg1 := of_eq (numeral_rename (k+7) g r) (lift hg)
  have hm1 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename w z g z b B L r) (lift hm)
  have hLeaf (i : Fin 5) : Derives Δ (PureQuotationSyntax.formula
      (ForcingAtomicMonoTemplate.nativeLeaf equality Reln (PartAt i)) (r w) (hCode i)) :=
    of_eq (congrArg (fun t => OriginalTreeQuotationSyntax.tree t (r w) (hCode i)) (master_leaf equality Reln i))
      (hQuotes (leafSlot i))
  have hTail (i : Fin 5) : Derives Δ
      (PureQuotationSyntax.formula (ForcingAtomicMonoTemplate.tail equality Reln i) (r w) (tCode i)) :=
    of_eq (congrArg (fun t => OriginalTreeQuotationSyntax.tree t (r w) (tCode i)) (master_tail equality Reln i))
      (hQuotes (tailSlot i))
  have hRuns (i : Fin 5) : Derives Δ (mixed (r w) (r B) (r L) (r z) (r g) (r z) (r b) (hCode i)
      (r (Fin.lastCases Fq head i))) :=
    mixed_leaf hZ1 equality Reln (PartAt i) (r w) (r (a i)) (r f) (r z) (r g) (r b) (r B) (r L)
      (r (D i)) (r (V i)) (r (N i)) (hCode i) (r (Fin.lastCases Fq head i)) hw1
      (of_eq (numeral_rename (depth (PartAt i)) (a i) r) (lift (ha i))) hf1 hz1 hg1 hm1
      (of_eq (PureQuotationSyntax.formula_rename (ForcingAtomicMonoTemplate.leaf equality Reln (PartAt i)) w (N i) r)
        (lift (hn i))) (hLeaf i)
      (fun bound j => of_eq (by rw [route_rename]; cases bound <;> rfl) (lift (hr i bound j)))
      (of_eq (mixed_rename w (D i) (V i) (a i) f z b (N i) (Fin.lastCases Fq head i) r) (lift (hd i)))
  have hCtor (i : Fin 4) : Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w) (hCode i.castSucc)
      (tCode i.succ) (tCode i.castSucc)) := by
    let X := ForcingAtomicMonoTemplate.nativeLeaf equality Reln (PartAt i.castSucc)
    let Y := ForcingAtomicMonoTemplate.tail equality Reln i.succ
    have hNode : Derives Δ (PureQuotationSyntax.formula (.imp X Y) (r w) (tCode i.castSucc)) :=
      of_eq (congrArg (fun p => PureQuotationSyntax.formula p (r w) (tCode i.castSucc))
        (ForcingAtomicMonoTemplate.tail_imp equality Reln i)) (hTail i.castSucc)
    exact OriginalQuotationNodeFields.tree_to_constructor hZ1 7
      [PureSyntaxQuotation.formulaTree X, PureSyntaxQuotation.formulaTree Y]
      (r w) (tCode i.castSucc) (SyntaxAtomSyntax.two (hCode i.castSucc) (tCode i.succ)) hw1
      (.conjI (hLeaf i.castSucc) (.conjI (hTail i.succ) (.eqRefl (r w)))) hNode
  have hInput (i : Fin 4) : Derives Δ (SyntaxMixedFormulaOutputSyntax.input (r w) (r B) (r L)
      (r z) (r g) (r z) (r b) (tCode i.castSucc)) :=
    .conjI (PureQuotationFormulaTyping.formula_type hZ1 (ForcingAtomicMonoTemplate.tail equality Reln i.castSucc)
      (r w) (r z) (r g) (tCode i.castSucc) hw1 hz1
      (of_eq (congrArg (numeral · (r g)) (context_length _).symm) hg1) (hTail i.castSucc)) hm1
  let out1 := implication test (r w) (r z) (r b) (r (layout 3)) (r Fq)
  apply of_eq (implication_rename test w z b (layout 3) Fq r).symm
  apply with_chain hZ1 (r w) (r z) (r g) (r b) (r B) (r L) (r Fq) 4
    (fun i => hCode i.castSucc) (fun i => r (head i)) tCode hw1 hInput hCtor
    (fun i => by simpa only [Fin.lastCases_castSucc] using hRuns i.castSucc)
    (by
      have hEnd : hCode (Fin.last 4) = tCode (Fin.last 4) := by
        change qs (leafSlot (Fin.last 4)) = qs (tailSlot (Fin.last 4))
        rw [tailSlot, Fin.lastCases_last]
        exact congrArg (fun i => qs (leafSlot i)) (Fin.ext rfl)
      exact of_eq (congrArg (fun N => mixed (r w) (r B) (r L) (r z) (r g) (r z) (r b) N (r Fq)) hEnd)
        (by simpa only [Fin.lastCases_last] using hRuns (Fin.last 4))) out1
  intro l' Δ' s values hZ2 move hLast hNodes hMix
  let ρ := fun i => s (r i)
  have carry {φ : Formula m} (hp : Derives Γ φ) : Derives Δ' (φ.rename ρ) :=
    of_eq (rename_comp φ r s) (move (lift hp))
  have hN := of_eq (PureQuotationSyntax.formula_rename (ForcingAtomicMonoTemplate.formula equality Reln)
    (r w) (tCode 0) s) (move (hTail 0))
  have result := ForcingAtomicMono.at_instance hZ2 (ForcingAtomicMonoTemplate.open_proof equality Reln)
    (ρ w) (ρ z) (ρ g) (ρ b) (ρ B) (ρ L) (s (tCode 0)) (ρ Extra) (ρ Pre) (ρ Fp)
    (fun i => ρ (H i)) (fun i => ρ (layout i)) values
    (of_eq (omega_rename w ρ) (carry hw)) (of_eq (empty_rename z ρ) (carry hz))
    (of_eq ((numeral_rename (k+7) g ρ).trans
      (congrArg (numeral · (ρ g)) (context_length (k+7)).symm)) (carry hg))
    hN hMix (fun i => of_eq (by refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) i) (hNodes i))
    (of_eq (FormulaCodeSyntax.formulaCode_rename w Extra z b ρ) (carry hExtra))
    (of_eq (ForcingProofContext.layoutData_rename w z b Extra Pre H layout ρ) (carry hLayout))
    (of_eq (implication_rename test w z b (layout 3) Fp ρ) (carry hFp))
  exact of_eq (implication_rename test (r w) (r z) (r b) (r (layout 3)) (r Fq) s).symm
    (of_eq (congrArg (implication test (ρ w) (ρ z) (ρ b) (ρ (layout 3))) hLast) result)

private def five {α : Type} (a b c d e : α) : Fin 5 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e))))

private theorem with_canonical_table {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f J b B S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Pre Fp Fq : Fin m)
    (H : Fin 6 → Fin m) (N : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hJ : Derives Γ (numeral (k+1) J))
    (hA : Derives Γ (numeral 3 A3)) (ht0 : Derives Γ (numeral 2 t0)) (ht1 : Derives Γ (numeral 2 t1))
    (hTerms : ∀ v, v ∈ [y,x,q,c,p] → Derives Γ (SyntaxTermSyntax.term w z b v))
    (hD3 : Derives Γ (SyntaxForestSyntax.forest 3 w (SetLanguage.args3 p q c) D3))
    (hD0 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D0))
    (hD1 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D1))
    (hS0 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J p S0))
    (hS1 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J q S1))
    (hPre : Derives Γ (mixed w B S z f z b (N 0) Pre))
    (hMem : Derives Γ (mixed w D3 S A3 f z b (N 1) (H 1)))
    (hOrd : Derives Γ (mixed w D3 S A3 f z b (N 2) (H 4)))
    (hOld : Derives Γ (mixed w D0 S0 t0 f z b (N 3) Fp))
    (hNew : Derives Γ (mixed w D1 S1 t1 f z b (N 4) Fq))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g L : Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename r)) →
      Derives Δ (numeral (k+7) g) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) →
      ∀ a D V : Fin 5 → Fin l,
        (∀ i, Derives Δ (numeral (depth (ForcingAtomicMonoTemplate.partAt i)) (a i))) →
        (∀ i, Derives Δ (mixed (r w) (D i) (V i) (a i) (r f) (r z) (r b)
          (r (N i)) (r (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i)))) →
        (∀ i bound (j : Fin (width k (ForcingAtomicMonoTemplate.partAt i) bound)),
          Derives Δ (route j.val (destination k (ForcingAtomicMonoTemplate.partAt i) bound j).val
            (r w) (SyntaxIndexMapSyntax.selectMap bound (D i) (V i)) L)) →
        (∀ i : Fin (k+2), Derives Δ (route i.val (freeIndex k .newer i).val (r w) (r S1) L)) →
        (∀ i : Fin 2, Derives Δ (route i.val (boundIndex k .newer i).val (r w) (r D1) L)) →
        Derives Δ (out.rename r)) : Derives Γ out := by
  let a := five z A3 A3 t0 t1
  let D := five B D3 D3 D0 D1
  let V := five S S S S0 S1
  have ha : ∀ i, Derives Γ (numeral (depth (ForcingAtomicMonoTemplate.partAt i)) (a i)) :=
    fun i => Fin.cases hz (Fin.cases hA (Fin.cases hA (Fin.cases ht0 (fun _ => ht1)))) i
  have hd : ∀ i, Derives Γ (mixed w (D i) (V i) (a i) f z b (N i)
      (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i)) :=
    fun i => Fin.cases hPre (Fin.cases hMem (Fin.cases hOrd (Fin.cases hOld
      (Fin.cases hNew (fun j => Fin.elim0 j))))) i
  have hBase := Derives.conjL (SyntaxMixedFormulaJudgment.legal w B S z f z b (N 0) Pre hPre)
  have hBound : Derives Γ (termList w z z b B) := .conjL hBase
  apply with_prefix hZ w z b f S [y,x,q,c,p] hw (.conjR hBase) hTerms out
  intro l Δ r g L hZ1 lift pref
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have hf1 := of_eq (numeral_rename (k+2) f r) (lift hf)
  have hg1 : Derives Δ (numeral (k+7) g) := pref.length_numeral hf1
  have hm1 : Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) :=
    .conjI (of_eq (termList_rename w z z b B r) (lift hBound)) pref.typed
  have hJ1 := of_eq (numeral_rename (k+1) J r) (lift hJ)
  have hpS := of_eq (ForcingReflexiveImages.replacement_rename w f z b S J p S0 r) (lift hS0)
  have hqS := of_eq (ForcingReflexiveImages.replacement_rename w f z b S J q S1 r) (lift hS1)
  have hG3 := of_eq (SyntaxForestSyntax.forest_rename 3 w (SetLanguage.args3 p q c) D3 r) (lift hD3)
  have hG0 := of_eq (SyntaxForestSyntax.forest_rename 2 w (SetLanguage.args2 y x) D0 r) (lift hD0)
  have hG1 := of_eq (SyntaxForestSyntax.forest_rename 2 w (SetLanguage.args2 y x) D1 r) (lift hD1)
  have baseRoute (i : Fin (k+2)) :
      Derives Δ (route i.val (ForcingAtomicMonoTemplate.base i).val (r w) (r S) L) :=
    route_tail hZ1 hw1 pref i.val
  have guardRoute (i : Fin 3) : Derives Δ
      (route i.val (boundIndex k .member i).val (r w) (r D3) L) := by
    have result := route_forest hZ1 hw1 pref i (Fin.cases (4 : Fin 5) (Fin.cases (2 : Fin 5) (fun _ => (3 : Fin 5))) i) (r D3)
      (fun j => r (SetLanguage.args3 p q c j))
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i) hG3
    exact of_eq (by refine Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) i) result
  have oldBound (i : Fin 2) : Derives Δ (route i.val (boundIndex k .older i).val (r w) (r D0) L) := by
    have result := route_forest hZ1 hw1 pref i (Fin.cases (0 : Fin 5) (fun _ => (1 : Fin 5)) i) (r D0)
      (fun j => r (SetLanguage.args2 y x j)) (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i) hG0
    exact of_eq (by refine Fin.cases rfl (fun _ => rfl) i) result
  have newBound (i : Fin 2) : Derives Δ (route i.val (boundIndex k .newer i).val (r w) (r D1) L) := by
    have result := route_forest hZ1 hw1 pref i (Fin.cases (0 : Fin 5) (fun _ => (1 : Fin 5)) i) (r D1)
      (fun j => r (SetLanguage.args2 y x j)) (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i) hG1
    exact of_eq (by refine Fin.cases rfl (fun _ => rfl) i) result
  have oldFree (i : Fin (k+2)) : Derives Δ (route i.val (freeIndex k .older i).val (r w) (r S0) L) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact of_eq (by simp only [freeIndex, Fin.lastCases_last]; rfl)
        (route_overwrite_head hZ1 hw1 pref (4 : Fin 5) (r J) (r S0) hf1 hJ1 hpS)
    · exact of_eq (by simp only [freeIndex, Fin.lastCases_castSucc]; rfl)
        (route_overwrite_tail hZ1 hw1 pref j.castSucc (Nat.ne_of_lt j.isLt) (r J) (r p) (r S0) hf1 hJ1 hpS)
  have newFree (i : Fin (k+2)) : Derives Δ (route i.val (freeIndex k .newer i).val (r w) (r S1) L) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact of_eq (by simp only [freeIndex, Fin.lastCases_last]; rfl)
        (route_overwrite_head hZ1 hw1 pref (2 : Fin 5) (r J) (r S1) hf1 hJ1 hqS)
    · exact of_eq (by simp only [freeIndex, Fin.lastCases_castSucc]; rfl)
        (route_overwrite_tail hZ1 hw1 pref j.castSucc (Nat.ne_of_lt j.isLt) (r J) (r q) (r S1) hf1 hJ1 hqS)
  have hr (i : Fin 5) (bound : Bool) (j : Fin (width k (ForcingAtomicMonoTemplate.partAt i) bound)) :
      Derives Δ (route j.val (destination k (ForcingAtomicMonoTemplate.partAt i) bound j).val (r w)
        (SyntaxIndexMapSyntax.selectMap bound (r (D i)) (r (V i))) L) := by
    revert bound j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun _ => ?_)))) i
    · intro bound
      cases bound
      · exact baseRoute
      · intro j; exact Fin.elim0 j
    · intro bound; cases bound; exact baseRoute; exact guardRoute
    · intro bound; cases bound; exact baseRoute; exact guardRoute
    · intro bound; cases bound; exact oldFree; exact oldBound
    · intro bound; cases bound; exact newFree; exact newBound
  exact use r g L hZ1 lift hg1 hm1 (fun i => r (a i)) (fun i => r (D i)) (fun i => r (V i))
    (fun i => of_eq (numeral_rename _ (a i) r) (lift (ha i)))
    (fun i => of_eq (mixed_rename w (D i) (V i) (a i) f z b (N i)
      (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i) r) (lift (hd i))) hr newFree newBound

/-- Align the raw queries and retain the routes for both arguments of the new atom. -/
theorem with_aligned_query_routes {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z f J b B S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Pre Fp Fq : Fin m)
    (H : Fin 6 → Fin m) (N : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hJ : Derives Γ (numeral (k+1) J))
    (hA : Derives Γ (numeral 3 A3)) (ht0 : Derives Γ (numeral 2 t0)) (ht1 : Derives Γ (numeral 2 t1))
    (hTerms : ∀ v, v ∈ [y,x,q,c,p] → Derives Γ (SyntaxTermSyntax.term w z b v))
    (hD3 : Derives Γ (SyntaxForestSyntax.forest 3 w (SetLanguage.args3 p q c) D3))
    (hD0 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D0))
    (hD1 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D1))
    (hS0 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J p S0))
    (hS1 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J q S1))
    (hQuotes : ∀ i, Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicMonoTemplate.leaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) w (N i)))
    (hPre : Derives Γ (mixed w B S z f z b (N 0) Pre))
    (hMem : Derives Γ (mixed w D3 S A3 f z b (N 1) (H 1)))
    (hOrd : Derives Γ (mixed w D3 S A3 f z b (N 2) (H 4)))
    (hOld : Derives Γ (mixed w D0 S0 t0 f z b (N 3) Fp))
    (hNew : Derives Γ (mixed w D1 S1 t1 f z b (N 4) Fq))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g L : Fin l) (Q : Fin 5 → Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename r)) →
      Derives Δ (numeral (k+7) g) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) →
      (∀ i, Derives Δ (PureQuotationSyntax.formula
        (ForcingAtomicMonoTemplate.nativeLeaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) (r w) (Q i))) →
      (∀ i, Derives Δ (mixed (r w) (r B) L (r z) g (r z) (r b) (Q i)
        (r (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i)))) →
      (∀ i : Fin (k+2), Derives Δ (route i.val (freeIndex k .newer i).val (r w) (r S1) L)) →
      (∀ i : Fin 2, Derives Δ (route i.val (boundIndex k .newer i).val (r w) (r D1) L)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  apply with_canonical_table (k := k) hZ w z f J b B S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Pre Fp Fq H N
    hw hz hf hJ hA ht0 ht1 hTerms hD3 hD0 hD1 hS0 hS1 hPre hMem hOrd hOld hNew out
  intro l Δ r g L hZ1 lift hg hm a D V ha hd hr hNewRoute hNewBound
  let parts := ForcingAtomicMonoTemplate.partAt
  let forms := fun i => ForcingAtomicMonoTemplate.nativeLeaf equality Reln (parts i)
  let trees := fun i => PureSyntaxQuotation.formulaTree (forms i)
  have hw1 := of_eq (omega_rename w r) (lift hw)
  apply ProjectCompilerQuotation.eliminate_quotations hZ1 5 trees (r w) hw1 (out.rename r)
  intro l2 Δ2 s Q hZ2 move hTrees
  let ρ := fun i => s (r i)
  have carry {φ : Formula m} (hp : Derives Γ φ) : Derives Δ2 (φ.rename ρ) :=
    of_eq (rename_comp φ r s) (move (lift hp))
  have hw2 := of_eq (omega_rename w ρ) (carry hw)
  have hz2 := of_eq (empty_rename z ρ) (carry hz)
  have hf2 := of_eq (numeral_rename (k+2) f ρ) (carry hf)
  have hg2 := of_eq (numeral_rename (k+7) g s) (move hg)
  have hm2 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename (r w) (r z) g (r z) (r b) (r B) L s) (move hm)
  have hQuote (i : Fin 5) : Derives Δ2 (PureQuotationSyntax.formula (forms i) (ρ w) (Q i)) := hTrees i
  have hRun (i : Fin 5) : Derives Δ2 (mixed (ρ w) (ρ B) (s L) (ρ z) (s g) (ρ z) (ρ b) (Q i)
      (ρ (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i))) :=
    mixed_leaf hZ2 equality Reln (parts i) (ρ w) (s (a i)) (ρ f) (ρ z) (s g) (ρ b) (ρ B) (s L)
      (s (D i)) (s (V i)) (ρ (N i)) (Q i) (ρ (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i))
      hw2 (of_eq (numeral_rename _ (a i) s) (move (ha i))) hf2 hz2 hg2 hm2
      (of_eq (PureQuotationSyntax.formula_rename _ w (N i) ρ) (carry (hQuotes i))) (hQuote i)
      (fun bound j => of_eq (by rw [route_rename]; cases bound <;> rfl) (move (hr i bound j)))
      (of_eq (mixed_rename (r w) (D i) (V i) (a i) (r f) (r z) (r b) (r (N i))
        (r (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i)) s) (move (hd i)))
  have hFields (i : Fin (k+2)) : Derives Δ2 (route i.val (freeIndex k .newer i).val (ρ w) (ρ S1) (s L)) :=
    of_eq (route_rename i.val (freeIndex k .newer i).val (r w) (r S1) L s) (move (hNewRoute i))
  have hNames (i : Fin 2) : Derives Δ2 (route i.val (boundIndex k .newer i).val (ρ w) (ρ D1) (s L)) :=
    of_eq (route_rename i.val (boundIndex k .newer i).val (r w) (r D1) L s) (move (hNewBound i))
  exact of_eq (rename_comp out r s).symm (use ρ (s g) (s L) Q hZ2 carry hg2 hm2 hQuote hRun hFields hNames)

/-- Put the actual raw atomic and preorder queries on one common image list. -/
theorem with_aligned_queries {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z f J b B S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Pre Fp Fq : Fin m)
    (H : Fin 6 → Fin m) (N : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hJ : Derives Γ (numeral (k+1) J))
    (hA : Derives Γ (numeral 3 A3)) (ht0 : Derives Γ (numeral 2 t0)) (ht1 : Derives Γ (numeral 2 t1))
    (hTerms : ∀ v, v ∈ [y,x,q,c,p] → Derives Γ (SyntaxTermSyntax.term w z b v))
    (hD3 : Derives Γ (SyntaxForestSyntax.forest 3 w (SetLanguage.args3 p q c) D3))
    (hD0 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D0))
    (hD1 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D1))
    (hS0 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J p S0))
    (hS1 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J q S1))
    (hQuotes : ∀ i, Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicMonoTemplate.leaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) w (N i)))
    (hPre : Derives Γ (mixed w B S z f z b (N 0) Pre))
    (hMem : Derives Γ (mixed w D3 S A3 f z b (N 1) (H 1)))
    (hOrd : Derives Γ (mixed w D3 S A3 f z b (N 2) (H 4)))
    (hOld : Derives Γ (mixed w D0 S0 t0 f z b (N 3) Fp))
    (hNew : Derives Γ (mixed w D1 S1 t1 f z b (N 4) Fq))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g L : Fin l) (Q : Fin 5 → Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename r)) →
      Derives Δ (numeral (k+7) g) →
      Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) →
      (∀ i, Derives Δ (PureQuotationSyntax.formula
        (ForcingAtomicMonoTemplate.nativeLeaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) (r w) (Q i))) →
      (∀ i, Derives Δ (mixed (r w) (r B) L (r z) g (r z) (r b) (Q i)
        (r (Fin.lastCases Fq (ForcingAtomicMono.heads Pre Fp H) i)))) →
      (∀ i : Fin (k+2), Derives Δ (route i.val (freeIndex k .newer i).val (r w) (r S1) L)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  apply with_aligned_query_routes hZ equality Reln w z f J b B S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Pre Fp Fq H N
    hw hz hf hJ hA ht0 ht1 hTerms hD3 hD0 hD1 hS0 hS1 hQuotes hPre hMem hOrd hOld hNew out
  intro l Δ r g L Q hZ1 lift hg hm hQuote hRun hFields _
  exact use r g L Q hZ1 lift hg hm hQuote hRun hFields

/-- Use one actual base list for Pre and both guard leaves, and the original
two condition overwrites for the two compiled atom queries. -/
theorem at_canonical_fields {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z f J b B S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Extra Pre Fp Fq : Fin m)
    (H layout : Fin 6 → Fin m) (N : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hJ : Derives Γ (numeral (k+1) J))
    (hA : Derives Γ (numeral 3 A3)) (ht0 : Derives Γ (numeral 2 t0)) (ht1 : Derives Γ (numeral 2 t1))
    (hTerms : ∀ v, v ∈ [y,x,q,c,p] → Derives Γ (SyntaxTermSyntax.term w z b v))
    (hD3 : Derives Γ (SyntaxForestSyntax.forest 3 w (SetLanguage.args3 p q c) D3))
    (hD0 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D0))
    (hD1 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D1))
    (hS0 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J p S0))
    (hS1 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J q S1))
    (hQuotes : ∀ i, Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicMonoTemplate.leaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) w (N i)))
    (hPre : Derives Γ (mixed w B S z f z b (N 0) Pre))
    (hMem : Derives Γ (mixed w D3 S A3 f z b (N 1) (H 1)))
    (hOrd : Derives Γ (mixed w D3 S A3 f z b (N 2) (H 4)))
    (hOld : Derives Γ (mixed w D0 S0 t0 f z b (N 3) Fp))
    (hNew : Derives Γ (mixed w D1 S1 t1 f z b (N 4) Fq))
    (hExtra : Derives Γ (FormulaCodeSyntax.formulaCode w Extra z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (hFp : Derives Γ (implication test w z b (layout 3) Fp)) :
    Derives Γ (implication test w z b (layout 3) Fq) := by
  let out := implication test w z b (layout 3) Fq
  apply with_canonical_table (k := k) hZ w z f J b B S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Pre Fp Fq H N
    hw hz hf hJ hA ht0 ht1 hTerms hD3 hD0 hD1 hS0 hS1 hPre hMem hOrd hOld hNew out
  intro l Δ r g L hZ1 lift hg hm a D V ha hd hr _ _
  exact of_eq (implication_rename test w z b (layout 3) Fq r).symm
    (at_shared_instance hZ1 equality Reln (r w) (r z) (r f) g (r b) (r B) L (r Extra) (r Pre) (r Fp) (r Fq)
      (fun i => r (H i)) (fun i => r (layout i)) a D V (fun i => r (N i))
      (of_eq (omega_rename w r) (lift hw)) (of_eq (empty_rename z r) (lift hz))
      (of_eq (numeral_rename (k+2) f r) (lift hf)) hg hm ha
      (fun i => of_eq (PureQuotationSyntax.formula_rename _ w (N i) r) (lift (hQuotes i))) hr
      (fun i => of_eq (by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rfl
        · simp only [Fin.lastCases_castSucc]
          refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) j) (hd i))
      (of_eq (FormulaCodeSyntax.formulaCode_rename w Extra z b r) (lift hExtra))
      (of_eq (ForcingProofContext.layoutData_rename w z b Extra Pre H layout r) (lift hLayout))
      (of_eq (implication_rename test w z b (layout 3) Fp r) (lift hFp)))


theorem pair_forest_subst {m} {Γ : Context m} (w D x0 y0 x1 y1 : Fin m)
    (hx : Derives Γ (.equal x1 x0)) (hy : Derives Γ (.equal y1 y0))
    (h : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y1 x1) D)) :
    Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y0 x0) D) := by
  let P := SyntaxForestSyntax.forest 2 w.castSucc (SetLanguage.args2 y1.castSucc (Fin.last m)) D.castSucc
  let Q := SyntaxForestSyntax.forest 2 w.castSucc (SetLanguage.args2 (Fin.last m) x0.castSucc) D.castSucc
  have hX : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y1 x0) D) :=
    of_eq (by simp only [P, Formula.instantiate, SyntaxForestSyntax.forest_rename,
      ProofTreeEntryFacts.args2_map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
      (.eqSubst P hx (of_eq (by simp only [P, Formula.instantiate, SyntaxForestSyntax.forest_rename,
        ProofTreeEntryFacts.args2_map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) h))
  exact of_eq (by simp only [Q, Formula.instantiate, SyntaxForestSyntax.forest_rename,
    ProofTreeEntryFacts.args2_map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq])
    (.eqSubst Q hy (of_eq (by simp only [Q, Formula.instantiate, SyntaxForestSyntax.forest_rename,
      ProofTreeEntryFacts.args2_map, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]) hX))

private abbrev CanonicalFieldsData {k m} (Γ : Context m) (equality : Bool) (Reln : Formula (k+2))
    (w z b B Fp Fq f J S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Extra Pre : Fin m)
    (H layout : Fin 6 → Fin m) (N : Fin 5 → Fin m) (result : Prop) : Prop :=
    Derives Γ (omega w) → Derives Γ (empty z) →
    Derives Γ (numeral (k+2) f) → Derives Γ (numeral (k+1) J) →
    Derives Γ (numeral 3 A3) → Derives Γ (numeral 2 t0) → Derives Γ (numeral 2 t1) →
    (∀ v, v ∈ [y,x,q,c,p] → Derives Γ (SyntaxTermSyntax.term w z b v)) →
    Derives Γ (SyntaxForestSyntax.forest 3 w (SetLanguage.args3 p q c) D3) →
    Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D0) →
    Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 y x) D1) →
    Derives Γ (ForcingReflexiveImages.replacement w f z b S J p S0) →
    Derives Γ (ForcingReflexiveImages.replacement w f z b S J q S1) →
    (∀ i, Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicMonoTemplate.leaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) w (N i))) →
    Derives Γ (mixed w B S z f z b (N 0) Pre) →
    Derives Γ (mixed w D3 S A3 f z b (N 1) (H 1)) →
    Derives Γ (mixed w D3 S A3 f z b (N 2) (H 4)) →
    Derives Γ (mixed w D0 S0 t0 f z b (N 3) Fp) →
    Derives Γ (mixed w D1 S1 t1 f z b (N 4) Fq) →
    Derives Γ (FormulaCodeSyntax.formulaCode w Extra z b) →
    Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout) →
    result

abbrev CanonicalFieldsConsumer {k m} (Γ : Context m) (equality : Bool) (Reln : Formula (k+2))
    (w z b B Fp Fq : Fin m) (layout : Fin 6 → Fin m) (out : Formula m) : Prop :=
  ∀ (f J S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Extra Pre : Fin m) (H : Fin 6 → Fin m) (N : Fin 5 → Fin m),
    CanonicalFieldsData Γ equality Reln w z b B Fp Fq f J S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Extra Pre
      H layout N (Derives Γ out)

private abbrev CanonicalNameFieldsConsumer {k m} (Γ : Context m) (equality : Bool) (Reln : Formula (k+2))
    (w z b B Fp Fq a f J S T S0 S1 X Y : Fin m) (layout : Fin 6 → Fin m) (out : Formula m) : Prop :=
  ∀ (A3 D3 t0 t1 D0 D1 x y p q c Extra Pre : Fin m) (H : Fin 6 → Fin m) (N : Fin 5 → Fin m),
    CanonicalFieldsData Γ equality Reln w z b B Fp Fq f J S A3 D3 t0 t1 D0 D1 S0 S1 x y p q c Extra Pre
      H layout N (Derives Γ (substituted w T S0 a f z b X x) →
        Derives Γ (substituted w T S0 a f z b Y y) → Derives Γ out)

private theorem with_direct_pair_fields {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z a f J b B S A3 D3 D S0 S1 X Y p q c Extra Pre Fp Fq : Fin m)
    (H layout : Fin 6 → Fin m) (N : Fin 3 → Fin m) (v0 v1 : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hJ : Derives Γ (numeral (k+1) J)) (hA : Derives Γ (numeral 3 A3))
    (hX : Derives Γ (SyntaxTermSyntax.term w a z X)) (hY : Derives Γ (SyntaxTermSyntax.term w a z Y))
    (hp : Derives Γ (SyntaxTermSyntax.term w z b p)) (hq : Derives Γ (SyntaxTermSyntax.term w z b q))
    (hc : Derives Γ (SyntaxTermSyntax.term w z b c))
    (hD3 : Derives Γ (SyntaxForestSyntax.forest 3 w (SetLanguage.args3 p q c) D3))
    (hS0 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J p S0))
    (hS1 : Derives Γ (ForcingReflexiveImages.replacement w f z b S J q S1))
    (hQP : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template Reln) w (N 0)))
    (hQM : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.atoms Reln 1) w (N 1)))
    (hQO : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.atoms Reln 4) w (N 2)))
    (hPre : Derives Γ (mixed w B S z f z b (N 0) Pre))
    (hMem : Derives Γ (mixed w D3 S A3 f z b (N 1) (H 1)))
    (hOrd : Derives Γ (mixed w D3 S A3 f z b (N 2) (H 4)))
    (hOld : Derives Γ (ForcingAtomicMono.directData equality Reln w a f z b D S0 X Y Fp v0))
    (hNew : Derives Γ (ForcingAtomicMono.directData equality Reln w a f z b D S1 X Y Fq v1))
    (hExtra : Derives Γ (FormulaCodeSyntax.formulaCode w Extra z b))
    (hLayout : Derives Γ (ForcingProofContext.layoutData w z b Extra Pre H layout))
    (out : Formula m) (use : CanonicalNameFieldsConsumer Γ equality Reln w z b B Fp Fq a f J S D S0 S1 X Y layout out) :
    Derives Γ out := by
  have hx0 := Derives.conjL (.conjR (.conjR hOld))
  have hy0 := Derives.conjL (.conjR (.conjR (.conjR hOld)))
  have hx1 := Derives.conjL (.conjR (.conjR hNew))
  have hy1 := Derives.conjL (.conjR (.conjR (.conjR hNew)))
  have hex := ForcingAtomicMono.closed_image_agreement hZ w a f z b D S1 S0 X (v1 2) (v0 2) hw hz hX hx1 hx0
  have hey := ForcingAtomicMono.closed_image_agreement hZ w a f z b D S1 S0 Y (v1 3) (v0 3) hw hz hY hy1 hy0
  have hF0 := Derives.conjL (.conjR (.conjR (.conjR (.conjR hOld))))
  have hF1 := Derives.conjL (.conjR (.conjR (.conjR (.conjR hNew))))
  let sources := five (N 0) (N 1) (N 2) (v0 1) (v1 1)
  have quotes (i : Fin 5) : Derives Γ (PureQuotationSyntax.formula
      (ForcingAtomicMonoTemplate.leaf equality Reln (ForcingAtomicMonoTemplate.partAt i)) w (sources i)) :=
    Fin.cases hQP (Fin.cases hQM (Fin.cases hQO
      (Fin.cases (.conjL (.conjR hOld)) (fun _ => .conjL (.conjR hNew))))) i
  have terms (v : Fin m) (hv : v ∈ [v0 3,v0 2,q,c,p]) : Derives Γ (SyntaxTermSyntax.term w z b v) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact SyntaxCodedMixedTermTyping.target_type w D S0 a f z b Y (v0 3) hy0
    · exact SyntaxCodedMixedTermTyping.target_type w D S0 a f z b X (v0 2) hx0
    · exact hq
    · exact hc
    · exact hp
  exact use A3 D3 (v0 0) (v1 0) (v0 4) (v1 4) (v0 2) (v0 3) p q c Extra Pre H sources
    hw hz hf hJ hA (.conjL hOld) (.conjL hNew)
    terms hD3 hF0 (pair_forest_subst w (v1 4) (v0 2) (v0 3) (v1 2) (v1 3) hex hey hF1) hS0 hS1 quotes
    hPre hMem hOrd (.conjR (.conjR (.conjR (.conjR (.conjR hOld)))))
    (.conjR (.conjR (.conjR (.conjR (.conjR hNew))))) hExtra hLayout hx0 hy0

private theorem with_row_direct_pair_fields {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z a f j b B R S T S0 S1 A1 A2 A3 K Extra X Y Fp Fq : Fin m)
    (raw : Fin 16 → Fin m) (v : Fin 10 → Fin m) (C Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (v0 v1 : Fin 5 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b B R S T S0 S1 A1 A2 A3 K Extra
      raw v C Refl Pre U0 P rows layout))
    (hX : Derives Γ (SyntaxTermSyntax.term w a z X)) (hY : Derives Γ (SyntaxTermSyntax.term w a z Y))
    (hOld : Derives Γ (ForcingAtomicMono.directData equality Reln w a f z b T S0 X Y Fp v0))
    (hNew : Derives Γ (ForcingAtomicMono.directData equality Reln w a f z b T S1 X Y Fq v1))
    (out : Formula m) (use : CanonicalNameFieldsConsumer Γ equality Reln w z b R Fp Fq a f j S T S0 S1 X Y layout out) :
    Derives Γ out := by
  let left := fun i : Fin 24 => rows (i.castAdd 24)
  let H := ForcingMemberRows.leafFields left
  let D := ForcingMemberRows.prefixFields left
  let p := P 0 2
  let q := P 0 1
  let c := P 0 0
  have hGlobal := Derives.conjL hr
  have hAux := Derives.conjR hr
  have hRel := Derives.conjL hGlobal
  have hRows := Derives.conjL hRel
  have hBasis := Derives.conjL hRows
  have hRow : Derives Γ (ForcingMemberRows.rowData test Reln w z A1 A2 A3 f b (C 0) R S
      (Refl 0) (Pre 0) (U0 0) raw (P 0) left) := .conjL (.conjR hRows)
  have hIn := Derives.conjL (.conjL (.conjR hGlobal))
  have hw := Derives.conjL (.conjL (.conjL (.conjR (.conjR hIn))))
  have hz := Derives.conjL hIn
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjR (hBasis)))))
  have hJ := Derives.conjL (.conjR hAux)
  have hpS := Derives.conjL (.conjR (.conjR hAux))
  have hqS := Derives.conjR (.conjR (.conjR hAux))
  have hA := Derives.conjR hRel
  have hPre : Derives Γ (mixed w R S z f z b (raw 0) (Pre 0)) :=
    .conjR (.conjR (.conjR (.conjR (.conjR (.conjR hIn)))))
  have hRaw := Derives.conjL hRow
  have hQP := Derives.conjL (.conjL hRaw)
  have hQM := Derives.conjL (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (hRaw)))))))))))))
  have hQO := Derives.conjL (.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (hRaw))))))))))))))))
  have hPrefix := Derives.conjL (.conjR (.conjR (.conjR (hRow))))
  have hQueries : Derives Γ (ForcingPreorderLeaves.queries w (D 2) S A3 f z b raw H (ForcingMemberRows.tailFields left)) :=
    .conjR (.conjR (.conjR (.conjR hRow)))
  have hMem := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (hQueries)))))))
  have hOrd := Derives.conjL (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (.conjR (hQueries))))))))))
  have hP (i : Fin 3) := ForcingRelationWeakening.row_term test Reln w z A1 A2 A3 f b (C 0) R S
    (Refl 0) (Pre 0) (U0 0) raw (P 0) left hRow i
  have hB0 : Derives Γ (termList w z z b R) :=
    .conjL (.conjL (SyntaxMixedFormulaJudgment.legal w R S z f z b (raw 0) (Pre 0) hPre))
  have hn0 : Derives Γ (SyntaxForestSyntax.forest 0 w Fin.elim0 R) :=
    StructuralListLengthConstruct.nil_of_empty_length hZ w R z
      (.conjR (.conjL (.conjR (.conjR hB0)))) hz
  have hn1 : Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => c) (D 0)) :=
    SyntaxForestSyntax.intro_cons 0 w (fun _ => c) (D 0) R
      (SyntaxTerms.range hZ w z b c hw (hP 0)) hn0 (.conjL (.conjL hPrefix))
  have hn2 : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 q c) (D 1)) :=
    SyntaxForestSyntax.intro_cons 1 w (SetLanguage.args2 q c) (D 1) (D 0)
      (SyntaxTerms.range hZ w z b q hw (hP 1)) hn1 (.conjL (.conjL (.conjR hPrefix)))
  have hn3 : Derives Γ (SyntaxForestSyntax.forest 3 w (SetLanguage.args3 p q c) (D 2)) :=
    SyntaxForestSyntax.intro_cons 2 w (SetLanguage.args3 p q c) (D 2) (D 1)
      (SyntaxTerms.range hZ w z b p hw (hP 2)) hn2 (.conjL (.conjR (.conjR hPrefix)))
  exact with_direct_pair_fields hZ equality Reln w z a f j b R S A3 (D 2) T S0 S1 X Y p q c Extra (Pre 0) Fp Fq
    H layout (SetLanguage.args3 (raw 0) (raw 11) (raw 14)) v0 v1 hw hz hf hJ hA hX hY (hP 2) (hP 1) (hP 0)
    hn3 hpS hqS hQP hQM hQO hPre hMem hOrd hOld hNew
    (.conjL (.conjR (.conjR hGlobal))) (.conjR (.conjR (.conjR hGlobal))) out use
/-- Retain the original name substitutions along with the common-table inputs. -/
theorem with_runtime_name_fields {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z a f j b B R S T S0 S1 A1 A2 A3 K Extra X Y A Fp Fq : Fin m)
    (raw : Fin 16 → Fin m) (v : Fin 10 → Fin m) (C Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b B R S T S0 S1 A1 A2 A3 K Extra
      raw v C Refl Pre U0 P rows layout))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hX : Derives Γ (SyntaxTermSyntax.term w a z X)) (hY : Derives Γ (SyntaxTermSyntax.term w a z Y))
    (hAtom : Derives Γ (ForcingAtomicCode.compiled equality Reln w a X Y A))
    (hOld : Derives Γ (mixed w T S0 a f z b A Fp)) (hNew : Derives Γ (mixed w T S1 a f z b A Fq))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename ρ)) →
      CanonicalNameFieldsConsumer Δ equality Reln (ρ w) (ρ z) (ρ b) (ρ R) (ρ Fp) (ρ Fq)
        (ρ a) (ρ f) (ρ j) (ρ S) (ρ T) (ρ S0) (ρ S1) (ρ X) (ρ Y)
        (fun i => ρ (layout i)) (out.rename ρ)) : Derives Γ out := by
  have e0 := ForcingAtomicMono.direct_from_compiled hZ equality Reln w a f z b T S0 X Y A Fp hw hz hf hAtom hX hY hOld
  have e1 := ForcingAtomicMono.direct_from_compiled hZ equality Reln w a f z b T S1 X Y A Fq hw hz hf hAtom hX hY hNew
  apply eliminate_objects hZ 5 (fun r xs => ForcingAtomicMono.directData equality Reln (r w) (r a) (r f) (r z)
    (r b) (r T) (r S0) (r X) (r Y) (r Fp) xs) e0 out
  intro l Δ r v0 hZ1 lift hd0
  apply eliminate_objects hZ1 5 (fun s xs => ForcingAtomicMono.directData equality Reln (s (r w)) (s (r a))
    (s (r f)) (s (r z)) (s (r b)) (s (r T)) (s (r S1)) (s (r X)) (s (r Y)) (s (r Fq)) xs)
    (of_eq (ForcingAtomicMono.direct_rename equality Reln w a f z b T S1 X Y Fq r) (lift e1)) (out.rename r)
  intro l' Δ' s v1 hZ2 move hd1
  let ρ := fun i => s (r i)
  have carry {φ : Formula m} (hp : Derives Γ φ) : Derives Δ' (φ.rename ρ) :=
    of_eq (rename_comp φ r s) (move (lift hp))
  have hh0 := of_eq (ForcingAtomicMono.directData_rename equality Reln (r w) (r a) (r f) (r z)
    (r b) (r T) (r S0) (r X) (r Y) (r Fp) v0 s) (move hd0)
  have hRow := of_eq (ForcingRawModalBody.globalModalInput_rename test Reln w z a f j b B R S T S0 S1 A1 A2 A3 K
    Extra raw v C Refl Pre U0 P rows layout ρ) (carry hr)
  have result := with_row_direct_pair_fields hZ2 equality Reln
    (ρ w) (ρ z) (ρ a) (ρ f) (ρ j) (ρ b) (ρ B) (ρ R) (ρ S) (ρ T) (ρ S0) (ρ S1)
    (ρ A1) (ρ A2) (ρ A3) (ρ K) (ρ Extra) (ρ X) (ρ Y) (ρ Fp) (ρ Fq)
    (fun i => ρ (raw i)) (fun i => ρ (v i)) (fun i => ρ (C i)) (fun i => ρ (Refl i))
    (fun i => ρ (Pre i)) (fun i => ρ (U0 i)) (fun i t => ρ (P i t)) (fun i => ρ (rows i))
    (fun i => ρ (layout i)) (fun i => s (v0 i)) v1 hRow
    (of_eq (SyntaxTermSyntax.term_rename w a z X ρ) (carry hX))
    (of_eq (SyntaxTermSyntax.term_rename w a z Y ρ) (carry hY)) hh0 hd1
    (out.rename ρ) (use ρ hZ2 carry)
  exact of_eq (rename_comp out r s).symm result

/-- Expose the original compiler images and preorder fields after eliminating
both actual query records. -/
theorem with_runtime_fields {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z a f j b B R S T S0 S1 A1 A2 A3 K Extra X Y A Fp Fq : Fin m)
    (raw : Fin 16 → Fin m) (v : Fin 10 → Fin m) (C Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b B R S T S0 S1 A1 A2 A3 K Extra
      raw v C Refl Pre U0 P rows layout))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hX : Derives Γ (SyntaxTermSyntax.term w a z X)) (hY : Derives Γ (SyntaxTermSyntax.term w a z Y))
    (hAtom : Derives Γ (ForcingAtomicCode.compiled equality Reln w a X Y A))
    (hOld : Derives Γ (mixed w T S0 a f z b A Fp)) (hNew : Derives Γ (mixed w T S1 a f z b A Fq))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (ρ : Fin m → Fin l), ZFContext.Evidence Δ →
      (∀ {φ : Formula m}, Derives Γ φ → Derives Δ (φ.rename ρ)) →
      CanonicalFieldsConsumer Δ equality Reln (ρ w) (ρ z) (ρ b) (ρ R) (ρ Fp) (ρ Fq)
        (fun i => ρ (layout i)) (out.rename ρ)) : Derives Γ out := by
  apply with_runtime_name_fields hZ equality Reln
    w z a f j b B R S T S0 S1 A1 A2 A3 K Extra X Y A Fp Fq raw v C Refl Pre U0 P rows layout
    hr hw hz hf hX hY hAtom hOld hNew out
  intro l Δ r hZ1 lift B3 E3 t0 t1 E0 E1 x y p q c extra pre H N
    hw' hz' hf' hJ hB3 ht0 ht1 hTerms hE3 hE0 hE1 hT0 hT1 hQuotes hPre hMem hOrd hOld' hNew' hExtra hLayout _ _
  exact use r hZ1 lift (r f) (r j) (r S) B3 E3 t0 t1 E0 E1 (r S0) (r S1) x y p q c extra pre H N
    hw' hz' hf' hJ hB3 ht0 ht1 hTerms hE3 hE0 hE1 hT0 hT1 hQuotes hPre hMem hOrd hOld' hNew' hExtra hLayout

/-- Consume the actual atom compiler and both queries in the original global
row. The direct lists and the two term-image equalities are derived inside. -/
theorem from_runtime {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (Reln : Formula (k+2))
    (w z a f j b B R S T S0 S1 A1 A2 A3 K Extra X Y A Fp Fq : Fin m)
    (raw : Fin 16 → Fin m) (v : Fin 10 → Fin m) (C Refl Pre U0 : Fin 2 → Fin m)
    (P : Fin 2 → Fin 3 → Fin m) (rows : Fin 48 → Fin m) (layout : Fin 6 → Fin m)
    (hr : Derives Γ (ForcingRawModalBody.globalModalInput test Reln w z a f j b B R S T S0 S1 A1 A2 A3 K Extra
      raw v C Refl Pre U0 P rows layout))
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hf : Derives Γ (numeral (k+2) f))
    (hX : Derives Γ (SyntaxTermSyntax.term w a z X)) (hY : Derives Γ (SyntaxTermSyntax.term w a z Y))
    (hAtom : Derives Γ (ForcingAtomicCode.compiled equality Reln w a X Y A))
    (hOld : Derives Γ (mixed w T S0 a f z b A Fp)) (hNew : Derives Γ (mixed w T S1 a f z b A Fq))
    (hFp : Derives Γ (implication test w z b (layout 3) Fp)) :
    Derives Γ (implication test w z b (layout 3) Fq) := by
  let out := implication test w z b (layout 3) Fq
  apply with_runtime_fields hZ equality Reln
    w z a f j b B R S T S0 S1 A1 A2 A3 K Extra X Y A Fp Fq raw v C Refl Pre U0 P rows layout
    hr hw hz hf hX hY hAtom hOld hNew out
  intro l Δ ρ hZ1 lift
  intro f' J S' A3' D3 t0 t1 D0 D1 S0' S1' x y p q c Extra' Pre' H N
    hw1 hz1 hf1 hJ hA ht0 ht1 hTerms hD3 hD0 hD1 hS0 hS1 hQuotes hPre hMem hOrd hOld1 hNew1 hExtra hLayout
  exact of_eq (implication_rename test w z b (layout 3) Fq ρ).symm
    (at_canonical_fields hZ1 equality Reln
      (ρ w) (ρ z) f' J (ρ b) (ρ R) S' A3' D3 t0 t1 D0 D1 S0' S1' x y p q c Extra' Pre' (ρ Fp) (ρ Fq)
      H (fun i => ρ (layout i)) N hw1 hz1 hf1 hJ hA ht0 ht1 hTerms hD3 hD0 hD1 hS0 hS1 hQuotes
      hPre hMem hOrd hOld1 hNew1 hExtra hLayout
      (of_eq (implication_rename test w z b (layout 3) Fp ρ) (lift hFp)))


-- One selected condition and four actual names. The first two atoms are
-- the equalities of the left and right operands respectively.
def congruenceArgs (i : Fin 4) : Fin 2 → Fin 4 :=
  Fin.cases (SetLanguage.args2 1 0) (Fin.cases (SetLanguage.args2 3 2)
    (Fin.cases (SetLanguage.args2 2 0) (Fin.cases (SetLanguage.args2 3 1) Fin.elim0))) i

private def congruenceBoundSlot (k : Nat) (i : Fin 4) (j : Fin 2) : Fin (k+6) :=
  (congruenceArgs i j).castLE (by omega)

private def congruenceFreeSlot (k : Nat) (i : Fin (k+2)) : Fin (k+6) :=
  i.addNat 4

private def congruenceRouting (k : Nat) (i : Fin 4) : SlotRouting :=
  let bd := congruenceBoundSlot k i
  let fr := congruenceFreeSlot k
  ⟨2, k+2, k+6, bd, fr,
    ForcingRelationSource.mapping (fun j => .fvar (fo_bound_variable (bd j))),
    ForcingRelationSource.mapping (fun j => .fvar (fo_bound_variable (fr j))),
    ForcingRelationSource.mapping_at _, ForcingRelationSource.mapping_at _⟩

private def congruencePreorderRouting (k : Nat) : SlotRouting :=
  let fr := congruenceFreeSlot k
  ⟨0, k+2, k+6, Fin.elim0, fr, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (fun j => .fvar (fo_bound_variable (fr j))),
    (fun i => Fin.elim0 i), ForcingRelationSource.mapping_at _⟩

def congruenceAtomTag (equality : Bool) (i : Fin 4) : Bool :=
  if i.val < 2 then true else equality

private def congruenceAtomRename (k : Nat) (i : Fin 4) : Fin (k+4) → Fin (k+6) :=
  Fin.lastCases (congruenceBoundSlot k i 0)
    (Fin.lastCases (congruenceBoundSlot k i 1) (congruenceFreeSlot k))

private def congruenceLeaf {k : Nat} (equality : Bool) (R : Formula (k+2)) (i : Fin 5) : Formula (k+6) :=
  Fin.cases ((ForcingPreorderCode.source R).rename (congruenceFreeSlot k))
    (fun j => (ForcingAtomicCode.sourceTemplate (congruenceAtomTag equality j) R).rename
      (congruenceAtomRename k j)) i

private def congruenceBody {k : Nat} (equality : Bool) (R : Formula (k+2)) : Formula (k+6) :=
  let F := congruenceLeaf equality R
  (F 0).imp ((F 1).imp ((F 2).imp ((F 3).imp (F 4))))

private abbrev congruenceQuote {n : Nat} (F : Formula n) :
    PureSyntaxQuotation.Fm [] (fo_bound_context n) :=
  Syntax.formula (fun i => .fvar (fo_bound_variable i)) F

private theorem congruenceAtom_transport {k : Nat} (equality : Bool) (R : Formula (k+2)) (i : Fin 4) :
    let s := congruenceRouting k i
    (ForcingAtomicCode.template (congruenceAtomTag equality i) R).substituteMapped s.boundMap s.freeMap =
      congruenceQuote (congruenceLeaf equality R i.succ) := by
  dsimp only [congruenceRouting, congruenceLeaf, Fin.cases_succ]
  rw [ForcingAtomicCode.template_as_source, Syntax.substitute, congruenceQuote, Syntax.rename]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp only [ForcingAtomicCode.sourceRoles, congruenceAtomRename, Fin.lastCases_last,
      YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
    rfl
  · refine Fin.lastCases ?_ (fun a => ?_) l
    · simp only [ForcingAtomicCode.sourceRoles, congruenceAtomRename, Fin.lastCases_castSucc,
        Fin.lastCases_last, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped]
      rfl
    · simp only [ForcingAtomicCode.sourceRoles, congruenceAtomRename, Fin.lastCases_castSucc,
        YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, ForcingRelationSource.mapping_at]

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

private def prefixRouting (n k : Nat) : SlotRouting :=
  let bd := fun i : Fin n => i.castLE (Nat.le_add_left n k)
  let fr := fun i : Fin k => i.addNat n
  ⟨n, k, k+n, bd, fr,
    ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (bd i))),
    ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (fr i))),
    ForcingRelationSource.mapping_at _, ForcingRelationSource.mapping_at _⟩

/-- A mixed template on the filter's bound coordinates followed by its
ground parameters, in a single native free-variable context. -/
def prefixQuote {n k} (F : PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context k)) :
    PureSyntaxQuotation.Fm [] (fo_bound_context (k+n)) :=
  F.substituteMapped (prefixRouting n k).boundMap (prefixRouting n k).freeMap

theorem prefix_as_routed {n k} (F : PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context k)) :
    prefixQuote F = routedQuote (fun i => i.castLE (Nat.le_add_left n k)) (fun i => i.addNat n) F := rfl

theorem prefixQuote_formula {d n k} (roles : Fin d → Syntax.Tm (fo_bound_context n) (fo_bound_context k))
    (F : Formula d) : prefixQuote (Syntax.formula roles F) =
      Syntax.formula (fun i => (roles i).substituteMapped (prefixRouting n k).boundMap (prefixRouting n k).freeMap) F :=
  Syntax.substitute _ _ _ _

/-- Route a name-domain formula on an arbitrary bound slot, with its ground
    arguments in the initial part of the free table. -/
def boundDomainQuote {k n f : Nat} (F : Formula (k+1)) (head : Fin n) (params : Fin k → Fin f) :
    PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context f) :=
  Syntax.formula (Fin.lastCases (.bvar (fo_bound_variable head)) (fun i => .fvar (fo_bound_variable (params i)))) F

theorem prefix_bound_domain {k n f : Nat} (F : Formula (k+1)) (head : Fin n) (params : Fin k → Fin f) :
    prefixQuote (boundDomainQuote F head params) =
      congruenceQuote (F.rename (Fin.lastCases (head.castLE (Nat.le_add_left n f)) (fun i => (params i).addNat n))) := by
  rw [boundDomainQuote, prefixQuote_formula, congruenceQuote, Syntax.rename]
  apply congrArg (fun roles => Syntax.formula roles F)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, prefixRouting,
      ForcingRelationSource.mapping_at]

/-- In the flattened filter environment, bound child zero precedes the
two other bound values and all the original free parameters. -/
theorem prefix_child_domain {k} (F : Formula (k+1)) :
    prefixQuote (Syntax.formula (Fin.lastCases (.bvar (fo_bound_variable (0 : Fin 3)))
      (fun i : Fin k => .fvar (fo_bound_variable i.castSucc.castSucc))) F) =
    congruenceQuote (F.rename (Fin.lastCases (0 : Fin (k+2+3)) (fun i : Fin k => i.castSucc.castSucc.addNat 3))) := by
  exact prefix_bound_domain F (0 : Fin 3) (fun i : Fin k => i.castSucc.castSucc)

/-- A formula reading only free slots keeps their order behind the mixed bound prefix. -/
theorem prefix_free_formula {d n k} (F : Formula d) (slots : Fin d → Fin k) :
    prefixQuote (n := n) (Syntax.formula (fun i => .fvar (fo_bound_variable (slots i))) F) =
      congruenceQuote (F.rename (fun i => (slots i).addNat n)) := by
  rw [prefixQuote_formula, congruenceQuote, Syntax.rename]
  apply congrArg (fun roles => Syntax.formula roles F)
  funext i
  simp only [YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, prefixRouting, ForcingRelationSource.mapping_at]


theorem prefix_query {n k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context k)) (w a f z g b B L D S N C Q : Fin m)
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral n a)) (hf : Derives Γ (numeral k f))
    (hz : Derives Γ (empty z)) (hg : Derives Γ (numeral (k+n) g))
    (args : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (front : ∀ i : Fin n, Derives Γ (route i.val i.val w D L))
    (tail : ∀ i : Fin k, Derives Γ (route i.val (i.val+n) w S L))
    (raw : Derives Γ (PureQuotationSyntax.formula F w N)) (flat : Derives Γ (PureQuotationSyntax.formula (prefixQuote F) w C))
    (actual : Derives Γ (mixed w D S a f z b N Q)) : Derives Γ (mixed w B L z g z b C Q) := by
  refine mixed_routed_leaf hZ (prefixRouting n k) F w a f z g b B L D S N C Q hw ha hf hz hg args raw flat ?_ actual
  intro bound i
  cases bound
  · exact tail i
  · exact front i

private theorem with_first_fields {m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (n : Nat) (w D : Fin m) (hw : Derives Γ (omega w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (pos val : Fin n → Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ i, Derives Δ ((numeral i.val (pos i)).conj (field (r w) (r D) (pos i) (val i)))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  induction n with
  | zero => exact of_eq (Reverse.source_rename_id out) (use id Fin.elim0 Fin.elim0 hZ
      (fun h => of_eq (Reverse.source_rename_id _).symm h) (fun i => i.elim0))
  | succ n ih =>
    apply ih
    intro l Δ r pos val zf move previous
    have hω := of_eq (omega_rename _ r) (move hw)
    refine eliminate_objects zf 1 (fun s x => (Formula.mem (x 0) (s (r w))).conj (numeral n (x 0)))
      (SyntaxNumerals.exists_numeral zf n (r w) hω) (out.rename r) ?_
    intro j Ξ s x zf₁ up index
    let e := s ∘ r
    refine of_eq (rename_comp out r s).symm ?_
    refine eliminate_objects zf₁ 1 (fun t y => (Formula.mem (y 0) (t (e w))).conj (field (t (e w)) (t (e D)) (t (x 0)) (y 0)))
      (StructuralListFieldValues.exists_value zf₁ (e w) (e D) (x 0) (of_eq (omega_rename _ s) (up hω)) (.conjL index))
      (out.rename e) ?_
    intro k Θ t y zf₂ lift value
    let u := t ∘ s
    refine of_eq (rename_comp out e t).symm (use (t ∘ e) (Fin.lastCases (t (x 0)) (u ∘ pos))
      (Fin.lastCases (y 0) (u ∘ val)) zf₂ (fun h => of_eq (rename_comp _ e t) (lift (of_eq (rename_comp _ r s) (up (move h))))) ?_)
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.lastCases_last, Fin.val_last]
      exact .conjI (of_eq (numeral_rename _ _ t) (lift (.conjR index))) (.conjR value)
    · simp only [Fin.lastCases_castSucc, Fin.val_castSucc, Function.comp_apply]
      exact of_eq (by simp only [Formula.rename, numeral_rename, field_rename]; rfl)
        (lift (up (previous i)))

/-- Reuse the native field reader when the prefix comes from several checked tables. -/
theorem with_first_table_fields {m} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (n : Nat) (w D : Fin m) (hw : Derives Γ (omega w)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (pos value : Fin n → Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      (∀ i, Derives Δ ((numeral i.val (pos i)).conj (field (r w) (r D) (pos i) (value i)))) →
      Derives Δ (out.rename r)) : Derives Γ out :=
  with_first_fields zf n w D hw out use

/-- Use existing field proofs as the sources of the new prefix routes. -/
theorem with_routed_term_prefix {m n k} {Γ : Context m} {w z b size prior : Fin m}
    (zf : ZFContext.Evidence Γ) (hw : Derives Γ (omega w)) (width : Derives Γ (numeral k size))
    (args : Derives Γ (termList w size z b prior))
    (head tables positions : Fin n → Fin m) (indices : Fin n → Nat)
    (typedHead : ∀ i, Derives Γ (SyntaxTermSyntax.term w z b (head i)))
    (nums : ∀ i, Derives Γ (numeral (indices i) (positions i)))
    (fields : ∀ i, Derives Γ (field w (tables i) (positions i) (head i)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (a L : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (numeral (k+n) a) → Derives Δ (termList (r w) a (r z) (r b) L) →
      (∀ i : Fin n, Derives Δ (route (indices i) i.val (r w) (r (tables i)) L)) →
      (∀ i : Fin k, Derives Δ (route i.val (i.val+n) (r w) (r prior) L)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_prefix zf w z b size prior (List.ofFn head) hw args ?_ out ?_
  · intro value member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact typedHead i
  intro l Δ r a L zf₁ move prefix_
  have wt := of_eq (omega_rename _ r) (move hw)
  have len : ((List.ofFn head).map r).length = n := by simp only [List.length_map, List.length_ofFn]
  refine use r a L zf₁ move (len ▸ prefix_.length_numeral (of_eq (numeral_rename _ _ r) (move width)))
    prefix_.typed ?_ ?_
  · intro i
    let j : Fin ((List.ofFn head).map r).length := Fin.cast len.symm i
    apply route_head zf₁ wt prefix_ (indices i) j (r (tables i)) (r (positions i))
      (of_eq (numeral_rename _ _ r) (move (nums i)))
    simpa only [j, Fin.getElem_fin, Fin.val_cast, List.getElem_map, List.getElem_ofFn] using
      (of_eq (field_rename _ _ _ _ r) (move (fields i)))
  · intro i
    simpa only [len] using route_tail zf₁ wt prefix_ i.val

/-- Form one actual free assignment from the two checked lists. In the
filter only the three bound coordinates are read out; the ground list
is reused as the tail. -/
theorem with_prefix_assignment {m n k} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w a f z b D S : Fin m) (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral n a)) (hf : Derives Γ (numeral k f))
    (args : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z b D S)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (g L : Fin l), ZFContext.Evidence Δ →
      (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) → Derives Δ (numeral (k+n) g) →
      Derives Δ (termList (r w) g (r z) (r b) L) →
      (∀ i : Fin n, Derives Δ (route i.val i.val (r w) (r D) L)) →
      (∀ i : Fin k, Derives Δ (route i.val (i.val+n) (r w) (r S) L)) → Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_first_fields hZ n w D hw out ?_
  intro l Δ r pos val zf move fields
  have hω := of_eq (omega_rename _ r) (move hw)
  have typed := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (move args)
  have width := of_eq (numeral_rename _ _ r) (move ha)
  refine with_prefix zf (r w) (r z) (r b) (r f) (r S) (List.ofFn val) hω (.conjR typed) ?_ (out.rename r) ?_
  · intro term member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact SyntaxMixedImageCodeFields.field_type _ _ _ _ _ _ _ (.conjL typed)
      (SyntaxNumeralMembers.index_member zf n i (r a) (pos i) width (.conjL (fields i))) (.conjR (fields i))
  intro j Ξ s g L zf₁ up pref
  let e := s ∘ r
  have hω₁ := of_eq (omega_rename _ s) (up hω)
  refine of_eq (rename_comp out r s).symm (use e g L zf₁ (fun h => of_eq (rename_comp _ r s) (up (move h))) ?_ pref.typed ?_ ?_)
  · simpa only [List.length_map, List.length_ofFn] using pref.length_numeral (of_eq (numeral_rename _ _ e)
      (of_eq (rename_comp _ r s) (up (move hf))))
  · intro i
    let j' : Fin ((List.ofFn val).map s).length := Fin.cast (by simp) i
    have fieldAt := of_eq (field_rename _ _ _ _ s) (up (.conjR (fields i)))
    apply route_head zf₁ hω₁ pref i.val j' (e D) (s (pos i)) (of_eq (numeral_rename _ _ s) (up (.conjL (fields i))))
    simpa only [e, Function.comp_apply, j', Fin.getElem_fin, Fin.val_cast, List.getElem_map, List.getElem_ofFn] using fieldAt
  · intro i
    simpa only [e, Function.comp_apply, List.length_map, List.length_ofFn] using route_tail zf₁ hω₁ pref i.val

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

/-- Put a specified term ahead of the entire checked mixed assignment.
Every original slot is carried to the corresponding successor position. -/
theorem with_prepended_assignment {m n k} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    {w z b a f D S head : Fin m}
    (hw : Derives Γ (omega w)) (ha : Derives Γ (numeral n a)) (hf : Derives Γ (numeral k f))
    (args : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w a f z b D S))
    (term : Derives Γ (SyntaxTermSyntax.term w z b head)) (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (oldWidth oldTable width flat : Fin l),
      ZFContext.Evidence Δ → (∀ {F}, Derives Γ F → Derives Δ (F.rename r)) →
      Derives Δ (numeral (k+n+1) width) → Derives Δ (termList (r w) width (r z) (r b) flat) →
      Derives Δ (termList (r w) oldWidth (r z) (r b) oldTable) →
      Derives Δ (StructuralListSyntax.consCode (r w) (r head) oldTable flat) →
      (∀ i : Fin n, Derives Δ (route i.val (i.val+1) (r w) (r D) flat)) →
      (∀ i : Fin k, Derives Δ (route i.val (i.val+n+1) (r w) (r S) flat)) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  refine with_prefix_assignment zf w a f z b D S hw ha hf args out ?_
  intro l Δ r g L zf₁ move numeral_ typed front tail
  have wt := of_eq (omega_rename _ r) (move hw)
  have ht := of_eq (SyntaxTermSyntax.term_rename _ _ _ _ r) (move term)
  refine with_cons zf₁ (r w) (r z) (r b) g (r head) L wt ht typed (out.rename r) ?_
  intro k' Θ s size value zf₂ step successor_ cell expanded
  let e := s ∘ r
  have original := of_eq (termList_rename _ _ _ _ _ s) (step typed)
  have omega' := of_eq (omega_rename _ s) (step wt)
  let pref : Prefix Θ (e w) (e z) (e b) (s g) (s L) [e head] size value :=
    .cons (.base original) (of_eq (SyntaxTermSyntax.term_rename _ _ _ _ s) (step ht)) successor_ cell expanded
  have shift {i j : Nat} {T : Fin l} (routeHere : Derives Δ (route i j (r w) T L)) :
      Derives Θ (route i (j+1) (e w) (s T) value) :=
    route_compose zf₂ omega' (of_eq (route_rename _ _ _ _ _ s) (step routeHere)) (route_tail zf₂ omega' pref j)
  exact of_eq (rename_comp out r s).symm (use e (s g) (s L) size value zf₂
    (fun h => of_eq (rename_comp _ r s) (step (move h)))
    (SyntaxNumeralSyntax.intro_succ (k+n) _ _ (of_eq (numeral_rename _ _ s) (step numeral_)) successor_)
    expanded original cell (fun i => shift (front i)) (fun i => shift (tail i)))

/-- Compare two mixed queries by prefixing the target bound table to its free
table. Each source slot is read at its specified target position. -/
theorem compare_prefixed_queries {m n k N K} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (bd : Fin n → Fin (K+N)) (fr : Fin k → Fin (K+N))
    (F : PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context k))
    (H : PureSyntaxQuotation.Fm (fo_bound_context N) (fo_bound_context K))
    (syntaxEq : routedQuote bd fr F = prefixQuote H)
    {w z b a f A size nil D S T U raw code Q O : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (emptyTable : Derives Γ (termList w z z b nil))
    (ha : Derives Γ (numeral n a)) (hf : Derives Γ (numeral k f)) (hA : Derives Γ (numeral N A))
    (hSize : Derives Γ (numeral K size))
    (via : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (L : Fin l), ZFContext.Evidence Δ →
      (∀ {P}, Derives Γ P → Derives Δ (P.rename r)) →
      (∀ i : Fin N, Derives Δ (route i.val i.val (r w) (r T) L)) →
      (∀ i : Fin K, Derives Δ (route i.val (i.val+N) (r w) (r U) L)) →
      (∀ i, Derives Δ (route i.val (bd i).val (r w) (r D) L)) ∧ (∀ i, Derives Δ (route i.val (fr i).val (r w) (r S) L)))
    (source : Derives Γ (PureQuotationSyntax.formula F w raw)) (target : Derives Γ (PureQuotationSyntax.formula H w code))
    (query : Derives Γ (mixed w D S a f z b raw Q)) (other : Derives Γ (mixed w T U A size z b code O)) :
    Derives Γ (.equal O Q) := by
  let flat := prefixQuote H
  let goal := Formula.equal O Q
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree flat) w hw goal ?_
  intro l Δ r codes zf₁ move quotes
  have ω₁ := of_eq (omega_rename _ r) (move hw)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (move other)))
  refine with_prefix_assignment zf₁ _ _ _ _ _ _ _ ω₁ (of_eq (numeral_rename _ _ r) (move hA))
    (of_eq (numeral_rename _ _ r) (move hSize)) lists (goal.rename r) ?_
  intro d Θ s g L zf₂ up width typed front tail
  let e := s ∘ r
  have pass {P : Formula m} (h : Derives Γ P) := of_eq (rename_comp P r s) (up (move h))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have readFlat : Derives Θ (PureQuotationSyntax.formula flat (e w) (s (codes 0))) :=
    of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (up (quotes 0))
  have direct := prefix_query zf₂ H _ _ _ _ _ _ _ _ _ _ _ _ _ wt (of_eq (numeral_rename _ _ e) (pass hA))
    (of_eq (numeral_rename _ _ e) (pass hSize)) zero width (.conjI (of_eq (termList_rename _ _ _ _ _ e) (pass emptyTable)) typed)
    front tail (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass target)) readFlat (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (pass other))
  let slots := variableRouting bd fr
  refine align_routed_leaf zf₂ slots F _ _ _ _ _ _ _ _ _ _ _ _ _ _ wt (of_eq (numeral_rename _ _ e) (pass ha))
    (of_eq (numeral_rename _ _ e) (pass hf)) zero width (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass source))
    (of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ (e w) (s (codes 0))) syntaxEq.symm) readFlat) ?_ direct
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (pass query))
  obtain ⟨fromBound, fromFree⟩ := via e L zf₂ pass front tail
  intro which i
  cases which
  · exact fromFree i
  · exact fromBound i

/-- Bound and free slots that stay in their respective target tables. -/
theorem compare_routed_queries {m n k N K} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (bd : Fin n → Fin N) (fr : Fin k → Fin K)
    (F : PureSyntaxQuotation.Fm (fo_bound_context n) (fo_bound_context k))
    (H : PureSyntaxQuotation.Fm (fo_bound_context N) (fo_bound_context K))
    (syntaxEq : routedQuote (fun i => (bd i).castLE (Nat.le_add_left N K)) (fun i => (fr i).addNat N) F = prefixQuote H)
    {w z b a f A size nil D S T U raw code Q O : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (emptyTable : Derives Γ (termList w z z b nil))
    (ha : Derives Γ (numeral n a)) (hf : Derives Γ (numeral k f)) (hA : Derives Γ (numeral N A))
    (hSize : Derives Γ (numeral K size))
    (bound : ∀ i, Derives Γ (route i.val (bd i).val w D T)) (free : ∀ i, Derives Γ (route i.val (fr i).val w S U))
    (source : Derives Γ (PureQuotationSyntax.formula F w raw)) (target : Derives Γ (PureQuotationSyntax.formula H w code))
    (query : Derives Γ (mixed w D S a f z b raw Q)) (other : Derives Γ (mixed w T U A size z b code O)) :
    Derives Γ (.equal O Q) := by
  refine compare_prefixed_queries zf (fun i => (bd i).castLE (Nat.le_add_left N K)) (fun i => (fr i).addNat N)
    F H syntaxEq hw hz emptyTable ha hf hA hSize ?_ source target query other
  intro l Δ r L zf₁ move front tail
  have wt := of_eq (omega_rename _ r) (move hw)
  exact ⟨fun i => route_compose zf₁ wt (of_eq (route_rename _ _ _ _ _ r) (move (bound i))) (front (bd i)),
    fun i => route_compose zf₁ wt (of_eq (route_rename _ _ _ _ _ r) (move (free i))) (tail (fr i))⟩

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
  have args₂ := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ t) (move args)
  have width₂ := of_eq (numeral_rename _ _ t) (move width)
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

private theorem congruencePreorder_transport {k : Nat} (equality : Bool) (R : Formula (k+2)) :
    let s := congruencePreorderRouting k
    (ForcingPreorderCode.template R).substituteMapped s.boundMap s.freeMap =
      congruenceQuote (congruenceLeaf equality R 0) := by
  change (ForcingPreorderCode.template R).substituteMapped ForcingRelationSource.emptyMap _ =
    congruenceQuote ((ForcingPreorderCode.source R).rename (congruenceFreeSlot k))
  rw [ForcingPreorderCode.template_as_source, congruenceQuote, Syntax.rename]
  exact ForcingRelationSource.source_substitute (ForcingPreorderCode.source R)
    (fun i => .fvar (fo_bound_variable (congruenceFreeSlot k i)))

private theorem congruence_open_proof {k : Nat} (equality : Bool) (R : Formula (k+2)) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF []
      (congruenceQuote (congruenceBody equality R)) := by
  let P := congruenceFreeSlot k (Fin.last k).castSucc
  let pc := congruenceFreeSlot k (Fin.last (k+1))
  let params := fun i : Fin k => congruenceFreeSlot k i.castSucc.castSucc
  apply NativeProofQuotation.from_source_closure (congruenceBody equality R) P
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro v hPre hX hY hOld
  let mem := (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem
  have pre : ForcingAtomicBasic.PreorderOn (M := M) R (fun i => v (params i)) (v P) := by
    change Formula.Realize mem v (congruenceLeaf equality R 0) at hPre
    have hReal := (DefinableMinimaChoice.realize_rename mem (ForcingPreorderCode.source R)
      (congruenceFreeSlot k) v).mp hPre
    exact (ForcingAtomicBasic.preorder_semantics (M := M) (v ∘ congruenceFreeSlot k) R
      (fun j => j.castSucc.castSucc) (Fin.last k).castSucc).mp hReal
  have atom (i : Fin 4) : Formula.Realize mem v (congruenceLeaf equality R i.succ) ↔
      ForcingAtomicRelations.Forces (congruenceAtomTag equality i) R (fun j => v (params j))
      (v P) (v (congruenceBoundSlot k i 1)) (v (congruenceBoundSlot k i 0)) (v pc) := by
    change Formula.Realize mem v ((ForcingAtomicCode.sourceTemplate (congruenceAtomTag equality i) R).rename
      (congruenceAtomRename k i)) ↔ _
    refine (DefinableMinimaChoice.realize_rename mem _ _ v).trans ?_
    unfold ForcingAtomicCode.sourceTemplate
    rw [ForcingAtomicRelations.forces_semantics]
    simp only [congruenceAtomRename, Fin.lastCases_castSucc, Fin.lastCases_last, params, P, pc]
  have eqX := (atom 0).mp hX
  have eqY := (atom 1).mp hY
  have old := (atom 2).mp hOld
  apply (atom 3).mpr
  cases equality
  · exact (ForcingAtomicLaws.mem_congr_right hM pre eqY).mp
      ((ForcingAtomicLaws.mem_congr_left hM pre eqX).mp old)
  · exact ForcingAtomicLaws.eq_trans hM pre (ForcingAtomicBasic.eq_symm hM eqX)
      (ForcingAtomicLaws.eq_trans hM pre old eqY)


private def congruenceTail {k : Nat} (equality : Bool) (R : Formula (k+2)) :
    Fin 5 → PureSyntaxQuotation.Fm [] (fo_bound_context (k+6)) :=
  let F := congruenceLeaf equality R
  let last := F 4
  let third := (F 3).imp last
  let second := (F 2).imp third
  let first := (F 1).imp second
  fun i => congruenceQuote
    (five (congruenceBody equality R) first second third last i)

private theorem congruence_tail_imp {k : Nat} (equality : Bool) (R : Formula (k+2)) (i : Fin 4) :
    congruenceTail equality R i.castSucc =
      .imp (congruenceQuote (congruenceLeaf equality R i.castSucc))
        (congruenceTail equality R i.succ) := by
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) i

/-- Instantiate a four-premise native implication on one actual mixed
assignment. Each premise and the conclusion use its own original query. -/
theorem replay_shared_implications {n m k} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (leaves chain : Fin (k+1) → PureSyntaxQuotation.Fm [] (fo_bound_context n))
    (shape : ∀ i : Fin k, chain i.castSucc = .imp (leaves i.castSucc) (chain i.succ))
    (last : chain (Fin.last k) = leaves (Fin.last k))
    (proof : YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (chain 0))
    (w z g b B L G : Fin m) (N Q : Fin (k+1) → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (numeral n g))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hq : ∀ i, Derives Γ (PureQuotationSyntax.formula (leaves i) w (N i)))
    (hr : ∀ i, Derives Γ (mixed w B L z g z b (N i) (Q i)))
    (pRoot : ∀ i : Fin k, Derives Γ (implication test w z b G (Q i.castSucc))) :
    Derives Γ (implication test w z b G (Q (Fin.last k))) := by
  let out := implication test w z b G (Q (Fin.last k))
  let trees := fun i : Fin k => PureSyntaxQuotation.formulaTree (chain i.castSucc)
  refine ProjectCompilerQuotation.eliminate_quotations hZ k trees w hw out ?_
  intro l Δ r values hZ1 lift hTrees
  let tails : Fin (k+1) → Fin l := Fin.lastCases (r (N (Fin.last k))) values
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have length1 := of_eq (numeral_rename _ _ r) (lift hg)
  have hm1 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift hm)
  have leaf (i : Fin (k+1)) := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift (hq i))
  have tail (i : Fin (k+1)) : Derives Δ (PureQuotationSyntax.formula (chain i) (r w) (tails i)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [tails, Fin.lastCases_last] using
        of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ (r w) (r (N (Fin.last k)))) last.symm)
          (leaf (Fin.last k))
    · have quoted : Derives Δ
          (PureQuotationSyntax.formula (chain j.castSucc) (r w) (values j)) := hTrees j
      simpa only [tails, Fin.lastCases_castSucc] using quoted
  have ctor (i : Fin k) : Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w)
      (r (N i.castSucc)) (tails i.succ) (tails i.castSucc)) := by
    let A := leaves i.castSucc
    let F := chain i.succ
    exact OriginalQuotationNodeFields.tree_to_constructor hZ1 7
      [PureSyntaxQuotation.formulaTree A, PureSyntaxQuotation.formulaTree F] (r w) (tails i.castSucc)
      (SyntaxAtomSyntax.two (r (N i.castSucc)) (tails i.succ)) hw1
      (.conjI (leaf i.castSucc) (.conjI (tail i.succ) (.eqRefl _)))
      (of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ (r w) (tails i.castSucc))
        (shape i)) (tail i.castSucc))
  have input (i : Fin k) : Derives Δ (SyntaxMixedFormulaOutputSyntax.input (r w) (r B) (r L)
      (r z) (r g) (r z) (r b) (tails i.castSucc)) :=
    .conjI (PureQuotationFormulaTyping.formula_type hZ1 (chain i.castSucc)
      (r w) (r z) (r g) (tails i.castSucc) hw1 hz1
      (of_eq (congrArg (numeral · (r g)) (context_length n).symm) length1)
      (tail i.castSucc)) hm1
  have endQuery : Derives Δ (mixed (r w) (r B) (r L) (r z) (r g) (r z) (r b)
      (tails (Fin.last k)) (r (Q (Fin.last k)))) := by
    simpa only [tails, Fin.lastCases_last] using
      of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (lift (hr (Fin.last k)))
  refine with_chain hZ1 (r w) (r z) (r g) (r b) (r B) (r L) (r (Q (Fin.last k))) k
    (fun i => r (N i.castSucc)) (fun i => r (Q i.castSucc)) tails hw1 input ctor
    (fun i => of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (lift (hr i.castSucc)))
    endQuery (out.rename r) ?_
  intro l1 Δ1 s vs hZ2 move hEnd hNodes hMix
  let e := s ∘ r
  have pass {F : Formula m} (pr : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift pr))
  have result := ForcingAtomicMono.at_shared_proof hZ2 proof
    (e w) (e z) (e g) (e b) (e B) (e L) (s (tails 0)) (e G) (fun i => e (Q i.castSucc)) vs
    (of_eq (omega_rename w e) (pass hw)) (of_eq (empty_rename z e) (pass hz))
    (of_eq ((numeral_rename _ _ e).trans (congrArg (numeral · (e g)) (context_length n).symm)) (pass hg))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move (tail 0))) hMix
    (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (pass hG)) hNodes
    (fun i => of_eq (implication_rename _ _ _ _ _ _ e) (pass (pRoot i)))
  exact of_eq (rename_comp out r s).symm
    (of_eq (implication_rename _ _ _ _ _ _ e).symm
      (of_eq (congrArg (implication test (e w) (e z) (e b) (e G)) hEnd) result))

private theorem replay_congruence {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w z g b B L G : Fin m) (N Q : Fin 5 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hg : Derives Γ (numeral (k+6) g))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hq : ∀ i, Derives Γ
      (PureQuotationSyntax.formula (congruenceQuote (congruenceLeaf equality R i)) w (N i)))
    (hr : ∀ i, Derives Γ (mixed w B L z g z b (N i) (Q i)))
    (pRoot : ∀ i : Fin 4, Derives Γ (implication test w z b G (Q i.castSucc))) :
    Derives Γ (implication test w z b G (Q 4)) := by
  exact replay_shared_implications hZ (fun i => congruenceQuote (congruenceLeaf equality R i))
    (congruenceTail equality R) (congruence_tail_imp equality R) rfl (congruence_open_proof equality R)
    w z g b B L G N Q hw hz hg hm hG hq hr pRoot

/-- Transfer the original atom's Root across both forced equalities at a
single selected condition. The five input queries share the actual free
table. The variable routes use the four names present in those queries. -/
private theorem congruence_from_direct_queries {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w z f b B S Pre G : Fin m)
    (x a D N A : Fin 4 → Fin m) (P : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f))
    (hx : ∀ i, Derives Γ (SyntaxTermSyntax.term w z b (x i)))
    (ha : ∀ i, Derives Γ (numeral 2 (a i)))
    (hD : ∀ i, Derives Γ (SyntaxForestSyntax.forest 2 w (x ∘ congruenceArgs i) (D i)))
    (hP : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template R) w P))
    (hPre : Derives Γ (mixed w B S z f z b P Pre))
    (hq : ∀ i, Derives Γ
      (PureQuotationSyntax.formula (ForcingAtomicCode.template (congruenceAtomTag equality i) R) w (N i)))
    (hAt : ∀ i, Derives Γ (mixed w (D i) S (a i) f z b (N i) (A i)))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (pPre : Derives Γ (implication test w z b G Pre))
    (pX : Derives Γ (implication test w z b G (A 0)))
    (pY : Derives Γ (implication test w z b G (A 1)))
    (pOld : Derives Γ (implication test w z b G (A 2))) :
    Derives Γ (implication test w z b G (A 3)) := by
  let out := implication test w z b G (A 3)
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal w B S z f z b P Pre hPre)
  refine with_prefix hZ w z b f S (List.ofFn x) hw (.conjR tables) ?_ out ?_
  · intro X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    exact hx i
  intro l Δ r g L hZ1 lift pref
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have hf1 := of_eq (numeral_rename _ _ r) (lift hf)
  have hg1 : Derives Δ (numeral (k+6) g) := by simpa using pref.length_numeral hf1
  have tables1 : Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) :=
    .conjI (of_eq (termList_rename _ _ _ _ _ r) (lift (.conjL tables))) pref.typed
  have freeRoute (j : Fin (k+2)) :
      Derives Δ (route j.val (congruenceFreeSlot k j).val (r w) (r S) L) := by
    simpa only [congruenceFreeSlot, Fin.val_addNat, List.length_map, List.length_ofFn] using
      route_tail hZ1 hw1 pref j.val
  have boundRoute (i : Fin 4) (j : Fin 2) :
      Derives Δ (route j.val (congruenceBoundSlot k i j).val (r w) (r (D i)) L) := by
    let toPos (p : Fin 4) : Fin ((List.ofFn x).map r).length := Fin.cast (by simp) p
    let pos := toPos (congruenceArgs i j)
    have atSlot (p : Fin 4) : r (x p) =
        ((List.ofFn x).map r)[toPos p] := by
      refine Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)))) p
    have same : r ((x ∘ congruenceArgs i) j) = ((List.ofFn x).map r)[pos] :=
      atSlot (congruenceArgs i j)
    exact route_forest hZ1 hw1 pref j pos (r (D i)) (r ∘ x ∘ congruenceArgs i) same
      (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (lift (hD i)))
  let quote (i : Fin 5) := congruenceQuote (congruenceLeaf equality R i)
  refine ProjectCompilerQuotation.eliminate_quotations hZ1 5
    (fun i => PureSyntaxQuotation.formulaTree (quote i)) (r w) hw1 (out.rename r) ?_
  intro l1 Δ1 s values hZ2 move hValues
  let e := s ∘ r
  have carry {F : Formula m} (pr : Derives Γ F) : Derives Δ1 (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift pr))
  have hw2 := of_eq (omega_rename _ s) (move hw1)
  have hz2 := of_eq (empty_rename _ s) (move hz1)
  have hf2 := of_eq (numeral_rename _ _ s) (move hf1)
  have hg2 := of_eq (numeral_rename _ _ s) (move hg1)
  have hm2 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ s) (move tables1)
  have hFree (j : Fin (k+2)) := of_eq (route_rename _ _ _ _ _ s) (move (freeRoute j))
  have hBound (i : Fin 4) (j : Fin 2) := of_eq (route_rename _ _ _ _ _ s) (move (boundRoute i j))
  have pre := mixed_routed_leaf hZ2 (congruencePreorderRouting k) (ForcingPreorderCode.template R)
    (e w) (e z) (e f) (e z) (s g) (e b) (e B) (s L) (e B) (e S) (e P) (values 0) (e Pre)
    hw2 hz2 hf2 hz2 hg2 hm2 (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (carry hP))
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (e w) (values 0))
      (congruencePreorder_transport equality R).symm) (hValues 0))
    (by
      intro bound
      cases bound
      · exact hFree
      · exact fun j => Fin.elim0 j)
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (carry hPre))
  have atom (i : Fin 4) : Derives Δ1 (mixed (e w) (e B) (s L) (e z) (s g) (e z) (e b) (values i.succ) (e (A i))) :=
    mixed_routed_leaf hZ2 (congruenceRouting k i) (ForcingAtomicCode.template (congruenceAtomTag equality i) R)
      (e w) (e (a i)) (e f) (e z) (s g) (e b) (e B) (s L) (e (D i)) (e S) (e (N i)) (values i.succ) (e (A i))
      hw2 (of_eq (numeral_rename _ _ e) (carry (ha i))) hf2 hz2 hg2 hm2
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (carry (hq i)))
      (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (e w) (values i.succ))
        (congruenceAtom_transport equality R i).symm) (hValues i.succ))
      (by
        intro bound
        cases bound
        · exact hFree
        · exact hBound i)
      (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (carry (hAt i)))
  let Q : Fin 5 → Fin l1 := Fin.cases (e Pre) (e ∘ A)
  have roots (i : Fin 4) : Derives Δ1 (implication test (e w) (e z) (e b) (e G) (Q i.castSucc)) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i
    all_goals apply of_eq (implication_rename _ _ _ _ _ _ e)
    · exact carry pPre
    · exact carry pX
    · exact carry pY
    · exact carry pOld
  exact of_eq (rename_comp out r s).symm
    (of_eq (implication_rename _ _ _ _ _ _ e).symm
      (replay_congruence hZ2 equality R (e w) (e z) (s g) (e b) (e B) (s L) (e G) values Q hw2 hz2 hg2 hm2
        (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (carry hG)) hValues
        (fun i => Fin.cases pre atom i) roots))


private theorem with_direct_atomic_queries {k m n} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Fin n → Bool) (R : Formula (k+2)) (w f z b S : Fin m)
    (a D x y F : Fin n → Fin m)
    (runs : ∀ i, Derives Γ (ForcingAtomicMono.direct (equality i) R w (a i) f z b (D i) S (x i) (y i) (F i)))
    (out : Formula m)
    (use : ∀ {l} {Δ : Context l} (r : Fin m → Fin l) (rows : Fin n → Fin 5 → Fin l),
      ZFContext.Evidence Δ → (∀ {J : Formula m}, Derives Γ J → Derives Δ (J.rename r)) →
      (∀ i, Derives Δ (ForcingAtomicMono.directData (equality i) R (r w) (r (a i)) (r f)
        (r z) (r b) (r (D i)) (r S) (r (x i)) (r (y i)) (r (F i)) (rows i))) →
      Derives Δ (out.rename r)) : Derives Γ out := by
  induction n generalizing m with
  | zero =>
    exact of_eq (Reverse.source_rename_id out)
      (use id Fin.elim0 hZ (fun J => of_eq (Reverse.source_rename_id _).symm J) (fun i => Fin.elim0 i))
  | succ n ih =>
    refine ih hZ (fun i => equality i.succ) w f z b S
      (fun i => a i.succ) (fun i => D i.succ) (fun i => x i.succ) (fun i => y i.succ)
      (fun i => F i.succ) (fun i => runs i.succ) out ?_
    intro l Δ r tails hZ1 lift ht
    have hRun := of_eq (ForcingAtomicMono.direct_rename (equality 0) R _ _ _ _ _ _ _ _ _ _ r) (lift (runs 0))
    refine eliminate_objects hZ1 5 (fun s row => ForcingAtomicMono.directData (equality 0) R
      (s (r w)) (s (r (a 0))) (s (r f)) (s (r z)) (s (r b)) (s (r (D 0))) (s (r S))
      (s (r (x 0))) (s (r (y 0))) (s (r (F 0))) row) hRun (out.rename r) ?_
    intro l1 Δ1 s head hZ2 move hh
    let e := s ∘ r
    have carry {J : Formula m} (pr : Derives Γ J) : Derives Δ1 (J.rename e) :=
      of_eq (rename_comp J r s) (move (lift pr))
    exact of_eq (rename_comp out r s).symm
      (use e (Fin.cases head (fun i => s ∘ tails i)) hZ2 carry
        (fun i => Fin.cases hh (fun j =>
          of_eq (ForcingAtomicMono.directData_rename (equality j.succ) R _ _ _ _ _ _ _ _ _ _ (tails j) s)
            (move (ht j))) i))

/-- Apply the original atomic congruence laws to four actual compiler queries.
The operand images are those of the supplied internal term substitutions. -/
theorem congruence_from_compiled_queries {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (equality : Bool) (R : Formula (k+2)) (w z f b B S P Pre G : Fin m)
    (names a T x y C A : Fin 4 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f))
    (hx : ∀ i, Derives Γ (SyntaxTermSyntax.term w (a i) z (x i)))
    (hy : ∀ i, Derives Γ (SyntaxTermSyntax.term w (a i) z (y i)))
    (atX : ∀ i, Derives Γ (substituted w (T i) S (a i) f z b (x i) (names (congruenceArgs i 1))))
    (atY : ∀ i, Derives Γ (substituted w (T i) S (a i) f z b (y i) (names (congruenceArgs i 0))))
    (hc : ∀ i, Derives Γ (ForcingAtomicCode.compiled (congruenceAtomTag equality i) R w (a i) (x i) (y i) (C i)))
    (hAt : ∀ i, Derives Γ (mixed w (T i) S (a i) f z b (C i) (A i)))
    (hP : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template R) w P))
    (hPre : Derives Γ (mixed w B S z f z b P Pre))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (pPre : Derives Γ (implication test w z b G Pre))
    (pX : Derives Γ (implication test w z b G (A 0)))
    (pY : Derives Γ (implication test w z b G (A 1)))
    (pOld : Derives Γ (implication test w z b G (A 2))) :
    Derives Γ (implication test w z b G (A 3)) := by
  let out := implication test w z b G (A 3)
  have direct (i : Fin 4) := ForcingAtomicMono.direct_from_compiled hZ
    (congruenceAtomTag equality i) R w (a i) f z b (T i) S (x i) (y i) (C i) (A i)
    hw hz hf (hc i) (hx i) (hy i) (hAt i)
  refine with_direct_atomic_queries hZ (congruenceAtomTag equality) R w f z b S a T x y A direct out ?_
  intro l Δ r rows hZ1 lift hRows
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have actX (i : Fin 4) := Derives.conjL (.conjR (.conjR (hRows i)))
  have actY (i : Fin 4) := Derives.conjL (.conjR (.conjR (.conjR (hRows i))))
  have eqX (i : Fin 4) := SyntaxCodedMixedTermUnique.unique hZ1 (r w) (r (T i)) (r S)
    (r (a i)) (r f) (r z) (r b) (r (x i)) (rows i 2) (r (names (congruenceArgs i 1))) hw1
    (actX i) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (atX i)))
  have eqY (i : Fin 4) := SyntaxCodedMixedTermUnique.unique hZ1 (r w) (r (T i)) (r S)
    (r (a i)) (r f) (r z) (r b) (r (y i)) (rows i 3) (r (names (congruenceArgs i 0))) hw1
    (actY i) (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (atY i)))
  have forest (i : Fin 4) : Derives Δ (SyntaxForestSyntax.forest 2 (r w)
      ((r ∘ names) ∘ congruenceArgs i) (rows i 4)) := by
    have result := pair_forest_subst (r w) (rows i 4)
      (r (names (congruenceArgs i 1))) (r (names (congruenceArgs i 0))) (rows i 2) (rows i 3)
      (eqX i) (eqY i) (.conjL (.conjR (.conjR (.conjR (.conjR (hRows i))))))
    have fields : SetLanguage.args2 (r (names (congruenceArgs i 0))) (r (names (congruenceArgs i 1))) =
        (r ∘ names) ∘ congruenceArgs i := by
      funext j
      exact Fin.cases rfl (Fin.cases rfl (fun p => Fin.elim0 p)) j
    exact of_eq (congrArg (fun args => SyntaxForestSyntax.forest 2 (r w) args (rows i 4)) fields) result
  have term (i : Fin 4) : Derives Δ (SyntaxTermSyntax.term (r w) (r z) (r b) (r (names i))) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i
    · exact SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _
        (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (atX 0)))
    · exact SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _
        (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (atY 0)))
    · exact SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _
        (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (atX 1)))
    · exact SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _
        (of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift (atY 1)))
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (congruence_from_direct_queries hZ1 equality R (r w) (r z) (r f) (r b) (r B) (r S) (r Pre) (r G)
      (r ∘ names) (fun i => rows i 0) (fun i => rows i 4) (fun i => rows i 1) (r ∘ A) (r P)
      hw1 (of_eq (empty_rename _ r) (lift hz)) (of_eq (numeral_rename _ _ r) (lift hf)) term
      (fun i => .conjL (hRows i)) forest (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hP))
      (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (lift hPre)) (fun i => .conjL (.conjR (hRows i)))
      (fun i => .conjR (.conjR (.conjR (.conjR (.conjR (hRows i))))))
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (lift hG))
      (of_eq (implication_rename _ _ _ _ _ _ r) (lift pPre))
      (of_eq (implication_rename _ _ _ _ _ _ r) (lift pX)) (of_eq (implication_rename _ _ _ _ _ _ r) (lift pY))
      (of_eq (implication_rename _ _ _ _ _ _ r) (lift pOld)))

-- For the empty-name argument the common table is [right name, left name]
-- followed by the original relation parameters, carrier, and condition.
private def emptyMemberBound (k : Nat) (i : Fin 2) : Fin (k+4) := i.castLE (by omega)
private def emptyMemberFree (k : Nat) (i : Fin (k+2)) : Fin (k+4) := i.addNat 2

private def emptyMemberRename (k : Nat) : Fin (k+4) → Fin (k+4) :=
  Fin.lastCases 0 (Fin.lastCases 1 (emptyMemberFree k))

def emptyNameTemplate : PureSyntaxQuotation.Fm [] (fo_bound_context 1) :=
  congruenceQuote (empty (0 : Fin 1))

private def emptyMemberHead {k : Nat} (R : Formula (k+2)) (i : Fin 3) : Formula (k+4) :=
  Fin.cases ((ForcingPreorderCode.source R).rename (emptyMemberFree k))
    (Fin.cases (empty 0) (fun _ => (ForcingAtomicCode.sourceTemplate false R).rename (emptyMemberRename k))) i

private def emptyMemberTail {k : Nat} (R : Formula (k+2)) (i : Fin 4) :
    PureSyntaxQuotation.Fm [] (fo_bound_context (k+4)) :=
  let F := emptyMemberHead R
  let refute := (F 2).imp .bot
  let givenEmpty := (F 1).imp refute
  congruenceQuote (Fin.cases ((F 0).imp givenEmpty) (Fin.cases givenEmpty (Fin.cases refute (fun _ => .bot))) i)

private theorem empty_member_tail_imp {k : Nat} (R : Formula (k+2)) (i : Fin 3) :
    emptyMemberTail R i.castSucc =
      .imp (congruenceQuote (emptyMemberHead R i)) (emptyMemberTail R i.succ) := by
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem empty_member_open_proof {k : Nat} (R : Formula (k+2)) :
    YesMetaZFC.Logic.FirstOrder.Derives nativeZF [] (emptyMemberTail R 0) := by
  let P := emptyMemberFree k (Fin.last k).castSucc
  let pc := emptyMemberFree k (Fin.last (k+1))
  let params := fun i : Fin k => emptyMemberFree k i.castSucc.castSucc
  let body : Formula (k+4) := (emptyMemberHead R 0).imp
    ((emptyMemberHead R 1).imp ((emptyMemberHead R 2).imp .bot))
  apply NativeProofQuotation.from_source_closure body P
  apply ModelTransfer.derives
  intro M hM
  apply (Translation.realizes_sentence M _).mpr
  apply (GodelDefOutput.close_semantics _ _).mpr
  intro v hPre hEmpty hMember
  let mem := (YesMetaZFC.SetTheory.Definitional.Project.FirstOrderSemantics.reduct M).mem
  have pre : ForcingAtomicBasic.PreorderOn (M := M) R (fun i => v (params i)) (v P) := by
    change Formula.Realize mem v ((ForcingPreorderCode.source R).rename (emptyMemberFree k)) at hPre
    exact (ForcingAtomicBasic.preorder_semantics (M := M) (v ∘ emptyMemberFree k) R
      (fun j => j.castSucc.castSucc) (Fin.last k).castSucc).mp
      ((DefinableMinimaChoice.realize_rename mem _ _ v).mp hPre)
  have he : ForcingWithTopCarrier.Empty (M := M) (v 0) :=
    (ForcingWithTopCarrier.empty_semantics (M := M) v 0).mp hEmpty
  have hMem : ForcingAtomicRelations.Forces false R (fun i => v (params i)) (v P) (v 1) (v 0) (v pc) := by
    change Formula.Realize mem v ((ForcingAtomicCode.sourceTemplate false R).rename (emptyMemberRename k)) at hMember
    have hm := (DefinableMinimaChoice.realize_rename mem _ _ v).mp hMember
    unfold ForcingAtomicCode.sourceTemplate at hm
    rw [ForcingAtomicRelations.forces_semantics] at hm
    simpa only [Function.comp_apply, emptyMemberRename, Fin.lastCases_last, Fin.lastCases_castSucc, params, P, pc] using hm
  exact ForcingBasicSetAxioms.not_mem_empty hM pre he hMem

private theorem replay_empty_member_refutation {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z g b B L G Bot Reject : Fin m) (N Q : Fin 3 → Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (hg : Derives Γ (numeral (k+4) g))
    (hm : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hBot : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w Bot))
    (hReject : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w (Q 2) Bot Reject))
    (hq : ∀ i, Derives Γ (PureQuotationSyntax.formula (congruenceQuote (emptyMemberHead R i)) w (N i)))
    (hr : ∀ i, Derives Γ (mixed w B L z g z b (N i) (Q i)))
    (pPre : Derives Γ (implication test w z b G (Q 0)))
    (pEmpty : Derives Γ (implication test w z b G (Q 1))) :
    Derives Γ (implication test w z b G Reject) := by
  let out := implication test w z b G Reject
  let trees := fun i : Fin 3 => PureSyntaxQuotation.formulaTree (emptyMemberTail R i.castSucc)
  have hLen : (fo_bound_context (k+4)).length = k+4 := context_length _
  refine ProjectCompilerQuotation.eliminate_quotations hZ 3 trees w hw out ?_
  intro l Δ r values hZ1 lift hTrees
  let tails : Fin 4 → Fin l := Fin.lastCases (r Bot) values
  have hw1 := of_eq (omega_rename w r) (lift hw)
  have hz1 := of_eq (empty_rename z r) (lift hz)
  have hg1 := of_eq (numeral_rename _ _ r) (lift hg)
  have len1 := of_eq (congrArg (numeral · (r g)) hLen.symm) hg1
  have hm1 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ r) (lift hm)
  have hb := of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hBot)
  have tail (i : Fin 4) : Derives Δ (PureQuotationSyntax.formula (emptyMemberTail R i) (r w) (tails i)) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hb
    · have q : Derives Δ (PureQuotationSyntax.formula (emptyMemberTail R j.castSucc) (r w) (values j)) := hTrees j
      simpa only [tails, Fin.lastCases_castSucc] using q
  have node (i : Fin 3) : Derives Δ (SyntaxLogicalSyntax.binaryCode 2 (r w)
      (r (N i)) (tails i.succ) (tails i.castSucc)) :=
    OriginalQuotationNodeFields.tree_to_constructor hZ1 7
      [PureSyntaxQuotation.formulaTree (congruenceQuote (emptyMemberHead R i)),
        PureSyntaxQuotation.formulaTree (emptyMemberTail R i.succ)] (r w) (tails i.castSucc)
      (SyntaxAtomSyntax.two (r (N i)) (tails i.succ)) hw1
      (.conjI (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift (hq i)))
        (.conjI (tail i.succ) (.eqRefl _)))
      (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (r w) (tails i.castSucc))
        (empty_member_tail_imp R i)) (tail i.castSucc))
  have typed (i : Fin 4) := PureQuotationFormulaTyping.formula_type hZ1 (emptyMemberTail R i)
    (r w) (r z) (r g) (tails i) hw1 hz1 len1 (tail i)
  have botCtor := OriginalQuotationNodeFields.tree_to_constructor hZ1 0 [] (r w) (r Bot) Fin.elim0 hw1 (.eqRefl _) hb
  have botRun := SyntaxMixedFormulaNullary.intro_self hZ1 false (r w) (r B) (r L)
    (r z) (r g) (r z) (r b) (r Bot) hw1 (.conjI (typed 3) hm1) botCtor
  refine with_chain hZ1 (r w) (r z) (r g) (r b) (r B) (r L) (r Bot) 3
    (r ∘ N) (r ∘ Q) tails hw1 (fun i => .conjI (typed i.castSucc) hm1) node
    (fun i => of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (lift (hr i)))
    botRun (out.rename r) ?_
  intro l2 Δ2 s vs hZ2 move hEnd hNodes hRun
  let e := s ∘ r
  have carry {F : Formula m} (pr : Derives Γ F) : Derives Δ2 (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift pr))
  have hw2 := of_eq (omega_rename w e) (carry hw)
  have hz2 := of_eq (empty_rename z e) (carry hz)
  have gType := of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (carry hG)
  have base := NativeProofQuotation.instantiate_derives hZ2 (empty_member_open_proof R)
    (e w) (e z) (e g) (e b) (e B) (e L) (s (tails 0)) (vs 0) hw2 hz2
    (of_eq (numeral_rename _ _ s) (move len1))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ s) (move (tail 0))) hRun
  have ty0 := SyntaxMixedFormulaJudgment.target_type _ _ _ _ _ _ _ _ _ hRun
  have root := ForcingAtomicMono.lift_proved hZ2 (e w) (e z) (e b) (e G) (vs 0) hw2 hz2 gType ty0 base
  have p0 := ForcingNegMemberProof.discharge hZ2 test (e w) (e z) (e b) (e G) (e (Q 0)) (vs 1) (vs 0)
    hw2 hz2 gType ty0 (hNodes 0) (of_eq (implication_rename _ _ _ _ _ _ e) (carry pPre)) root
  have ty1 := Derives.conjR (.conjR (.impE (.conjL (FormulaCodeKnownLogical.binary2_iff hZ2
    (e w) (e z) (e b) (e (Q 0)) (vs 1) (vs 0) hw2 (hNodes 0))) ty0))
  have p1 := ForcingNegMemberProof.discharge hZ2 test (e w) (e z) (e b) (e G) (e (Q 1)) (vs 2) (vs 1)
    hw2 hz2 gType ty1 (hNodes 1) (of_eq (implication_rename _ _ _ _ _ _ e) (carry pEmpty)) p0
  have lastNode : Derives Δ2 (SyntaxLogicalSyntax.binaryCode 2 (e w) (e (Q 2)) (e Bot) (vs 2)) := by
    have h := hNodes 2
    change Derives Δ2 (SyntaxLogicalSyntax.binaryCode 2 (e w) (e (Q 2)) (vs (Fin.last 3)) (vs 2)) at h
    rw [hEnd] at h
    exact h
  have eq := SyntaxLogicalFields.binary_unique hZ2 2 (e w) (e (Q 2)) (e Bot) (vs 2) (e Reject) hw2 lastNode
    (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ e) (carry hReject))
  let C := implication test (e w).castSucc (e z).castSucc (e b).castSucc (e G).castSucc (Fin.last l2)
  have atCode (x : Fin l2) : C.instantiate x = implication test (e w) (e z) (e b) (e G) x := by
    simp only [C, Formula.instantiate, implication_rename, Fin.lastCases_last, Fin.lastCases_castSucc, id_eq]
  exact of_eq (rename_comp out r s).symm
    (of_eq (implication_rename _ _ _ _ _ _ e).symm
      (of_eq (atCode (e Reject)) (.eqSubst C eq (of_eq (atCode (vs 2)).symm p1))))

private def emptyPreorderRouting (k : Nat) : SlotRouting :=
  let fr := emptyMemberFree k
  ⟨0, k+2, k+4, Fin.elim0, fr, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (fun j => .fvar (fo_bound_variable (fr j))),
    (fun j => j.elim0), ForcingRelationSource.mapping_at _⟩

private def emptyNameRouting (k : Nat) : SlotRouting :=
  ⟨0, 1, k+4, Fin.elim0, fun _ => 0, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (fun _ => .fvar (fo_bound_variable (0 : Fin (k+4)))),
    (fun j => j.elim0), ForcingRelationSource.mapping_at _⟩

private def emptyMemberRouting (k : Nat) : SlotRouting :=
  let bd := emptyMemberBound k
  let fr := emptyMemberFree k
  ⟨2, k+2, k+4, bd, fr,
    ForcingRelationSource.mapping (fun j => .fvar (fo_bound_variable (bd j))),
    ForcingRelationSource.mapping (fun j => .fvar (fo_bound_variable (fr j))),
    ForcingRelationSource.mapping_at _, ForcingRelationSource.mapping_at _⟩

private theorem empty_preorder_transport {k : Nat} (R : Formula (k+2)) :
    let s := emptyPreorderRouting k
    (ForcingPreorderCode.template R).substituteMapped s.boundMap s.freeMap =
      congruenceQuote (emptyMemberHead R 0) := by
  change (ForcingPreorderCode.template R).substituteMapped ForcingRelationSource.emptyMap _ =
    congruenceQuote ((ForcingPreorderCode.source R).rename (emptyMemberFree k))
  rw [ForcingPreorderCode.template_as_source, congruenceQuote, Syntax.rename]
  exact ForcingRelationSource.source_substitute (ForcingPreorderCode.source R)
    (fun j => .fvar (fo_bound_variable (emptyMemberFree k j)))

private theorem empty_name_transport {k : Nat} (R : Formula (k+2)) :
    let s := emptyNameRouting k
    emptyNameTemplate.substituteMapped s.boundMap s.freeMap = congruenceQuote (emptyMemberHead R 1) := by
  let s := emptyNameRouting k
  let ρ : Fin 1 → Syntax.Tm [] (fo_bound_context 1) := fun i => .fvar (fo_bound_variable i)
  let σ : Fin 1 → Syntax.Tm [] (fo_bound_context (k+4)) := fun _ => .fvar (fo_bound_variable 0)
  let v : Fin (k+4) → Syntax.Tm [] (fo_bound_context (k+4)) := fun i => .fvar (fo_bound_variable i)
  let pick : Fin 1 → Fin (k+4) := fun _ => 0
  let E := empty (0 : Fin 1)
  change (Syntax.formula ρ E).substituteMapped s.boundMap s.freeMap = Syntax.formula v (empty 0)
  have images : (fun i => (ρ i).substituteMapped s.boundMap s.freeMap) = σ := by
    funext i
    exact ForcingRelationSource.mapping_at σ i
  have substituted := Syntax.substitute ρ s.boundMap s.freeMap E
  have mapped := congrArg (fun terms : Fin 1 → Syntax.Tm [] (fo_bound_context (k+4)) => Syntax.formula terms E) images
  exact substituted.trans (mapped.trans ((Syntax.rename v pick E).symm.trans
    (congrArg (Syntax.formula v) (empty_rename (0 : Fin 1) pick))))

private theorem empty_member_transport {k : Nat} (R : Formula (k+2)) :
    let s := emptyMemberRouting k
    (ForcingAtomicCode.template false R).substituteMapped s.boundMap s.freeMap =
      congruenceQuote (emptyMemberHead R 2) := by
  let s := emptyMemberRouting k
  let body := ForcingAtomicCode.sourceTemplate false R
  let roles := ForcingAtomicCode.sourceRoles k
  change (ForcingAtomicCode.template false R).substituteMapped s.boundMap s.freeMap =
    congruenceQuote (body.rename (emptyMemberRename k))
  rw [ForcingAtomicCode.template_as_source]
  calc
    _ = Syntax.formula (fun j => (roles j).substituteMapped s.boundMap s.freeMap) body :=
      Syntax.substitute roles s.boundMap s.freeMap body
    _ = _ := by
      unfold congruenceQuote
      rw [Syntax.rename]
      congr 1
      funext j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [roles, ForcingAtomicCode.sourceRoles, emptyMemberRename, Fin.lastCases_last,
          YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, s, emptyMemberRouting]
        rfl
      · refine Fin.lastCases ?_ (fun i => ?_) l
        · simp only [roles, ForcingAtomicCode.sourceRoles, emptyMemberRename, Fin.lastCases_castSucc, Fin.lastCases_last,
            YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, s, emptyMemberRouting]
          rfl
        · simp only [roles, ForcingAtomicCode.sourceRoles, emptyMemberRename, Fin.lastCases_castSucc,
            YesMetaZFC.Logic.FirstOrder.Term.substituteMapped, s, emptyMemberRouting, ForcingRelationSource.mapping_at]

private theorem empty_member_from_direct {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z f b B S t D one V X Y P E N Pre Empty Member G Bot Reject : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f)) (ht : Derives Γ (numeral 2 t))
    (hOne : Derives Γ (numeral 1 one))
    (hX : Derives Γ (SyntaxTermSyntax.term w z b X)) (hY : Derives Γ (SyntaxTermSyntax.term w z b Y))
    (hD : Derives Γ (SyntaxForestSyntax.forest 2 w (SetLanguage.args2 Y X) D))
    (hV : Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => Y) V))
    (hP : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template R) w P))
    (hE : Derives Γ (PureQuotationSyntax.formula emptyNameTemplate w E))
    (hN : Derives Γ (PureQuotationSyntax.formula (ForcingAtomicCode.template false R) w N))
    (hPre : Derives Γ (mixed w B S z f z b P Pre))
    (hEmpty : Derives Γ (mixed w B V z one z b E Empty))
    (hMember : Derives Γ (mixed w D S t f z b N Member))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hBot : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w Bot))
    (hReject : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w Member Bot Reject))
    (pPre : Derives Γ (implication test w z b G Pre))
    (pEmpty : Derives Γ (implication test w z b G Empty)) :
    Derives Γ (implication test w z b G Reject) := by
  let out := implication test w z b G Reject
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal w B S z f z b P Pre hPre)
  refine with_prefix hZ w z b f S [Y, X] hw (.conjR tables) ?_ out ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hY
    · have eq := List.mem_singleton.mp hx
      exact eq.symm ▸ hX
  intro l Δ r g L hZ1 lift pref
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hf1 := of_eq (numeral_rename _ _ r) (lift hf)
  have hg1 : Derives Δ (numeral (k+4) g) := by simpa using pref.length_numeral hf1
  have tables1 : Derives Δ (SyntaxMixedImageCodeSyntax.termLists (r w) (r z) g (r z) (r b) (r B) L) :=
    .conjI (of_eq (termList_rename _ _ _ _ _ r) (lift (.conjL tables))) pref.typed
  have freeRoute (j : Fin (k+2)) :
      Derives Δ (route j.val (emptyMemberFree k j).val (r w) (r S) L) := by
    simpa only [emptyMemberFree, Fin.val_addNat, List.length_map, List.length_cons, List.length_nil, Nat.zero_add] using
      route_tail hZ1 hw1 pref j.val
  have forestD : Derives Δ (SyntaxForestSyntax.forest 2 (r w) (SetLanguage.args2 (r Y) (r X)) (r D)) :=
    of_eq (by rw [SyntaxForestSyntax.forest_rename, ProofTreeEntryFacts.args2_map]) (lift hD)
  have forestV : Derives Δ (SyntaxForestSyntax.forest 1 (r w) (fun _ => r Y) (r V)) :=
    of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (lift hV)
  have boundRoute (j : Fin 2) :
      Derives Δ (route j.val (emptyMemberBound k j).val (r w) (r D) L) := by
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => j.elim0)) j
    · exact route_forest hZ1 hw1 pref (0 : Fin 2) ⟨0, by simp⟩ (r D) _ rfl forestD
    · exact route_forest hZ1 hw1 pref (1 : Fin 2) ⟨1, by simp⟩ (r D) _ rfl forestD
  have emptyRoute : Derives Δ (route 0 0 (r w) (r V) L) :=
    route_forest hZ1 hw1 pref (0 : Fin 1) ⟨0, by simp⟩ (r V) _ rfl forestV
  let quote := fun i : Fin 3 => congruenceQuote (emptyMemberHead R i)
  refine ProjectCompilerQuotation.eliminate_quotations hZ1 3
    (fun i => PureSyntaxQuotation.formulaTree (quote i)) (r w) hw1 (out.rename r) ?_
  intro l2 Δ2 s values hZ2 move hValues
  let e := s ∘ r
  have carry {F : Formula m} (pr : Derives Γ F) : Derives Δ2 (F.rename e) :=
    of_eq (rename_comp F r s) (move (lift pr))
  have hw2 := of_eq (omega_rename _ s) (move hw1)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hf2 := of_eq (numeral_rename _ _ e) (carry hf)
  have hg2 := of_eq (numeral_rename _ _ s) (move hg1)
  have hm2 := of_eq (SyntaxMixedImageCodeSyntax.termLists_rename _ _ _ _ _ _ _ s) (move tables1)
  have hFree (j : Fin (k+2)) := of_eq (route_rename _ _ _ _ _ s) (move (freeRoute j))
  have pre := mixed_routed_leaf hZ2 (emptyPreorderRouting k) (ForcingPreorderCode.template R)
    (e w) (e z) (e f) (e z) (s g) (e b) (e B) (s L) (e B) (e S) (e P) (values 0) (e Pre)
    hw2 hz2 hf2 hz2 hg2 hm2 (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (carry hP))
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (e w) (values 0))
      (empty_preorder_transport R).symm) (hValues 0))
    (by
      intro bound
      cases bound
      · exact hFree
      · exact fun j => j.elim0)
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (carry hPre))
  have emp := mixed_routed_leaf hZ2 (emptyNameRouting k) emptyNameTemplate
    (e w) (e z) (e one) (e z) (s g) (e b) (e B) (s L) (e B) (e V) (e E) (values 1) (e Empty)
    hw2 hz2 (of_eq (numeral_rename _ _ e) (carry hOne)) hz2 hg2 hm2
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (carry hE))
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (e w) (values 1))
      (empty_name_transport R).symm) (hValues 1))
    (by
      intro bound
      cases bound
      · exact Fin.cases (of_eq (route_rename _ _ _ _ _ s) (move emptyRoute)) (fun j => j.elim0)
      · exact fun j => j.elim0)
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (carry hEmpty))
  have mem := mixed_routed_leaf hZ2 (emptyMemberRouting k) (ForcingAtomicCode.template false R)
    (e w) (e t) (e f) (e z) (s g) (e b) (e B) (s L) (e D) (e S) (e N) (values 2) (e Member)
    hw2 (of_eq (numeral_rename _ _ e) (carry ht)) hf2 hz2 hg2 hm2
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (carry hN))
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F (e w) (values 2))
      (empty_member_transport R).symm) (hValues 2))
    (by
      intro bound
      cases bound
      · exact hFree
      · exact fun j => of_eq (route_rename _ _ _ _ _ s) (move (boundRoute j)))
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (carry hMember))
  exact of_eq (rename_comp out r s).symm
    (of_eq (implication_rename _ _ _ _ _ _ e).symm
      (replay_empty_member_refutation hZ2 R (e w) (e z) (s g) (e b) (e B) (s L) (e G) (e Bot) (e Reject)
        values (SetLanguage.args3 (e Pre) (e Empty) (e Member)) hw2 hz2 hg2 hm2
        (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ e) (carry hG))
        (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (carry hBot))
        (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ e) (carry hReject))
        hValues (Fin.cases pre (Fin.cases emp (Fin.cases mem (fun j => j.elim0))))
        (of_eq (implication_rename _ _ _ _ _ _ e) (carry pPre))
        (of_eq (implication_rename _ _ _ _ _ _ e) (carry pEmpty))))

/-- Replay the original empty-name refutation at an actual membership
compiler query. The empty-name premise uses the very same right operand. -/
theorem refute_empty_member_from_compiled {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z f b B S a T x y C Member one V Y P E Pre Empty G Bot Reject : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f)) (hOne : Derives Γ (numeral 1 one))
    (hx : Derives Γ (SyntaxTermSyntax.term w a z x)) (hy : Derives Γ (SyntaxTermSyntax.term w a z y))
    (atY : Derives Γ (substituted w T S a f z b y Y))
    (hc : Derives Γ (ForcingAtomicCode.compiled false R w a x y C))
    (hMember : Derives Γ (mixed w T S a f z b C Member))
    (hV : Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => Y) V))
    (hP : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template R) w P))
    (hE : Derives Γ (PureQuotationSyntax.formula emptyNameTemplate w E))
    (hPre : Derives Γ (mixed w B S z f z b P Pre))
    (hEmpty : Derives Γ (mixed w B V z one z b E Empty))
    (hG : Derives Γ (FormulaCodeSyntax.formulaCode w G z b))
    (hBot : Derives Γ (PureQuotationSyntax.formula (.falsum : PureSyntaxQuotation.Fm [] []) w Bot))
    (hReject : Derives Γ (SyntaxLogicalSyntax.binaryCode 2 w Member Bot Reject))
    (pPre : Derives Γ (implication test w z b G Pre))
    (pEmpty : Derives Γ (implication test w z b G Empty)) :
    Derives Γ (implication test w z b G Reject) := by
  let out := implication test w z b G Reject
  have direct := ForcingAtomicMono.direct_from_compiled hZ false R w a f z b T S x y C Member hw hz hf hc hx hy hMember
  refine eliminate_objects hZ 5 (fun r v => ForcingAtomicMono.directData false R (r w) (r a)
    (r f) (r z) (r b) (r T) (r S) (r x) (r y) (r Member) v) direct out ?_
  intro l Δ r v hZ1 lift data
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have left := Derives.conjL (.conjR (.conjR data))
  have right := Derives.conjL (.conjR (.conjR (.conjR data)))
  have actualY := of_eq (substituted_rename _ _ _ _ _ _ _ _ _ r) (lift atY)
  have eq := SyntaxCodedMixedTermUnique.unique hZ1 (r w) (r T) (r S) (r a) (r f) (r z) (r b)
    (r y) (v 3) (r Y) hw1 right actualY
  have forest := pair_forest_subst (r w) (v 4) (v 2) (r Y) (v 2) (v 3)
    (.eqRefl (v 2)) eq (.conjL (.conjR (.conjR (.conjR (.conjR data)))))
  exact of_eq (implication_rename _ _ _ _ _ _ r).symm
    (empty_member_from_direct hZ1 R (r w) (r z) (r f) (r b) (r B) (r S)
      (v 0) (v 4) (r one) (r V) (v 2) (r Y) (r P) (r E) (v 1)
      (r Pre) (r Empty) (r Member) (r G) (r Bot) (r Reject)
      hw1 (of_eq (empty_rename _ r) (lift hz)) (of_eq (numeral_rename _ _ r) (lift hf)) (.conjL data)
      (of_eq (numeral_rename _ _ r) (lift hOne))
      (SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _ left)
      (SyntaxCodedMixedTermTyping.target_type _ _ _ _ _ _ _ _ _ actualY)
      forest (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (lift hV))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hP))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hE)) (.conjL (.conjR data))
      (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (lift hPre))
      (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (lift hEmpty))
      (.conjR (.conjR (.conjR (.conjR (.conjR data)))))
      (of_eq (FormulaCodeSyntax.formulaCode_rename _ _ _ _ r) (lift hG))
      (of_eq (PureQuotationSyntax.formula_rename _ _ _ r) (lift hBot))
      (of_eq (SyntaxLogicalSyntax.binaryCode_rename _ _ _ _ _ r) (lift hReject))
      (of_eq (implication_rename _ _ _ _ _ _ r) (lift pPre))
      (of_eq (implication_rename _ _ _ _ _ _ r) (lift pEmpty)))

private def preorderPrefixSlot (k : Nat) (updated : Bool) (i : Fin (k+2)) : Fin (k+3) :=
  if updated then Fin.lastCases 0 (fun j => j.castSucc.succ) i else i.succ

private def preorderPrefixRouting (k : Nat) (updated : Bool) : SlotRouting :=
  let fr := preorderPrefixSlot k updated
  ⟨0, k+2, k+3, Fin.elim0, fr, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (fun j => .fvar (fo_bound_variable (fr j))),
    (fun i => Fin.elim0 i), ForcingRelationSource.mapping_at _⟩

-- The preorder uses its k relation parameters and the carrier. It has
-- no occurrence of the selected-condition slot.
private theorem preorder_prefix_source {k : Nat} (R : Formula (k+2)) (updated : Bool) :
    (ForcingPreorderCode.source R).rename (preorderPrefixSlot k updated) =
      (ForcingPreorderCode.source R).rename Fin.succ := by
  cases updated
  · rfl
  · simp only [ForcingPreorderCode.source, ForcingAtomicBasic.preorder,
      Formula.rename, ReplacementPredicates.rel_rename, ReplacementPredicates.paramsUp, Formula.liftRen,
      preorderPrefixSlot, if_true, Fin.lastCases_castSucc, Fin.lastCases_last]
    <;> rfl

private theorem preorder_prefix_transport {k : Nat} (R : Formula (k+2)) (updated : Bool) :
    let s := preorderPrefixRouting k updated
    (ForcingPreorderCode.template R).substituteMapped s.boundMap s.freeMap =
      congruenceQuote ((ForcingPreorderCode.source R).rename Fin.succ) := by
  let insert := preorderPrefixSlot k updated
  change (ForcingPreorderCode.template R).substituteMapped ForcingRelationSource.emptyMap
    (ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (insert i)))) = _
  rw [← preorder_prefix_source R updated, ForcingPreorderCode.template_as_source, congruenceQuote, Syntax.rename]
  exact ForcingRelationSource.source_substitute (ForcingPreorderCode.source R)
    (fun i => .fvar (fo_bound_variable (insert i)))

set_option maxHeartbeats 1800000 in
/-- Compare the two actual internal preorder queries across the original
selected-slot replacement. Route both columns into one common table. -/
theorem preorder_at_updated_column {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (R : Formula (k+2)) (w z f b Bound Base j Condition Selected Code Old New : Fin m)
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z))
    (hf : Derives Γ (numeral (k+2) f)) (hj : Derives Γ (numeral (k+1) j))
    (hCondition : Derives Γ (SyntaxTermSyntax.term w z b Condition))
    (hUpdate : Derives Γ (ForcingReflexiveImages.replacement w f z b Base j Condition Selected))
    (hCode : Derives Γ (PureQuotationSyntax.formula (ForcingPreorderCode.template R) w Code))
    (hOld : Derives Γ (mixed w Bound Base z f z b Code Old))
    (hNew : Derives Γ (mixed w Bound Selected z f z b Code New)) : Derives Γ (.equal Old New) := by
  let E := Formula.equal Old New
  have tables := Derives.conjL (SyntaxMixedFormulaJudgment.legal w Bound Base z f z b Code Old hOld)
  refine with_prefix hZ w z b f Base [Condition] hw (.conjR tables) ?_ E ?_
  · intro v hv
    have e : v = Condition := by simpa only [List.mem_singleton] using hv
    exact e.symm ▸ hCondition
  intro l Δ r g L hZ1 lift pref
  let F := congruenceQuote ((ForcingPreorderCode.source R).rename Fin.succ)
  have hw1 := of_eq (omega_rename _ r) (lift hw)
  have hf1 := of_eq (numeral_rename _ _ r) (lift hf)
  have hg := pref.length_numeral hf1
  have oldRoute (i : Fin (k+2)) : Derives Δ (route i.val (preorderPrefixSlot k false i).val (r w) (r Base) L) :=
    of_eq (by simp only [preorderPrefixSlot, Bool.false_eq_true, if_false, Fin.val_succ]; rfl)
      (route_tail hZ1 hw1 pref i.val)
  have newRoute (i : Fin (k+2)) :
      Derives Δ (route i.val (preorderPrefixSlot k true i).val (r w) (r Selected) L) := by
    have hj1 := of_eq (numeral_rename _ _ r) (lift hj)
    have hu := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift hUpdate)
    refine Fin.lastCases ?_ (fun j0 => ?_) i
    · let idx : Fin ([Condition].map r).length := ⟨0, by simp⟩
      have route := route_overwrite_head hZ1 hw1 pref idx (r j) (r Selected) hf1 hj1 hu
      simpa only [preorderPrefixSlot, if_true, Fin.lastCases_last, Fin.val_last, Fin.val_zero, idx] using route
    · have ne : j0.castSucc.val ≠ k+1 := Nat.ne_of_lt j0.isLt
      simpa only [preorderPrefixSlot, if_true, Fin.lastCases_castSucc, Fin.val_succ,
        List.length_map, List.length_cons, List.length_nil, Nat.zero_add] using
        route_overwrite_tail hZ1 hw1 pref j0.castSucc ne (r j) (r Condition) (r Selected) hf1 hj1 hu
  refine ProjectCompilerQuotation.eliminate_quotations hZ1 1 (fun _ => PureSyntaxQuotation.formulaTree F)
    (r w) hw1 (E.rename r) ?_
  intro l1 Δ1 s values hZ2 move hValues
  let e := s ∘ r
  let Q := values 0
  have carry {A : Formula m} (pr : Derives Γ A) : Derives Δ1 (A.rename e) :=
    of_eq (rename_comp A r s) (move (lift pr))
  have hw2 := of_eq (omega_rename _ s) (move hw1)
  have hz2 := of_eq (empty_rename _ e) (carry hz)
  have hf2 := of_eq (numeral_rename _ _ e) (carry hf)
  have hg2 : Derives Δ1 (numeral (k+3) (s g)) := of_eq (numeral_rename _ _ s) (move hg)
  have hm := Derives.conjI (of_eq (termList_rename _ _ _ _ _ e) (carry (.conjL tables)))
    (pref.map s move).typed
  have routeQuery (updated : Bool) (Column Out : Fin m)
      (routes : ∀ i : Fin (k+2),
        Derives Δ (route i.val (preorderPrefixSlot k updated i).val (r w) (r Column) L))
      (output : Derives Γ (mixed w Bound Column z f z b Code Out)) :
      Derives Δ1 (mixed (e w) (e Bound) (s L) (e z) (s g) (e z) (e b) Q (e Out)) := by
    refine mixed_routed_leaf hZ2 (preorderPrefixRouting k updated) (ForcingPreorderCode.template R)
      (e w) (e z) (e f) (e z) (s g) (e b) (e Bound) (s L) (e Bound) (e Column) (e Code) Q (e Out)
      hw2 hz2 hf2 hz2 hg2 hm (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (carry hCode))
      (of_eq (congrArg (fun form => PureQuotationSyntax.formula form (e w) Q)
        (preorder_prefix_transport R updated).symm) (hValues 0)) ?_
      (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (carry output))
    intro bound idx
    cases bound
    · exact of_eq (route_rename _ _ _ _ _ s) (move (routes idx))
    · exact idx.elim0
  exact SyntaxMixedFormulaOutputInduction.unique hZ2 (e w) (e Bound) (s L) (e z) (s g) (e z) (e b) Q
    (e Old) (e New) hw2 (routeQuery false Base Old oldRoute hOld) (routeQuery true Selected New newRoute hNew)

private def emptyDomainRouting (k : Nat) : SlotRouting :=
  let atName : Fin 1 → Fin (k+1) := fun _ => Fin.last k
  ⟨0, 1, k+1, Fin.elim0, atName, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (fun i => .fvar (fo_bound_variable (atName i))),
    (fun i => i.elim0), ForcingRelationSource.mapping_at _⟩

private theorem empty_domain_transport (k : Nat) :
    let route := emptyDomainRouting k
    emptyNameTemplate.substituteMapped route.boundMap route.freeMap =
      ForcingExistDomainSource.source (empty (Fin.last k)) := by
  let s := emptyDomainRouting k
  let source : Fin 1 → Syntax.Tm [] (fo_bound_context 1) := fun i => .fvar (fo_bound_variable i)
  let target : Fin (k+1) → Syntax.Tm [] (fo_bound_context (k+1)) := fun i => .fvar (fo_bound_variable i)
  let place : Fin 1 → Fin (k+1) := fun _ => Fin.last k
  let atom := empty (0 : Fin 1)
  change (Syntax.formula source atom).substituteMapped s.boundMap s.freeMap =
    Syntax.formula target (empty (Fin.last k))
  have mapped : (fun i => (source i).substituteMapped s.boundMap s.freeMap) = target ∘ place := by
    funext i
    exact ForcingRelationSource.mapping_at (target ∘ place) i
  exact (Syntax.substitute source s.boundMap s.freeMap atom).trans
    ((congrArg (fun terms => Syntax.formula terms atom) mapped).trans
      ((Syntax.rename target place atom).symm.trans
        (congrArg (Syntax.formula target) (empty_rename (0 : Fin 1) place))))

/-- The unary emptiness query uses the name installed in the last slot of
the actual domain arguments. Reuse the existing mixed substitution alignment. -/
theorem empty_name_query_on_domain_table {k m} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (w z f j b S I Y Whole Graph Args B one V E N Q : Fin m)
    (hz : Derives Γ (empty z))
    (hOne : Derives Γ (numeral 1 one))
    (hArgs : Derives Γ (ForcingExistDomainImages.data k w f j z b S I Y Whole Graph Args))
    (hV : Derives Γ (SyntaxForestSyntax.forest 1 w (fun _ => Y) V))
    (he : Derives Γ (PureQuotationSyntax.formula emptyNameTemplate w E))
    (hn : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source (empty (Fin.last k))) w N))
    (atName : Derives Γ (mixed w B V z one z b E Q)) :
    Derives Γ (mixed w B Args z j z b N Q) := by
  have inp := Derives.conjL hArgs
  have hw := Derives.conjL inp
  have hi := Derives.conjL (.conjR inp)
  have hj := Derives.conjL (.conjR (.conjR inp))
  have oldLists := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w B V z one z b E Q hw atName)
  have argList := ForcingExistDomainImages.target_type w f j z b S I Y Whole Graph Args hArgs
  have hRoute : Derives Γ (route 0 k w V Args) := by
    apply intro_route hZ 0 k w V Args
    intro l Δ r source dest value hZ1 lift hs hd hField
    have hw1 := of_eq (omega_rename _ r) (lift hw)
    have hn := of_eq (numeral_rename _ _ r) (lift hi)
    have hj1 := of_eq (numeral_rename _ _ r) (lift hj)
    have hAt := SyntaxForestFieldValues.field_at hZ1 1 (r w) (fun _ => r Y) (r V) 0 source value
      hw1 (of_eq (SyntaxForestSyntax.forest_rename _ _ _ _ r) (lift hV)) hs
    have hValue := Derives.impE (.conjL hAt) hField
    have hIndex := SyntaxNumerals.unique hZ1 k dest (r I) hd hn
    have hIn := SyntaxNumerals.less hZ1 k (k+1) (Nat.lt_succ_self k) dest (r j) hd hj1
    have hArg := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hArgs)
    exact .impE (.conjR (ForcingExistDomainImages.field_iff hZ1 (r w) (r f) (r j) (r z) (r b)
      (r S) (r I) (r Y) (r Whole) (r Graph) (r Args) dest value hArg hIn)) (.disjL (.conjI hIndex hValue))
  refine mixed_routed_leaf hZ (emptyDomainRouting k) emptyNameTemplate w z one z j b B Args B V E N Q
    hw hz hOne hz hj (.conjI (.conjL oldLists) argList) he
    (of_eq (congrArg (fun F => PureQuotationSyntax.formula F w N) (empty_domain_transport k).symm) hn) ?_ atName
  intro bound ix
  cases bound
  · change Fin 1 at ix
    have eq : ix = 0 := Subsingleton.elim _ _
    subst ix
    exact hRoute
  · exact Fin.elim0 ix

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

/-- Read a canonical name query on a prefixed guard assignment. The last
argument is the actual name at its destination; every ground argument is
read from the same base used to build the canonical query. -/
theorem domain_query_on_prefix {k d m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Formula (k+1)) (headSlot : Fin d) (params : Fin k → Fin d)
    (w z f j g b B Base L I head Whole Graph Args pos N C Q : Fin m)
    (hz : Derives Γ (empty z)) (hg : Derives Γ (numeral d g))
    (atPos : Derives Γ (numeral headSlot.val pos)) (atHead : Derives Γ (field w L pos head))
    (tail : ∀ i : Fin k, Derives Γ (route i.val (params i).val w Base L))
    (args : Derives Γ (ForcingExistDomainImages.data k w f j z b Base I head Whole Graph Args))
    (oldQuote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source F) w N))
    (newQuote : Derives Γ (PureQuotationSyntax.formula (congruenceQuote (F.rename (Fin.lastCases headSlot params))) w C))
    (oldAt : Derives Γ (mixed w B Args z j z b N Q))
    (tables : Derives Γ (SyntaxMixedImageCodeSyntax.termLists w z g z b B L)) :
    Derives Γ (mixed w B L z g z b C Q) := by
  let dest : Fin (k+1) → Fin d := Fin.lastCases headSlot params
  let image : Fin (k+1) → Syntax.Tm [] (fo_bound_context d) := fun i => .fvar (fo_bound_variable (dest i))
  let routing : SlotRouting := ⟨0, k+1, d, Fin.elim0, dest, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping image, (fun i => i.elim0), ForcingRelationSource.mapping_at _⟩
  have shape : (ForcingExistDomainSource.source F).substituteMapped routing.boundMap routing.freeMap =
      congruenceQuote (F.rename dest) := by
    rw [ForcingExistDomainSource.source, congruenceQuote, Syntax.substitute, Syntax.rename]
    exact congrArg (fun roles => Syntax.formula roles F) (funext (ForcingRelationSource.mapping_at image))
  have hw := Derives.conjL (.conjL args)
  have hj := Derives.conjL (.conjR (.conjR (.conjL args)))
  refine mixed_routed_leaf hZ routing _ w z j z g b B L B Args N C Q hw hz hj hz hg tables oldQuote
    (of_eq (congrArg (fun q => PureQuotationSyntax.formula q w C) shape.symm) newQuote) ?_ oldAt
  intro bound i
  cases bound
  · change Derives Γ (route i.val (dest i).val w Args L)
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp only [dest, Fin.lastCases_last, Fin.val_last]
      apply intro_route hZ
      intro l Δ r src dst value zf move atSrc atDst fieldAt
      have data := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move args)
      have same := SyntaxNumerals.unique zf k src (r I) atSrc (.conjL (.conjR (.conjL data)))
      have inside := SyntaxNumerals.less zf k (k+1) (by omega) src (r j) atSrc (of_eq (numeral_rename _ _ r) (move hj))
      have casesAt := Derives.impE (.conjL (ForcingExistDomainImages.field_iff zf _ _ _ _ _ _ _ _ _ _ _ _ _ data inside)) fieldAt
      have eqHead : Derives Δ (.equal value (r head)) := .disjE casesAt (.conjR (.hyp (Or.inl rfl)))
        (.botE (.impE (.conjL (.hyp (Or.inl rfl))) (add same _)))
      have eqPos := SyntaxNumerals.unique zf headSlot.val (r pos) dst (of_eq (numeral_rename _ _ r) (move atPos)) atDst
      exact StructuralListFieldSyntax.output_subst _ _ _ _ _ (eq_symm eqHead)
        (StructuralListFieldSyntax.index_subst _ _ _ _ _ eqPos (of_eq (field_rename _ _ _ _ r) (move atHead)))
    · simp only [dest, Fin.lastCases_castSucc, Fin.val_castSucc]
      apply intro_route hZ
      intro l Δ r src dst value zf move atSrc atDst fieldAt
      have data := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (move args)
      have base := Derives.impE (.conjL (name_args_base_field zf _ _ _ _ _ _ _ _ _ _ _ _ _ t data atSrc)) fieldAt
      exact use_route _ _ _ _ _ src dst value (of_eq (route_rename _ _ _ _ _ r) (move (tail t))) atSrc atDst base
  · exact i.elim0

/-- Compare an actual mixed domain query with the query on the canonical
    name table. Only the k background fields read by the domain must agree. -/
theorem bound_domain_matches_canonical {k n fDim m : Nat} {Γ : Context m} (zf : ZFContext.Evidence Γ)
    (F : Formula (k+1)) (slot : Fin n) (params : Fin k → Fin fDim) (initial : ∀ i, (params i).val = i.val)
    {w z a f b D S Base size j I head Whole Graph Args pos nil raw N Q O : Fin m}
    (hw : Derives Γ (omega w)) (hz : Derives Γ (empty z)) (ha : Derives Γ (numeral n a)) (hf : Derives Γ (numeral fDim f))
    (atPos : Derives Γ (numeral slot.val pos)) (atHead : Derives Γ (field w D pos head))
    (background : ∀ i : Fin k, Derives Γ (route i.val i.val w Base S))
    (args : Derives Γ (ForcingExistDomainImages.data k w size j z b Base I head Whole Graph Args))
    (rawQuote : Derives Γ (PureQuotationSyntax.formula (boundDomainQuote F slot params) w raw))
    (nativeQuote : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source F) w N))
    (atRaw : Derives Γ (mixed w D S a f z b raw Q))
    (atNative : Derives Γ (mixed w nil Args z j z b N O)) : Derives Γ (.equal Q O) := by
  let template := boundDomainQuote F slot params
  let flat := prefixQuote template
  let goal := Formula.equal Q O
  refine ProjectCompilerQuotation.eliminate_quotations zf 1 (fun _ => PureSyntaxQuotation.formulaTree flat)
    w hw goal ?_
  intro l Δ r code zf₁ move quotes
  have om := of_eq (omega_rename _ r) (move hw)
  have lists := Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _
    (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ r) (move atRaw)))
  refine with_prefix_assignment (n := n) (k := fDim) zf₁ (r w) (r a) (r f) (r z) (r b) (r D) (r S) om
    (of_eq (numeral_rename _ _ r) (move ha)) (of_eq (numeral_rename _ _ r) (move hf)) lists (goal.rename r) ?_
  intro q Θ s g L zf₂ up width length front tail
  let e := s ∘ r
  have pass {P : Formula m} (p : Derives Γ P) := of_eq (rename_comp P r s) (up (move p))
  have wt := of_eq (omega_rename _ e) (pass hw)
  have zero := of_eq (empty_rename _ e) (pass hz)
  have canon := of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (pass atNative)
  have tables := Derives.conjI (.conjL (Derives.conjL (SyntaxMixedFormulaJudgment.legal _ _ _ _ _ _ _ _ _ canon))) length
  have hFlat : Derives Θ (PureQuotationSyntax.formula flat (e w) (s (code 0))) :=
    of_eq (PureQuotationSyntax.formula_rename flat _ _ s) (up (quotes 0))
  have direct := prefix_query zf₂ template _ _ _ _ _ _ _ _ _ _ _ _ _ wt (of_eq (numeral_rename _ _ e) (pass ha))
    (of_eq (numeral_rename _ _ e) (pass hf)) zero width tables front tail
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass rawQuote)) hFlat (of_eq (mixed_rename _ _ _ _ _ _ _ _ _ e) (pass atRaw))
  have posCode := of_eq (numeral_rename _ _ e) (pass atPos)
  have headField := use_route slot.val slot.val _ _ _ _ _ _ (front slot) posCode posCode
    (of_eq (field_rename _ _ _ _ e) (pass atHead))
  have grounds (i : Fin k) : Derives Θ (route i.val ((params i).addNat n).val (e w) (e Base) L) := by
    apply intro_route zf₂
    intro d Λ u src dst value zf₃ lift hsrc hdst read
    have first := of_eq (route_rename _ _ _ _ _ (u ∘ e)) (of_eq (rename_comp _ e u) (lift (pass (background i))))
    have atS := use_route _ _ _ _ _ _ _ _ first hsrc hsrc read
    have src' : Derives Λ (numeral (params i).val src) := (initial i).symm ▸ hsrc
    exact use_route _ _ _ _ _ _ _ _ (of_eq (route_rename _ _ _ _ _ u) (lift (tail (params i)))) src' hdst atS
  have replay := domain_query_on_prefix zf₂ F (slot.castLE (Nat.le_add_left n fDim)) (fun i => (params i).addNat n)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ zero width posCode headField grounds
    (of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ e) (pass args))
    (of_eq (PureQuotationSyntax.formula_rename _ _ _ e) (pass nativeQuote))
    (of_eq (congrArg (fun φ => PureQuotationSyntax.formula φ (e w) (s (code 0))) (prefix_bound_domain F slot params)) hFlat)
    canon tables
  exact SyntaxMixedFormulaOutputInduction.unique zf₂ _ _ _ _ _ _ _ _ _ _ wt direct replay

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
      have args₁ := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (carry args)
      have hj₁ := of_eq (numeral_rename _ _ r) (carry hj)
      have hw₁ := of_eq (omega_rename _ r) (carry hw)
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
      have hf₁ := of_eq (numeral_rename _ _ r) (carry hf)
      have hj₁ := of_eq (numeral_rename _ _ r) (carry hj)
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

/-- Substituting the name read from a ground slot is the same as redirecting
the last slot of the formula to that ground slot at the existing witness.
Both argument tables are built from the original runtime's base list. -/
theorem name_query_redirect_to_base {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Source.Formula (k+1)) (index : Fin k)
    (w z f j b S I B i Head Witness Whole Graph Args WWhole WGraph WArgs N C Q : Fin m)
    (hz : Derives Γ (empty z))
    (hi : Derives Γ (numeral index.val i))
    (headField : Derives Γ (field w S i Head))
    (hArgs : Derives Γ (ForcingExistDomainImages.data k w f j z b S I Head Whole Graph Args))
    (hWitness : Derives Γ (ForcingExistDomainImages.data k w f j z b S I Witness WWhole WGraph WArgs))
    (hN : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source F) w N))
    (hC : Derives Γ (PureQuotationSyntax.formula
      (ForcingExistDomainSource.source (F.rename (Fin.lastCases index.castSucc Fin.castSucc))) w C))
    (query : Derives Γ (mixed w B Args z j z b N Q)) :
    Derives Γ (mixed w B WArgs z j z b C Q) := by
  let place : Fin (k+1) → Fin (k+1) := Fin.lastCases index.castSucc Fin.castSucc
  let terms : Fin (k+1) → Syntax.Tm [] (fo_bound_context (k+1)) := fun i => .fvar (fo_bound_variable i)
  let routing : SlotRouting := ⟨0, k+1, k+1, Fin.elim0, place, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (terms ∘ place), (fun i => i.elim0), ForcingRelationSource.mapping_at _⟩
  have transport : (ForcingExistDomainSource.source F).substituteMapped routing.boundMap routing.freeMap =
      ForcingExistDomainSource.source (F.rename place) := by
    change (Syntax.formula terms F).substituteMapped routing.boundMap routing.freeMap =
      Syntax.formula terms (F.rename place)
    rw [Syntax.substitute, Syntax.rename]
    exact congrArg (fun image => Syntax.formula image F) (funext (ForcingRelationSource.mapping_at (terms ∘ place)))
  have hw := Derives.conjL (.conjL hArgs)
  have hj := Derives.conjL (.conjR (.conjR (.conjL hArgs)))
  have lists := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w B Args z j z b N Q hw query)
  have targetLists := Derives.conjI (.conjL lists)
    (ForcingExistDomainImages.target_type w f j z b S I Witness WWhole WGraph WArgs hWitness)
  refine mixed_routed_leaf hZ routing (ForcingExistDomainSource.source F) w z j z j b B WArgs B Args N C Q
    hw hz hj hz hj targetLists hN
    (of_eq (congrArg (fun form => PureQuotationSyntax.formula form w C) transport.symm) hC) ?_ query
  intro bound slot
  cases bound
  · change Fin (k+1) at slot
    change Derives Γ (route slot.val (place slot).val w Args WArgs)
    refine Fin.lastCases ?_ (fun oldIndex => ?_) slot
    · simp only [place, Fin.lastCases_last, Fin.val_last, Fin.val_castSucc]
      apply intro_route hZ k index.val w Args WArgs
      intro l Δ r source dest value hZ1 lift hs hd hField
      have first := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hArgs)
      have second := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hWitness)
      have oldInput := Derives.conjL first
      have sourceIsName := SyntaxNumerals.unique hZ1 k source (r I) hs (.conjL (.conjR oldInput))
      have sourceIn := SyntaxNumerals.less hZ1 k (k+1) (Nat.lt_succ_self k) source (r j) hs
        (.conjL (.conjR (.conjR oldInput)))
      have choices := Derives.impE (.conjL (ForcingExistDomainImages.field_iff hZ1 (r w) (r f) (r j)
        (r z) (r b) (r S) (r I) (r Head) (r Whole) (r Graph) (r Args) source value first sourceIn)) hField
      have valueEq : Derives Δ (.equal value (r Head)) :=
        .disjE choices (.conjR (.hyp (Or.inl rfl)))
          (.botE (.impE (.conjL (.hyp (Or.inl rfl))) (add sourceIsName _)))
      have chosen := of_eq (numeral_rename _ _ r) (lift hi)
      have indexEq := SyntaxNumerals.unique hZ1 index.val (r i) dest chosen hd
      have base := StructuralListFieldSyntax.index_subst (r w) (r S) (r i) dest (r Head) indexEq
        (of_eq (field_rename _ _ _ _ r) (lift headField))
      exact .impE (.conjR (name_args_base_field hZ1 (r w) (r f) (r j) (r z) (r b) (r S) (r I)
        (r Witness) (r WWhole) (r WGraph) (r WArgs) dest value index second hd))
        (StructuralListFieldSyntax.output_subst (r w) (r S) dest (r Head) value (eq_symm valueEq) base)
    · simp only [place, Fin.lastCases_castSucc, Fin.val_castSucc]
      apply intro_route hZ oldIndex.val oldIndex.val w Args WArgs
      intro l Δ r source dest value hZ1 lift hs hd hField
      have first := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hArgs)
      have second := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hWitness)
      have base := Derives.impE (.conjL (name_args_base_field hZ1 (r w) (r f) (r j) (r z) (r b)
        (r S) (r I) (r Head) (r Whole) (r Graph) (r Args) source value oldIndex first hs)) hField
      have same := SyntaxNumerals.unique hZ1 oldIndex.val source dest hs hd
      exact .impE (.conjR (name_args_base_field hZ1 (r w) (r f) (r j) (r z) (r b) (r S) (r I)
        (r Witness) (r WWhole) (r WGraph) (r WArgs) dest value oldIndex second hd))
        (StructuralListFieldSyntax.index_subst (r w) (r S) source dest value same base)
  · exact Fin.elim0 slot


/-- A name at an actual base-table field can be read on the selected
compiler table. The old ground fields survive both table updates. -/
theorem name_query_on_selected_table {k m : Nat} {Γ : Context m} (hZ : ZFContext.Evidence Γ)
    (F : Source.Formula (k+1)) (index : Fin k)
    (w z f j b S I B i Head Whole Graph Args condition Selected N C Q : Fin m)
    (hz : Derives Γ (empty z)) (hi : Derives Γ (numeral index.val i))
    (headField : Derives Γ (field w S i Head))
    (hArgs : Derives Γ (ForcingExistDomainImages.data k w f j z b S I Head Whole Graph Args))
    (updated : Derives Γ (ForcingReflexiveImages.replacement w f z b S j condition Selected))
    (hN : Derives Γ (PureQuotationSyntax.formula (ForcingExistDomainSource.source F) w N))
    (hC : Derives Γ (PureQuotationSyntax.formula (ForcingRelationSource.source
      (F.rename (Fin.lastCases index.castSucc.castSucc (fun t => t.castSucc.castSucc)))) w C))
    (query : Derives Γ (mixed w B Args z j z b N Q)) :
    Derives Γ (mixed w B Selected z f z b C Q) := by
  let dest : Fin (k+1) → Fin (k+2) := Fin.lastCases index.castSucc.castSucc (fun t => t.castSucc.castSucc)
  let terms : Fin (k+2) → Syntax.Tm [] (fo_bound_context (k+2)) := fun t => .fvar (fo_bound_variable t)
  let routing : SlotRouting := ⟨0, k+1, k+2, Fin.elim0, dest, ForcingRelationSource.emptyMap,
    ForcingRelationSource.mapping (terms ∘ dest), (fun t => t.elim0), ForcingRelationSource.mapping_at _⟩
  have transport : (ForcingExistDomainSource.source F).substituteMapped routing.boundMap routing.freeMap =
      ForcingRelationSource.source (F.rename dest) := by
    change (Syntax.formula (fun t => .fvar (fo_bound_variable t)) F).substituteMapped routing.boundMap routing.freeMap =
      Syntax.formula terms (F.rename dest)
    rw [Syntax.substitute, Syntax.rename]
    exact congrArg (fun image => Syntax.formula image F) (funext (ForcingRelationSource.mapping_at (terms ∘ dest)))
  have hw := Derives.conjL (.conjL hArgs)
  have hj := Derives.conjL (.conjR (.conjR (.conjL hArgs)))
  have hf := Derives.conjL (.conjR (.conjR (.conjR (.conjL hArgs))))
  have lists := Derives.conjR (SyntaxMixedFormulaOutput.input_of_substituted hZ w B Args z j z b N Q hw query)
  have target := Derives.conjI (.conjL lists) (ForcingReflexiveImages.target_type w f z b S j condition Selected updated)
  refine mixed_routed_leaf hZ routing (ForcingExistDomainSource.source F) w z j z f b B Selected B Args N C Q hw
    hz hj hz hf target hN (of_eq (congrArg (fun form => PureQuotationSyntax.formula form w C) transport.symm) hC) ?_ query
  have atBase (src : Fin (k+1)) : Derives Γ (route src.val (dest src).val w Args Selected) := by
    let pos : Fin (k+1) → Fin k := Fin.lastCases index id
    have posEq : (dest src).val = (pos src).val := by
      refine Fin.lastCases (motive := fun s => (dest s).val = (pos s).val) ?_ (fun t => ?_) src <;>
        simp only [dest, pos, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_castSucc, id_eq]
    rw [posEq]
    apply intro_route hZ src.val (pos src).val w Args Selected
    intro l Δ r a d value hZ1 lift hs hd hField
    have args := of_eq (ForcingExistDomainImages.data_rename _ _ _ _ _ _ _ _ _ _ _ _ r) (lift hArgs)
    have selected := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift updated)
    have free := of_eq (numeral_rename _ _ r) (lift hf)
    have last := of_eq (numeral_rename _ _ r) (lift hj)
    have dIn := SyntaxNumerals.less hZ1 (pos src).val (k+2) (by omega) d (r f) hd free
    have dNe := SyntaxNumerals.different hZ1 (pos src).val (k+1) (by omega) d (r j) hd last
    apply Derives.impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b)
      (r S) (r j) (r condition) (r Selected) d value selected dIn))
    apply Derives.disjR
    refine .conjI dNe ?_
    have baseLookup (s : Fin (k+1)) : Derives Δ (numeral s.val a) →
        Derives Δ (numeral (pos s).val d) → Derives Δ (field (r w) (r Args) a value) →
        Derives Δ (field (r w) (r S) d value) := by
      refine Fin.lastCases (motive := fun s => Derives Δ (numeral s.val a) →
        Derives Δ (numeral (pos s).val d) → Derives Δ (field (r w) (r Args) a value) →
        Derives Δ (field (r w) (r S) d value)) ?_ (fun t => ?_) s
      · intro hSource hDest hLookup
        have sourceIsName := SyntaxNumerals.unique hZ1 k a (r I) hSource (.conjL (.conjR (.conjL args)))
        have sourceIn := SyntaxNumerals.less hZ1 k (k+1) (Nat.lt_succ_self k) a (r j) hSource last
        have choices := Derives.impE (.conjL (ForcingExistDomainImages.field_iff hZ1 (r w) (r f) (r j)
          (r z) (r b) (r S) (r I) (r Head) (r Whole) (r Graph) (r Args) a value args sourceIn)) hLookup
        have valueEq : Derives Δ (.equal value (r Head)) :=
          .disjE choices (.conjR (.hyp (Or.inl rfl)))
            (.botE (.impE (.conjL (.hyp (Or.inl rfl))) (add sourceIsName _)))
        have destNum : Derives Δ (numeral index.val d) := by simpa only [pos, Fin.lastCases_last] using hDest
        have destEq := SyntaxNumerals.unique hZ1 index.val (r i) d (of_eq (numeral_rename _ _ r) (lift hi)) destNum
        have base := StructuralListFieldSyntax.index_subst (r w) (r S) (r i) d (r Head) destEq
          (of_eq (field_rename _ _ _ _ r) (lift headField))
        exact StructuralListFieldSyntax.output_subst (r w) (r S) d (r Head) value (eq_symm valueEq) base
      · intro hSource hDest hLookup
        have sourceNum : Derives Δ (numeral t.val a) := hSource
        have destNum : Derives Δ (numeral t.val d) := by simpa only [pos, Fin.lastCases_castSucc, id_eq] using hDest
        have base := Derives.impE (.conjL (name_args_base_field hZ1 (r w) (r f) (r j) (r z) (r b)
          (r S) (r I) (r Head) (r Whole) (r Graph) (r Args) a value t args sourceNum)) hLookup
        exact StructuralListFieldSyntax.index_subst (r w) (r S) a d value
          (SyntaxNumerals.unique hZ1 t.val a d sourceNum destNum) base
    exact baseLookup src hs hd hField
  intro bound slot
  cases bound
  · exact atBase slot
  · exact Fin.elim0 slot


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
      have update := of_eq (ForcingReflexiveImages.replacement_rename _ _ _ _ _ _ _ _ r) (lift updated)
      have hWidth := of_eq (numeral_rename _ _ r) (lift hf)
      have last := of_eq (numeral_rename _ _ r) (lift hj)
      have preserve (n : Nat) (hn : n < k+1) (ix : Fin l) (hNum : Derives Δ (numeral n ix))
          (hField : Derives Δ (field (r w) (r S) ix (r term))) : Derives Δ (field (r w) (r Selected) ix (r term)) := by
        have hMem := SyntaxNumerals.less hZ1 n (k+2) (by omega) ix (r f) hNum hWidth
        have hNe := SyntaxNumerals.different hZ1 n (k+1) (Nat.ne_of_lt hn) ix (r j) hNum last
        exact .impE (.conjR (ForcingReflexiveImages.field_iff (r w) (r f) (r z) (r b)
          (r S) (r j) (r condition) (r Selected) ix (r term) update hMem)) (.disjR (.conjI hNe hField))
      have numCarrier := of_eq (numeral_rename _ _ r) (lift hc)
      have numGround := of_eq (numeral_rename _ _ r) (lift hi)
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
