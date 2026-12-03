import PPAC.Migration.HenkinQuotientTruth
import PPAC.Migration.HenkinFormulaBasis

namespace PPAC.Migration.HenkinFormulaShape
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional PureSyntaxQuotation HenkinAtoms HenkinAssignment HenkinAtomicRebase
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M

/-- A variable of the standard matrix is either still bound or has already
been opened with a permanent name from the internal Henkin construction. -/
abbrev Slot (D : Type) := Sum Nat D
abbrev Slots (D : Type) (ctx : Ctx) := Fin ctx.length → Slot D

def push {D ctx s} (σ : Slots D ctx) : Slots D (s :: ctx) :=
  Fin.cases (.inl 0) (fun i => (σ i).map Nat.succ id)

def slotOf {bound} {s : SetSort} {D : Type} (σ : Slots D bound) : Tm bound [] s → Slot D
  | .bvar i => σ ⟨i.index,i.index_lt_length⟩
  | .fvar i => nomatch i
  | .app f _ => nomatch f

def isBound {D} : Slot D → Bool
  | .inl _ => true
  | .inr _ => false

def indexFor : Slot (V).Domain → (V).Domain → Prop
  | .inl k, r => Num (M := M) k r
  | .inr name, r => name = r

def Reads (w a b : (V).Domain) (slot : Slot (V).Domain) (x : (V).Domain) :=
  ∃ r, (V).mem r w ∧ indexFor (M := M) slot r ∧ Operand (M := M) (isBound slot) w a r b x

def atomFormula {bound} (member : Bool) (l r : Tm bound []) : Fm bound [] :=
  if member then .rel .membership (.cons l (.cons r .nil)) else .equal l r

/-- Codes are always the original checker codes. The indices on this relation
record which variables of the fixed standard matrix those codes denote. -/
inductive Shape (w F : (V).Domain) : {ctx : Ctx} → Slots (V).Domain ctx → Fm ctx [] →
    (a b n : (V).Domain) → Prop where
  | falsum {ctx σ a b} (typed : HenkinRebase.Typed (M := M) w a b F) :
      Shape w F (ctx := ctx) σ .falsum a b F
  | atom {ctx} {σ : Slots (V).Domain ctx} {a b x y n} (member : Bool) (l r : Tm ctx [])
      (left : Reads (M := M) w a b (slotOf σ l) x) (right : Reads (M := M) w a b (slotOf σ r) y)
      (head : HenkinRelations.Atom (M := M) member w x y n) (typed : HenkinRebase.Typed (M := M) w a b n) :
      Shape w F σ (atomFormula member l r) a b n
  | imp {ctx σ a b n x y p q} (left : Shape w F (ctx := ctx) σ p a b x) (right : Shape w F σ q a b y)
      (head : HenkinBinary.Head (M := M) 2 w x y n) (typed : HenkinRebase.Typed (M := M) w a b n) :
      Shape w F σ (.imp p q) a b n
  | ex {ctx : Ctx} {σ : Slots (V).Domain ctx} {a b n A x} {s : SetSort} {p : Fm (s :: ctx) []}
      (succ : (V).SuccessorOf A a) (natA : (V).mem A w)
      (body : Shape w F (ctx := s :: ctx) (push σ) p A b x) (head : HenkinExistential.Head (M := M) w x n)
      (typed : HenkinRebase.Typed (M := M) w a b n) : Shape w F σ (.existsE s p) a b n

theorem Shape.typed {w F ctx σ p a b n} (shape : Shape (M := M) w F (ctx := ctx) σ p a b n) :
    HenkinRebase.Typed (M := M) w a b n := by cases shape <;> assumption

include hM
/-- Transport the entire standard matrix through an arbitrary internal length
of scope growth, even when bound variables and permanent names occur together. -/
theorem rebase {w F ctx σ p a b n B N} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (qf : HenkinTrajectory.QuotedFalse (M := M) w F) (aw : (V).mem a w)
    (shape : Shape (M := M) w F (ctx := ctx) σ p a b n) (rb : HenkinRebase.Rebased hM w a b n B N) :
    Shape (M := M) w F σ p a B N := by
  induction shape generalizing B N with
  | falsum typed =>
    obtain rfl := HenkinTheory.false_fixed hM ow qf rb
    exact .falsum (HenkinRebase.rebased_typed hM rb)
  | atom member l r left right head typed =>
    obtain ⟨i,iw,si,xi⟩ := left
    obtain ⟨j,jw,sj,yj⟩ := right
    obtain ⟨X,Y,hX,hY,hN⟩ := rebase_operands hM ow aw iw jw xi yj head typed rb
    exact .atom member l r ⟨i,iw,si,hX⟩ ⟨j,jw,sj,hY⟩ hN (HenkinRebase.rebased_typed hM rb)
  | imp left right head typed ihl ihr =>
    have bw := (HenkinRebase.natural_fields hM (HenkinRebase.rebased_typed hM rb)).1
    have le := HenkinRebase.origin_le hM ow rb
    obtain ⟨X,rx⟩ := HenkinRebase.rebase_exists hM ow left.typed bw le
    obtain ⟨Y,ry⟩ := HenkinRebase.rebase_exists hM ow right.typed bw le
    exact .imp (ihl aw rx) (ihr aw ry) (HenkinBinary.rebase_head hM 2 ow left.typed right.typed typed head bw le rx ry rb)
      (HenkinRebase.rebased_typed hM rb)
  | ex su natA body head typed ih =>
    obtain ⟨X,rx,hX⟩ := HenkinQuantifier.rebase_head hM ow su body.typed typed head rb
    exact .ex su natA (ih natA rx) hX (HenkinRebase.rebased_typed hM rb)

end PPAC.Migration.HenkinFormulaShape
