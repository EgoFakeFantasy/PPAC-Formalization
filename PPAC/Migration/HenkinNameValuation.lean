import PPAC.Migration.HenkinAtomicInstance

namespace PPAC.Migration.HenkinNameValuation
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open YesMetaZFC.Logic.FirstOrder.FormalSystem.ProofT.ZFC
open SetTheory.Definitional Internal HenkinAssignment HenkinAtoms HenkinAxioms HenkinInstantiation
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

def index {free : PureSyntaxQuotation.Ctx} (v : FirstOrder.Variable free SetSort.set) : Fin free.length := ⟨v.index,v.index_lt_length⟩

structure Assignment (free : PureSyntaxQuotation.Ctx) (w z a b R S : (V).Domain) (xs : Fin free.length → (V).Domain) : Prop where
  width : Num (M := M) free.length a
  boundTable : Table (M := M) w z z b R
  freeTable : Table (M := M) w a z b S
  lookup : ∀ i j, Num (M := M) i.val j → Field (M := M) w S j (xs i)

include hM
theorem make (free : PureSyntaxQuotation.Ctx) {w z b} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (ez : ∀ u, ¬ (V).mem u z) (zw : (V).mem z w) (bw : (V).mem b w) (xs : Fin free.length → (V).Domain)
    (typed : ∀ i, Term (M := M) w z b (xs i)) : ∃ a R S, Assignment (M := M) free w z a b R S xs := by
  obtain ⟨a,_,na⟩ := numeral hM free.length ow
  obtain ⟨S,ts,ls⟩ := arguments hM ow zw bw na xs typed
  have nz : Num (M := M) 0 z := ez
  obtain ⟨R,tr,_⟩ := arguments hM ow zw bw nz (Fin.elim0 : Fin 0 → (V).Domain) (fun i => i.elim0)
  exact ⟨a,R,S,na,tr,ts,ls⟩

theorem atom {free} {w z a b R S xs q} (member : Bool) (x y : FirstOrder.Variable free SetSort.set)
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z)
    (args : Assignment (M := M) free w z a b R S xs) (head : HenkinRelations.Atom (M := M) member w (xs (index x)) (xs (index y)) q) :
    Instance (M := M) (HenkinAtomicInstance.formula member x y) w z a b R S q := by
  obtain ⟨i,_,ni⟩ := numeral hM x.index ow
  obtain ⟨j,_,nj⟩ := numeral hM y.index ow
  obtain ⟨p,hp,_⟩ := quotation hM (HenkinAtomicInstance.formula member x y) ow (show Num (M := M) 0 z from ez) args.width
  obtain ⟨sym,hs,hd⟩ : ∃ sym, Symbol (M := M) w sym ∧ (if member then Member (M := M) w sym (xs (index x)) (xs (index y)) q
      else Equality (M := M) w (xs (index x)) (xs (index y)) q) := by
    cases member with
    | true => exact head
    | false =>
      let v : Fin 1 → (V).Domain := fun _ => w
      obtain ⟨s,_,hs⟩ := SourceInterpretation.read v (SyntaxConstructors.exists_constructor (SourceInterpretation.zf hM v)
        0 0 0 Fin.elim0 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.eqRefl _))
      exact ⟨s,(symbol_at (Fin.lastCases (motive := fun _ => (V).Domain) s v) (0 : Fin 1).castSucc (Fin.last 1)).mp hs,head⟩
  let v : Fin 13 → (V).Domain := w ::: z ::: a ::: b ::: R ::: S ::: i ::: j ::: xs (index x) ::: xs (index y) ::: sym ::: p ::: q ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have na : Source.Derives Γ (SyntaxNumeralSyntax.numeral free.length 2) := .hyp ((num_at v _ 2).mpr args.width)
  have nx : Source.Derives Γ (SyntaxNumeralSyntax.numeral x.index 6) := .hyp ((num_at v _ 6).mpr ni)
  have ny : Source.Derives Γ (SyntaxNumeralSyntax.numeral y.index 7) := .hyp ((num_at v _ 7).mpr nj)
  have target : Source.Derives Γ (ForcingFormulaAtoms.atomCode member 0 10 8 9 12) := by
    cases member with
    | true => exact .hyp ((member_at v 0 10 8 9 12).mpr hd)
    | false => exact .hyp ((equality_at v 0 8 9 12).mpr hd)
  exact ⟨p,hp,(mixed_at v 0 4 5 1 2 1 3 11 12).mp (SourceInterpretation.read v (HenkinAtomicInstance.at_fields zf
    member x y 0 1 2 3 4 5 6 7 8 9 10 11 12 (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ez) na nx ny
    (SyntaxNumerals.less zf _ _ x.index_lt_length _ _ nx na) (SyntaxNumerals.less zf _ _ y.index_lt_length _ _ ny na)
    (.conjI (.hyp ((table_at v 0 1 1 3 4).mpr args.boundTable)) (.hyp ((table_at v 0 2 1 3 5).mpr args.freeTable)))
    (.hyp ((field_at v 0 5 6 8).mpr (args.lookup (index x) i ni))) (.hyp ((field_at v 0 5 7 9).mpr (args.lookup (index y) j nj)))
    (.hyp ((symbol_at v 0 10).mpr hs)) (.hyp ((quote_at v _ 0 11).mpr hp)) target))⟩

theorem imp {free} {φ ψ : PureSyntaxQuotation.Fm [] free} {w z a b R S xs f g h}
    (ow : ConstructibleParameters.omegaValue (V).mem w) (ez : ∀ t, ¬ (V).mem t z) (args : Assignment (M := M) free w z a b R S xs)
    (left : Instance (M := M) φ w z a b R S f) (right : Instance (M := M) ψ w z a b R S g)
    (head : HenkinBinary.Head (M := M) 2 w f g h) : Instance (M := M) (.imp φ ψ) w z a b R S h := by
  obtain ⟨p,hp,mf⟩ := left
  obtain ⟨q,hq,mg⟩ := right
  obtain ⟨n,hn,tn⟩ := quotation hM (.imp φ ψ) ow (show Num (M := M) 0 z from ez) args.width
  let v : Fin 12 → (V).Domain := w ::: z ::: a ::: b ::: R ::: S ::: p ::: q ::: n ::: f ::: g ::: h ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have raw : Source.Derives Γ (SyntaxLogicalSyntax.binaryCode 2 0 6 7 8) :=
    OriginalQuotationNodeFields.tree_to_constructor zf 7 [PureSyntaxQuotation.formulaTree φ,PureSyntaxQuotation.formulaTree ψ] 0 8
      (SyntaxAtomSyntax.two 6 7) omega
      (.conjI (.hyp ((quote_at v φ 0 6).mpr hp)) (.conjI (.hyp ((quote_at v ψ 0 7).mpr hq)) (.eqRefl _)))
      (.hyp ((quote_at v (.imp φ ψ) 0 8).mpr hn))
  have law := SyntaxMixedFormulaEndpoints.binary_iff zf 2 0 4 5 1 2 1 3 8 11 6 7 9 10 omega
    (.conjI (.hyp ((HenkinRebase.typed_at v 0 1 2 8).mpr tn)) (.conjI
      (.hyp ((table_at v 0 1 1 3 4).mpr args.boundTable)) (.hyp ((table_at v 0 2 1 3 5).mpr args.freeTable))))
    raw (.hyp ((HenkinBinary.head_at v 2 0 9 10 11).mpr head))
  exact ⟨n,hn,(mixed_at v 0 4 5 1 2 1 3 8 11).mp (SourceInterpretation.read v (.impE (.conjR law)
    (.conjI (.hyp ((mixed_at v 0 4 5 1 2 1 3 6 9).mpr mf)) (.hyp ((mixed_at v 0 4 5 1 2 1 3 7 10).mpr mg)))))⟩

end PPAC.Migration.HenkinNameValuation
