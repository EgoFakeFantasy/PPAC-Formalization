/- Pinned ProbeWords.Word.letterAct: its two source branches, exact front
reduction, equivariance and injectivity from the existing separated alphabet. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ConstructionProbeWordQuotient

namespace PPAC.Migration.ConstructionProbeLetterAction
ppac_model M in_universe u
open ConstructionProbeRaw ConstructionProbeRawAction
open ConstructionProbeReduced (reduced_oldAct reduced_cons)
open ConstructionProbeWord (WordCarrier word_raw wordCarrier wordCarrier_freeClosed wordCarrier_semantics)
open ConstructionProbeRawActionSyntax (oldAct oldAct_freeClosed oldAct_semantics headDiv headDiv_freeClosed headDiv_semantics)
open ConstructionProbeWordQuotient
open ConstructionProbeAlphabet (Alphabet alphabet alphabet_freeClosed alphabet_semantics)
open ConstructionProbeAction (projected_range projected_indices)
open ForcingDiagramOrder (Product product product_semantics)
open ForcingDiagramPoset (LeftCancelMonoid)
set_option maxRecDepth 8192

def LetterAct (w D S zero mul A b W E s q r : M.Carrier .set) : Prop :=
  (Project.FirstOrderSemantics.reduct M).mem s S ∧
  (Project.FirstOrderSemantics.reduct M).mem q W ∧
  ((HeadDiv w D S zero mul A b q ∧ ∃ v z,
    QuotientValue w D S zero mul A W b q v ∧ PureKuratowski.PairMember M s z E ∧
      OldAct w D S zero mul A z v r) ∨
    (¬ HeadDiv w D S zero mul A b q ∧ Cons w D S s q r))

theorem letterAct_word (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E s q r : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hW : WordCarrier w D S mul A b W) (h : LetterAct w D S zero mul A b W E s q r) :
    (Project.FirstOrderSemantics.reduct M).mem r W := by
  rcases h.2.2 with ⟨_,v,z,hv,_,hact⟩ | ⟨hnot,hcons⟩
  · exact (hW r).mpr ((reduced_oldAct hM hw hz hzw hact).mpr ((hW v).mp hv.2.1))
  · exact (hW r).mpr ((reduced_cons hM hw hz hzw hcons).mpr ⟨(hW q).mp h.2.1,hnot⟩)

theorem letterAct_total (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I s q : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W)
    (hb : (Project.FirstOrderSemantics.reduct M).mem b D)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s S)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q W) :
    ∃ r, LetterAct w D S zero mul A b W E s q r := by
  by_cases hHead : HeadDiv w D S zero mul A b q
  · obtain ⟨v,hv⟩ := quotient_total hM hw hz hzw hW hb hq hHead
    have hE := hAlpha.2.2.2.1
    obtain ⟨z,hzE,_⟩ := hE.1.2 s hs
    obtain ⟨r,hr⟩ := oldAct_total hM hw hz hzw hm hAlpha.1 hAlpha.2.1
      (hE.2 s z hzE) (word_raw hW hv.2.1)
    exact ⟨r,hs,hq,Or.inl ⟨hHead,v,z,hv,hzE,hr⟩⟩
  · obtain ⟨r,hr⟩ := exists_cons hM hw hs (word_raw hW hq)
    exact ⟨r,hs,hq,Or.inr ⟨hHead,hr⟩⟩

theorem letterAct_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I s q r r' : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hr : LetterAct w D S zero mul A b W E s q r)
    (hr' : LetterAct w D S zero mul A b W E s q r') : r = r' := by
  rcases hr.2.2 with ⟨hHead,v,z,hv,hzE,hact⟩ | ⟨hnot,hcons⟩
  · rcases hr'.2.2 with ⟨_,v',z',hv',hzE',hact'⟩ | ⟨hnot,_⟩
    · have he := quotient_unique hM hw hz hm hAlpha.2.2.1 hv hv'
      subst v'
      have he := ForcingConditionGraphs.function_unique hAlpha.2.2.2.1.1 hzE hzE'
      subst z'
      exact oldAct_unique hM hw hz hm hAlpha.2.1 hact hact'
    · exact (hnot hHead).elim
  · rcases hr'.2.2 with ⟨hHead,_⟩ | ⟨_,hcons'⟩
    · exact (hnot hHead).elim
    · exact cons_unique hM hw hcons hcons'

/-- Source letterAct_oldAct_b, including both directions of its value relation. -/
theorem letterAct_oldAct_b (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I s q r z v : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hW : WordCarrier w D S mul A b W)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s S)
    (hq : (Project.FirstOrderSemantics.reduct M).mem q W)
    (hact : OldAct w D S zero mul A b q r) (hzE : PureKuratowski.PairMember M s z E) :
    LetterAct w D S zero mul A b W E s r v ↔ OldAct w D S zero mul A z q v := by
  have hHead : HeadDiv w D S zero mul A b r :=
    (ConstructionProbeRawAction.headDiv_iff hM hw hz hzw hact.1).mpr ⟨q,word_raw hW hq,hact⟩
  have hr : (Project.FirstOrderSemantics.reduct M).mem r W :=
    (hW r).mpr ((reduced_oldAct hM hw hz hzw hact).mpr ((hW q).mp hq))
  constructor
  · rintro ⟨_,_,hLetter⟩
    rcases hLetter with ⟨_,t,z',ht,hzE',htv⟩ | ⟨hnot,_⟩
    · have he := (quotient_oldAct_iff hM hw hz hzw hm hAlpha.2.2.1 hW hq hact).mp ht
      subst t
      have he := ForcingConditionGraphs.function_unique hAlpha.2.2.2.1.1 hzE' hzE
      subst z'
      exact htv
    · exact (hnot hHead).elim
  · intro hv
    exact ⟨hs,hr,Or.inl ⟨hHead,q,z,⟨hr,hq,hact⟩,hzE,hv⟩⟩

/-- Source equivariance: act by a after prepending s, or prepend a.s. -/
theorem oldAct_letterAct (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I a s t q r v : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hletter : Product A a s t)
    (hL : LetterAct w D S zero mul A b W E s q r)
    (hact : OldAct w D S zero mul A a r v) : LetterAct w D S zero mul A b W E t q v := by
  refine ⟨projected_range hAlpha.2.1 hletter,hL.2.1,?_⟩
  rcases hL.2.2 with ⟨hHead,u,z,hu,hzE,hzr⟩ | ⟨hnot,hcons⟩
  · obtain ⟨az,_,haz⟩ := (hm.2.1 a hact.1).1 z (hAlpha.2.2.2.1.2 s z hzE)
    exact Or.inl ⟨hHead,u,az,hu,hAlpha.2.2.2.2.1 a s t z az hletter hzE haz,
      oldAct_mul hM hw hz hm hAlpha.2.2.1 haz hzr hact⟩
  · obtain ⟨_,t',ht',hcons'⟩ := (oldAct_cons_iff hM hw hz hcons).mp hact
    obtain ⟨p,hp,hpt⟩ := hletter
    obtain ⟨p',hp',hpt'⟩ := ht'
    have he := KuratowskiZF.code_unique hM hp hp'
    subst p'
    have he := ForcingConditionGraphs.function_unique hAlpha.2.1.1 hpt' hpt
    subst t'
    exact Or.inr ⟨hnot,hcons'⟩

/-- The exact source separated-alphabet obstruction. -/
theorem not_headDiv_exit_cons (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A E e I s z q r : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hAlpha : Alphabet D mul e S I A E)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s S)
    (hzE : PureKuratowski.PairMember M s z E) (hcons : Cons w D S s q r) :
    ¬ HeadDiv w D S zero mul A z r := by
  intro hHead
  exact hAlpha.2.2.2.2.2 s z hs hzE ((headDiv_cons_iff hM hw hz hcons).mp hHead)

theorem oldAct_exit_ne_cons (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A E e I s z v q r : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hAlpha : Alphabet D mul e S I A E)
    (hs : (Project.FirstOrderSemantics.reduct M).mem s S)
    (hzE : PureKuratowski.PairMember M s z E)
    (hact : OldAct w D S zero mul A z v r) (hcons : Cons w D S s q r) : False := by
  apply not_headDiv_exit_cons hM hw hz hAlpha hs hzE hcons
  exact (ConstructionProbeRawAction.headDiv_iff hM hw hz hzw hact.1).mpr
    ⟨v,(oldAct_raw hM hz hzw hact).1,hact⟩

theorem letterAct_injective (hM : FirstOrder.Theory.Models M nativeZF)
    {w D S zero mul A b W E e I s q q' r : M.Carrier .set}
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ z, ¬ (Project.FirstOrderSemantics.reduct M).mem z zero)
    (hzw : (Project.FirstOrderSemantics.reduct M).mem zero w)
    (hm : LeftCancelMonoid D mul e) (hAlpha : Alphabet D mul e S I A E)
    (hq : LetterAct w D S zero mul A b W E s q r)
    (hq' : LetterAct w D S zero mul A b W E s q' r) : q = q' := by
  rcases hq.2.2 with ⟨_,v,z,hv,hzE,hact⟩ | ⟨_,hcons⟩
  · rcases hq'.2.2 with ⟨_,v',z',hv',hzE',hact'⟩ | ⟨_,hcons'⟩
    · have he := ForcingConditionGraphs.function_unique hAlpha.2.2.2.1.1 hzE hzE'
      subst z'
      have he := oldAct_injective hM hw hz hm hAlpha.2.2.1 hact hact'
      subst v'
      exact oldAct_unique hM hw hz hm hAlpha.2.1 (oldAct_quotient hv) (oldAct_quotient hv')
    · exact (oldAct_exit_ne_cons hM hw hz hzw hAlpha hq.1 hzE hact hcons').elim
  · rcases hq'.2.2 with ⟨_,v',z',_,hzE',hact'⟩ | ⟨_,hcons'⟩
    · exact (oldAct_exit_ne_cons hM hw hz hzw hAlpha hq'.1 hzE' hact' hcons).elim
    · exact (cons_injective hM hw hcons hcons').2

def letterAct {m : Nat} (w D S zero mul A b W E s q r : Fin m) : Project.Formula 1 m :=
  (.conj (.mem (.bound s) (.bound S)) (.conj (.mem (.bound q) (.bound W)) (.disj (.conj (headDiv w D S zero
    mul A b q) (.existsE (.existsE (.conj (quotientValue w.succ.succ D.succ.succ S.succ.succ zero.succ.succ
    mul.succ.succ A.succ.succ W.succ.succ b.succ.succ q.succ.succ 1) (.conj (ProjectSyntax.encode id
    (Source.SetLanguage.edge E.succ.succ s.succ.succ 0)) (oldAct w.succ.succ D.succ.succ S.succ.succ
    zero.succ.succ mul.succ.succ A.succ.succ 0 1 r.succ.succ)))))) (.conj (.neg (headDiv w D S zero mul A b
    q)) (cons w D S s q r)))))

interpret_project_formula letterAct {m} (w D S zero mul A b W E s q r) ↔ LetterAct
  closed_with [ProjectSyntax.freeClosed, headDiv_freeClosed, quotientValue_freeClosed, oldAct_freeClosed,
    cons_freeClosed]
  interpreted_with [headDiv_semantics hM, quotientValue_semantics hM, oldAct_semantics hM, cons_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge]

end PPAC.Migration.ConstructionProbeLetterAction
