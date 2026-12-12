import PPAC.Migration.ObtainObject
import PPAC.Migration.ContextFrames
import PPAC.Migration.ContextTransport
import PPAC.Migration.ReplacementPredicates

/-! 收集界到精确像的逻辑核心。源证书最后可直接编译为原Hilbert核Derives。 -/
namespace PPAC.Migration.ExactImage
open Source ReplacementPredicates SourceLogic

/-- 功能性把一个界内见证扩展为对同一输入的全部输出的界。 -/
theorem bounded_output {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m)
    (x y w : Fin m) (hf : Derives Γ (fiber p ρ x))
    (hb : Derives Γ (boundFiber p ρ w x)) (hxy : Derives Γ (rel p ρ x y)) :
    Derives Γ (.mem y w) := by
  obtain_object [change] U := ((rel p (paramsUp ρ) x.castSucc (Fin.last m)).conj
    (unique p (paramsUp ρ) x.castSucc (Fin.last m)) : Formula (m+1)) from hf in Γu : Γ
  change Derives Γu (.mem y.castSucc w.castSucc)
  have hu : Derives Γu (unique p (paramsUp ρ) x.castSucc (Fin.last m)) :=
    .conjR (.hyp (Or.inl rfl))
  move_facts (under · U) with [hb => hb' : boundFiber_rename, hxy => hxy' : rel_rename]
  obtain_object [change] Z := ((Formula.mem (Fin.last (m+1)) w.castSucc.castSucc).conj
    (rel p (paramsUp (paramsUp ρ)) x.castSucc.castSucc (Fin.last (m+1))) : Formula (m+2)) from hb' in Γz : Γu
  change Derives Γz (.mem y.castSucc.castSucc w.castSucc.castSucc)
  move_facts (under · Z) with [hu => hu' : unique_rename, hxy' => hxy'' : rel_rename]
  have hz : Derives Γz Z := .hyp (Or.inl rfl)
  have hyu := Derives.impE
    (specialize_unique p (paramsUp (paramsUp ρ)) x.castSucc.castSucc
      (Fin.last m).castSucc y.castSucc.castSucc hu') hxy''
  have hzu := Derives.impE
    (specialize_unique p (paramsUp (paramsUp ρ)) x.castSucc.castSucc
      (Fin.last m).castSucc (Fin.last (m+1)) hu') (Derives.conjR hz)
  exact mem_subst (eq_trans hzu (eq_symm hyu)) (Derives.conjL hz)

/-- 任意关系输出均落在收集界中；没有从存在命题中抽取Lean选择函数。 -/
theorem image_bounded {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m)
    (a w y : Fin m) (ht : Derives Γ (total p ρ a)) (hb : Derives Γ (covered p ρ a w))
    (hi : Derives Γ (image p ρ a y)) : Derives Γ (.mem y w) := by
  obtain_object [change] X := ((Formula.mem (Fin.last m) a.castSucc).conj
    (rel p (paramsUp ρ) (Fin.last m) y.castSucc) : Formula (m+1)) from hi in Γx : Γ
  change Derives Γx (.mem y.castSucc w.castSucc)
  move_facts (under · X) with [ht => ht' : total_rename, hb => hb' : covered_rename]
  have hx : Derives Γx X := .hyp (Or.inl rfl)
  exact bounded_output p (paramsUp ρ) (Fin.last m) y.castSucc w.castSucc
    (.impE (specialize_total p (paramsUp ρ) a.castSucc (Fin.last m) ht') (.conjL hx))
    (.impE (specialize_covered p (paramsUp ρ) a.castSucc w.castSucc (Fin.last m) hb') (.conjL hx))
    (.conjR hx)

/-- 有界分离结果确实是整个精确像，不只是包含某些已选见证。 -/
theorem exact_image {n m} {Γ : Context m} (p : Formula (n+2)) (ρ : Fin n → Fin m)
    (a w c : Fin m) (ht : Derives Γ (total p ρ a)) (hb : Derives Γ (covered p ρ a w))
    (hs : Derives Γ (separated p ρ a w c)) : Derives Γ (exactImage p ρ a c) := by
  open_universals 1 in Γ' : Γ
  carry_facts Γ' via (Derives.rename Fin.castSucc) with [ht ⇒ ht' : (total p (paramsUp ρ) a.castSucc) by_simp [Formula.raise, total_rename],
    hb ⇒ hb' : (covered p (paramsUp ρ) a.castSucc w.castSucc) by_simp [Formula.raise, covered_rename],
    hs ⇒ hs' : (separated p (paramsUp ρ) a.castSucc w.castSucc c.castSucc) by_simp [Formula.raise, separated_rename]]
  have hsep := specialize_separated p (paramsUp ρ) a.castSucc w.castSucc c.castSucc (Fin.last m) hs'
  apply Derives.conjImpI
  · exact .conjR (.impE (.conjL (add hsep _)) (.hyp (Or.inl rfl)))
  · have hI : Derives (Context.add (image p (paramsUp ρ) a.castSucc (Fin.last m)) Γ')
        (image p (paramsUp ρ) a.castSucc (Fin.last m)) := .hyp (Or.inl rfl)
    have hW := image_bounded p (paramsUp ρ) a.castSucc w.castSucc (Fin.last m)
      (add ht' _) (add hb' _) hI
    exact .impE (.conjR (add hsep _)) (.conjI hW hI)
end PPAC.Migration.ExactImage
