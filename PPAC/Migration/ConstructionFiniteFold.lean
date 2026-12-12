import PPAC.Migration.ProjectFromModel
import PPAC.Migration.ConstructionProbeRaw

/-! Fold a word of internal finite length by reading its letters from the
Kuratowski graph. The empty history uses the initial value. At a successor
the unique predecessor selects both a letter and the preceding fold value. -/
namespace PPAC.Migration.ConstructionFiniteFold
ppac_model M in_universe u
open ForcingSupportSize (MapsTo)
open ConstructionProbeRaw (native_sequence Old Cons cons_decomposition)

variable {w N S f n m H k y z : M.Carrier .set}
variable {initial : M.Carrier .set → Prop} {next : M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop}

abbrev Step (w N f : M.Carrier .set) (initial : M.Carrier .set → Prop)
    (next : M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop) (H y : M.Carrier .set) : Prop := ∃ k,
  (Project.FirstOrderSemantics.reduct M).mem k w ∧ MapsTo k N H ∧
  (((∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i k) ∧ initial y) ∨
    ∃ j s v, (Project.FirstOrderSemantics.reduct M).SuccessorOf k j ∧
      PureKuratowski.PairMember M j s f ∧ PureKuratowski.PairMember M j v H ∧ next s v y)

theorem at_length (hM : FirstOrder.Theory.Models M nativeZF)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hk : (Project.FirstOrderSemantics.reduct M).mem k w) (hH : MapsTo k N H) :
    Step w N f initial next H y ↔
      (((∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i k) ∧ initial y) ∨
        ∃ j s v, (Project.FirstOrderSemantics.reduct M).SuccessorOf k j ∧
          PureKuratowski.PairMember M j s f ∧ PureKuratowski.PairMember M j v H ∧ next s v y) := by
  constructor
  · rintro ⟨k',hk',hH',hy⟩
    have he := ForcingConditionGraphs.function_domain_unique hM hH.1 hH'.1
    subst k'
    exact hy
  · exact fun hy => ⟨k,hk,hH,hy⟩

theorem unique (hM : FirstOrder.Theory.Models M nativeZF)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w) (hf : MapsTo n S f)
    (initial_unique : ∀ y z, initial y → initial z → y = z)
    (next_unique : ∀ s v y z, next s v y → next s v z → y = z)
    (hy : Step w N f initial next H y) (hz : Step w N f initial next H z) : y = z := by
  obtain ⟨k,hk,hH,hy⟩ := hy
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hkOrd := hw.members_areOrdinals hZF k hk
  have hz := (at_length hM hw hk hH).mp hz
  rcases hy with ⟨hempty,hy⟩ | ⟨j,s,v,hkj,hjs,hjv,hy⟩
  · rcases hz with ⟨_,hz⟩ | ⟨j,s,v,hkj,_,_,_⟩
    · exact initial_unique _ _ hy hz
    · exact (hempty j hkj.predecessor_mem).elim
  · rcases hz with ⟨hempty,_⟩ | ⟨j',s',v',hkj',hjs',hjv',hz⟩
    · exact (hempty j hkj.predecessor_mem).elim
    · have he := SetTheory.Structure.SuccessorOf.predecessor_eq hZF.1
        (hkOrd.mem hkj.predecessor_mem) hkj hkj'
      subst j'
      have he := ForcingConditionGraphs.function_unique hf.1 hjs hjs'
      subst s'
      have he := ForcingConditionGraphs.function_unique hH.1 hjv hjv'
      subst v'
      exact next_unique _ _ _ _ hy hz

theorem total (hM : FirstOrder.Theory.Models M nativeZF)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hn : (Project.FirstOrderSemantics.reduct M).mem n w)
    (hmw : (Project.FirstOrderSemantics.reduct M).mem m w)
    (hSucc : (Project.FirstOrderSemantics.reduct M).SuccessorOf m n) (hf : MapsTo n S f)
    (initial_total : ∃ y, initial y)
    (next_total : ∀ s v, (Project.FirstOrderSemantics.reduct M).mem s S →
      (Project.FirstOrderSemantics.reduct M).mem v N → ∃ y, next s v y)
    (hH : (Project.FirstOrderSemantics.reduct M).IsSequenceInBelow (KuratowskiZF.interpretation hM) H m N) :
    ∃ y, Step w N f initial next H y := by
  have hZF := ModelTransfer.project_models_iff.mp hM
  obtain ⟨_,k,hkm,hH⟩ := hH
  have hk : (Project.FirstOrderSemantics.reduct M).mem k w := (hw.isOrdinal hZF).transitive m hmw k hkm
  have hMaps : MapsTo k N H := (ForcingSupportSize.native_mapsTo hM k N H).mpr hH.2
  by_cases hne : ∃ i, (Project.FirstOrderSemantics.reduct M).mem i k
  · obtain ⟨j,hjw,hkj⟩ := hw.exists_predecessor_of_mem_of_nonempty hZF hk hne
    have hjn : (Project.FirstOrderSemantics.reduct M).mem j n := by
      rcases (hSucc k).mp hkm with hkn | heq
      · exact (hw.members_areOrdinals hZF n hn).transitive k hkn j hkj.predecessor_mem
      · have he : k = n := (ModelTransfer.extensionality hM).eq_of_same_members k n heq
        exact he ▸ hkj.predecessor_mem
    obtain ⟨s,hjs,_⟩ := hf.1.2 j hjn
    obtain ⟨v,hjv,_⟩ := hMaps.1.2 j hkj.predecessor_mem
    obtain ⟨y,hy⟩ := next_total s v (hf.2 j s hjs) (hMaps.2 j v hjv)
    exact ⟨y,k,hk,hMaps,Or.inr ⟨j,s,v,hkj,hjs,hjv,hy⟩⟩
  · obtain ⟨y,hy⟩ := initial_total
    exact ⟨y,k,hk,hMaps,Or.inl ⟨fun i hi => hne ⟨i,hi⟩,hy⟩⟩

/-- A definable fold step satisfying the three local laws gives exactly one internal history. -/
theorem history (hM : FirstOrder.Theory.Models M nativeZF) {p : Nat}
    (schema : Project.BinarySchema p) (env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) p)
    {op : M.Carrier .set → M.Carrier .set → Prop} (read : schema.denote env = op)
    (hm : (Project.FirstOrderSemantics.reduct M).IsOrdinal m)
    (ht : ∀ G, (Project.FirstOrderSemantics.reduct M).IsSequenceInBelow (KuratowskiZF.interpretation hM) G m N →
      ∃ v, op G v)
    (hu : ∀ G v v', op G v → op G v' → v = v')
    (hr : ∀ G v, op G v → (Project.FirstOrderSemantics.reduct M).mem v N) :
    ∃ G, (Project.FirstOrderSemantics.reduct M).IsRecursiveSequenceIn (KuratowskiZF.interpretation hM) op G m N ∧
      ∀ K, (Project.FirstOrderSemantics.reduct M).IsRecursiveSequenceIn (KuratowskiZF.interpretation hM) op K m N → K = G := by
  obtain ⟨G,hG,huniq⟩ := ZF.recursiveSequenceIn_existsUnique (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) env schema hm (by
      rw [read]
      intro K hK
      obtain ⟨v,hv⟩ := ht K hK
      exact ⟨v,hv,fun v' hv' => hu K v' v hv' hv⟩) (by
      rw [read]
      exact fun K v _ hv => hr K v hv)
  rw [read] at hG huniq
  exact ⟨G,hG,huniq⟩

variable {start : M.Carrier .set → M.Carrier .set → Prop} {D zero q t s x : M.Carrier .set}

abbrev History (hM : FirstOrder.Theory.Models M nativeZF) (w N f : M.Carrier .set)
    (initial : M.Carrier .set → Prop) (next : M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop)
    (H m : M.Carrier .set) := (Project.FirstOrderSemantics.reduct M).IsRecursiveSequenceIn
      (KuratowskiZF.interpretation hM) (Step w N f initial next) H m N

abbrev Eval (hM : FirstOrder.Theory.Models M nativeZF) (w D S N : M.Carrier .set)
    (start : M.Carrier .set → M.Carrier .set → Prop) (next : M.Carrier .set → M.Carrier .set → M.Carrier .set → Prop)
    (q y : M.Carrier .set) : Prop := ∃ n m f x H,
  (Project.FirstOrderSemantics.reduct M).mem n w ∧ (Project.FirstOrderSemantics.reduct M).mem m w ∧
  (Project.FirstOrderSemantics.reduct M).SuccessorOf m n ∧ MapsTo n S f ∧
  (Project.FirstOrderSemantics.reduct M).mem x D ∧ PureKuratowski.Code M q f x ∧
  History hM w N f (start x) next H m ∧ PureKuratowski.PairMember M n y H

/-- Reading the empty word exposes the actual initial value of the fold. -/
theorem old (hM : FirstOrder.Theory.Models M nativeZF)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hz : ∀ i, ¬ (Project.FirstOrderSemantics.reduct M).mem i zero)
    (hOld : Old zero D x q) (hy : Eval hM w D S N start next q y) : start x y := by
  obtain ⟨n,m,f,x',H,hn,_,hmn,hf,_,hq,hH,hy⟩ := hy
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hOld.2 hq
  have hZF := ModelTransfer.project_models_iff.mp hM
  have he := SetTheory.Structure.IsSequenceOfLength.length_eq hZF.1
    (native_sequence hM (hw.members_areOrdinals hZF n hn) hf)
    (SetTheory.Structure.IsSequenceOfLength.empty (KuratowskiZF.interpretation hM) hz)
  subst n
  obtain ⟨R,hR,hStep⟩ := hH.2 zero hmn.predecessor_mem y hy
  have hHR := hH.restriction hmn.predecessor_mem hR
  have hMaps : MapsTo zero N R := (ForcingSupportSize.native_mapsTo hM zero N R).mpr hHR.1.2
  rcases (at_length hM hw hn hMaps).mp hStep with ⟨_,ha⟩ | ⟨j,s,v,hj,_,_,_⟩
  · exact ha
  · exact (hz j hj.predecessor_mem).elim

/-- Restriction of the recursive history reads the tail. Appending its final letter applies exactly one fold step. -/
theorem cons (hM : FirstOrder.Theory.Models M nativeZF)
    (hw : (Project.FirstOrderSemantics.reduct M).IsOmega w)
    (hCons : Cons w D S s t q) (hy : Eval hM w D S N start next q y) :
    ∃ v, Eval hM w D S N start next t v ∧ next s v y := by
  obtain ⟨n,m,f,g,x,hn,hmw,hmn,hf,hg,hx,_,ht,hq,happend⟩ := hCons
  obtain ⟨m',p,g',x',H,hmw',_,hpm,hg',_,hq',hH,hy⟩ := hy
  obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hq hq'
  have hZF := ModelTransfer.project_models_iff.mp hM
  have hnOrd := hw.members_areOrdinals hZF n hn
  have he := ForcingConditionGraphs.function_domain_unique hM hg.1 hg'.1
  subst m'
  have hDec := cons_decomposition hM hw hn hmw hmn hf hg happend
  obtain ⟨H0,hQ,hStep⟩ := hH.2 m hpm.predecessor_mem y hy
  have hHQ := hH.restriction hpm.predecessor_mem hQ
  have hMaps : MapsTo m N H0 := (ForcingSupportSize.native_mapsTo hM m N H0).mpr hHQ.1.2
  have hTail : History hM w N f (start x) next H0 m := by
    refine ⟨hHQ.1,?_⟩
    intro k hk v hkv
    obtain ⟨R,hR,hs⟩ := hHQ.2 k hk v hkv
    have hkw := (hw.isOrdinal hZF).transitive m hmw k hk
    have hHR := hHQ.restriction hk hR
    have hMR : MapsTo k N R := (ForcingSupportSize.native_mapsTo hM k N R).mpr hHR.1.2
    refine ⟨R,hR,(at_length hM hw hkw hMR).mpr ?_⟩
    rcases (at_length hM hw hkw hMR).mp hs with hzero | ⟨j,a,z,hkj,hja,hjz,hletter⟩
    · exact Or.inl hzero
    · have hjn : (Project.FirstOrderSemantics.reduct M).mem j n := by
        rcases (hmn k).mp hk with hkn | heq
        · exact hnOrd.transitive k hkn j hkj.predecessor_mem
        · have he : k = n := (ModelTransfer.extensionality hM).eq_of_same_members k n heq
          exact he ▸ hkj.predecessor_mem
      exact Or.inr ⟨j,a,z,hkj,(hDec.prefix_restriction.2 j a).mpr ⟨hjn,hja⟩,hjz,hletter⟩
  rcases (at_length hM hw hmw hMaps).mp hStep with ⟨hempty,_⟩ | ⟨j,a,v,hmj,hja,hjv,hletter⟩
  · exact (hempty n hmn.predecessor_mem).elim
  · have he := SetTheory.Structure.SuccessorOf.predecessor_eq hZF.1 hnOrd hmn hmj
    subst j
    have he := ForcingConditionGraphs.function_unique hg.1 hja hDec.last_value
    subst a
    exact ⟨v,⟨n,m,f,x,H0,hn,hmw,hmn,hf,hx,ht,hTail,hjv⟩,hletter⟩

end PPAC.Migration.ConstructionFiniteFold
