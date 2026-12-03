import PPAC.Migration.HenkinMixedHeads
import PPAC.Migration.CheckerAtomReading

namespace PPAC.Migration.HenkinBoundFields
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.SetTheory
open SetTheory.Definitional Internal HenkinAtoms HenkinAssignment HenkinOpeningFrame
attribute [local implicit_reducible] SetTheory.signature Project.FirstOrderSemantics.reduct
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
variable {M : FirstOrder.Structure.{0,0,0,0} ℒ} (hM : FirstOrder.Theory.Models M nativeZF)
local notation "V" => Project.FirstOrderSemantics.reduct M
local infixr:65 " ::: " => HenkinAtoms.cons

private def maps {m} (w c C d U J z t : Fin m) : Source.Formula m :=
  (SyntaxFreeShiftSyntax.shiftMap w c C U).conj ((SyntaxIdentityMapSyntax.identityMap w d J).conj
    (SyntaxMixedImageHead.head w C d z t))

private def Maps (w c C d U J z t : (V).Domain) := Source.Formula.Realize (V).mem
  (w ::: c ::: C ::: d ::: U ::: J ::: z ::: t ::: Fin.elim0) (maps 0 1 2 3 4 5 6 7)

private theorem maps_at {m} (v : Fin m → (V).Domain) (w c C d U J z t : Fin m) :
    Source.Formula.Realize (V).mem v (maps w c C d U J z t) ↔
      Maps (M := M) (v w) (v c) (v C) (v d) (v U) (v J) (v z) (v t) := by
  let r : Fin 8 → Fin m := w ::: c ::: C ::: d ::: U ::: J ::: z ::: t ::: Fin.elim0
  have eq : (maps 0 1 2 3 4 5 6 7).rename r = maps w c C d U J z t := by
    simp only [maps,Source.Formula.rename,SyntaxFreeShiftSyntax.shiftMap_rename,
      SyntaxIdentityMapSyntax.identityMap_rename,SyntaxMixedImageHead.head_rename]
    rfl
  rw [← eq,DefinableMinimaChoice.realize_rename]
  simp only [r,Maps,map_cons,map_nil]

private theorem maps_of_lift {w R S a b c d A C K H}
    (hl : Lift (M := M) w R S a b c d A C K H) :
    ∃ U J z t, Maps (M := M) w c C d U J z t := by
  let v : Fin 11 → (V).Domain := w ::: R ::: S ::: a ::: b ::: c ::: d ::: A ::: C ::: K ::: H ::: Fin.elim0
  let r := @HornBinderSyntax.old 11 4
  let s := @HornBinderSyntax.old 15 4
  let x := @HornBinderSyntax.slot 11 4
  let y := @HornBinderSyntax.slot 15 4
  obtain ⟨e,keep,row⟩ := CheckerAtomReading.unpack 4 (v := v)
    (p := SyntaxCodedMixedBinderSyntax.body 0 1 2 3 4 5 6 7 8 9 10) hl
  obtain ⟨u,past,info⟩ := CheckerAtomReading.unpack 4 (v := e)
    (p := SyntaxMixedImageBinderSyntax.body (r 0) (x 0) (x 1) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (x 2) (x 3)) row.2.1
  have h := (maps_at u (s (r 0)) (s (r 5)) (s (r 8)) (s (r 6)) (y 0) (y 1) (y 2) (y 3)).mp
    ⟨info.1,info.2.1,info.2.2.1⟩
  simp only [r,s,past,keep] at h
  exact ⟨u (y 0),u (y 1),u (y 2),u (y 3),h⟩

/-- A protected bound index has itself as its image in the substitution
table. The numerical variable is the original checker variable at both ends. -/
def Fixed (w R a : (V).Domain) (i : Nat) := ∃ j x, Num (M := M) i j ∧
  (V).mem j a ∧ VariableCode (M := M) true w j x ∧ Field (M := M) w R j x

include hM
theorem zero {w R S a b c d A C K H} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hl : Lift (M := M) w R S a b c d A C K H) : Fixed (M := M) w K A 0 := by
  obtain ⟨U,J,z,t,hm⟩ := maps_of_lift hl
  let v := w ::: R ::: S ::: a ::: b ::: c ::: d ::: A ::: C ::: K ::: H ::: U ::: J ::: z ::: t ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  have m : Source.Derives Γ (maps 0 5 8 6 11 12 13 14) := .hyp ((maps_at v 0 5 8 6 11 12 13 14).mpr hm)
  have hd := Source.Derives.conjR (.conjR m)
  have eq := SyntaxCodedMixedBinderFields.zero_iff (SourceInterpretation.zf hM v) 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 14
    (.hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)) (.hyp ((lift_at v 0 1 2 3 4 5 6 7 8 9 10).mpr hl))
    (.conjL m) (.conjL (.conjR m)) hd
  have field := SourceInterpretation.read v (Source.Derives.impE (.conjR eq) (.eqRefl _))
  exact ⟨z,t,(num_at v 0 13).mp (SourceInterpretation.read v (.conjL hd)),field.1,
    (variable_at v true 0 13 14).mp (SourceInterpretation.read v (.conjL (.conjR hd))), (field_at v 0 9 13 14).mp field.2⟩

theorem succ {w R S a b c d A C K H i} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hl : Lift (M := M) w R S a b c d A C K H) (old : Fixed (M := M) w R a i) : Fixed (M := M) w K A (i+1) := by
  obtain ⟨U,J,z,t,hm⟩ := maps_of_lift hl
  obtain ⟨j,x,nj,ja,vx,field⟩ := old
  obtain ⟨l,sj⟩ := KP.exists_successor (ZF.modelsKP (ModelTransfer.project_models_iff.mp hM)) j
  let p := w ::: l ::: j ::: Fin.elim0
  have nl := SyntaxNumeralSyntax.intro_succ (Γ := SourceInterpretation.valuation (V).mem p) i 1 2
    (.hyp ((num_at p i 2).mpr nj)) (.hyp ((HenkinRebase.succ_at hM p 1 2).mpr sj))
  have lw := SyntaxNumerals.range (SourceInterpretation.zf hM p) (i+1) 0 1
    (.hyp ((ConstructibleParameters.omega_at _ p 0).mpr ow)) nl
  obtain ⟨y,_,vy⟩ := SourceInterpretation.read p (SyntaxVariables.exists_code (SourceInterpretation.zf hM p) true 0 1
    (.hyp ((ConstructibleParameters.omega_at _ p 0).mpr ow)) lw)
  have code := (variable_at (Fin.lastCases (motive := fun _ => (V).Domain) y p) true (0 : Fin 3).castSucc
    (1 : Fin 3).castSucc (Fin.last 3)).mp vy
  let v := w ::: R ::: S ::: a ::: b ::: c ::: d ::: A ::: C ::: K ::: H ::: U ::: J ::: z ::: t ::: j ::: l ::: x ::: y ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have inSource : Source.Derives Γ (.mem 15 3) := .hyp (by change (V).mem j a; exact ja)
  have m : Source.Derives Γ (maps 0 5 8 6 11 12 13 14) := .hyp ((maps_at v 0 5 8 6 11 12 13 14).mpr hm)
  have lifted : Source.Derives Γ (SyntaxCodedMixedBinderSyntax.lifted 0 1 2 3 4 5 6 7 8 9 10) :=
    .hyp ((lift_at v 0 1 2 3 4 5 6 7 8 9 10).mpr hl)
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have oldField : Source.Derives Γ (StructuralListFieldSyntax.field 0 1 15 17) := .hyp ((field_at v 0 1 15 17).mpr field)
  have step : Source.Derives Γ (OmegaSyntax.successor 16 15) := .hyp ((HenkinRebase.succ_at hM v 16 15).mpr sj)
  have eq := SyntaxCodedMixedBinderFields.bound_iff zf 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 16 15 17 18 omega lifted
    (.conjL m) (.conjL (.conjR m)) (.conjR (.conjR m)) inSource step oldField
  have ty := SyntaxMixedImageCodeFields.field_type 0 3 5 6 1 15 17
    (.conjL (SyntaxCodedMixedBinderTyping.input_lists 0 1 2 3 4 5 6 7 8 9 10 lifted)) inSource oldField
  have shift := AbstractBinderRename.bound_at zf 0 11 12 5 6 8 17 18 15 16 omega (.conjL m) (.conjL (.conjR m))
    ty (.hyp ((variable_at v true 0 15 17).mpr vx)) step
  have result := SourceInterpretation.read v (Source.Derives.impE (.conjR eq)
    (.impE (.conjR shift) (.hyp ((variable_at v true 0 16 18).mpr code))))
  exact ⟨l,y,(num_at p (i+1) 1).mp (SourceInterpretation.read p nl),result.1,code,(field_at v 0 9 16 18).mp result.2⟩

/-- The lift has exactly the same value at every old free input whose
image is a free variable. This includes all permanent Henkin names. -/
theorem free_name {w R S a b c d A C K H j t k} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (hl : Lift (M := M) w R S a b c d A C K H) (jb : (V).mem j b)
    (atJ : Field (M := M) w S j t) (var : Var (M := M) w k t) : Field (M := M) w H j t := by
  obtain ⟨U,J,z,e,hm⟩ := maps_of_lift hl
  let v := w ::: R ::: S ::: a ::: b ::: c ::: d ::: A ::: C ::: K ::: H ::: U ::: J ::: z ::: e ::: j ::: t ::: k ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have omega : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have maps' : Source.Derives Γ (maps 0 5 8 6 11 12 13 14) := .hyp ((maps_at v 0 5 8 6 11 12 13 14).mpr hm)
  have lift : Source.Derives Γ (SyntaxCodedMixedBinderSyntax.lifted 0 1 2 3 4 5 6 7 8 9 10) :=
    .hyp ((lift_at v 0 1 2 3 4 5 6 7 8 9 10).mpr hl)
  have field : Source.Derives Γ (StructuralListFieldSyntax.field 0 2 15 16) := .hyp ((field_at v 0 2 15 16).mpr atJ)
  have inside : Source.Derives Γ (.mem 15 4) := .hyp jb
  have input := SyntaxCodedMixedBinderTyping.input_lists 0 1 2 3 4 5 6 7 8 9 10 lift
  have typed := SyntaxMixedImageCodeFields.field_type 0 4 5 6 2 15 16 (.conjR input) inside field
  have code : Source.Derives Γ (SyntaxVariableSyntax.code false 0 17 16) := .hyp ((var_at v 0 17 16).mpr var)
  have move := AbstractBinderRename.free_at zf 0 11 12 5 6 8 16 16 17 omega (.conjL maps') (.conjL (.conjR maps')) typed code
  have eqn := SyntaxCodedMixedBinderFields.free_iff zf 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 16
    omega lift (.conjL maps') (.conjL (.conjR maps')) (.conjR (.conjR maps')) inside field
  exact (field_at v 0 10 15 16).mp (SourceInterpretation.read v (.conjR (.impE (.conjR eqn) (.impE (.conjR move) code))))

theorem read_fixed {w R S a b c d j x y k} (ow : ConstructibleParameters.omegaValue (V).mem w)
    (fixed : Fixed (M := M) w R a k) (index : Num (M := M) k j) (vx : VariableCode (M := M) true w j x)
    (mix : MixedTerm (M := M) w R S a b c d x y) :
    HenkinFormulaShape.Reads (M := M) w c d (.inl k) y := by
  obtain ⟨i,t,nat,inside,vt,field⟩ := fixed
  let v := w ::: R ::: S ::: a ::: b ::: c ::: d ::: j ::: i ::: x ::: y ::: t ::: Fin.elim0
  let Γ := SourceInterpretation.valuation (V).mem v
  let zf := SourceInterpretation.zf hM v
  have eq : i = j := SourceInterpretation.read v (SyntaxNumerals.unique zf k 8 7
    (.hyp ((num_at v k 8).mpr nat)) (.hyp ((num_at v k 7).mpr index)))
  subst i
  have om : Source.Derives Γ (OmegaSyntax.omega 0) := .hyp ((ConstructibleParameters.omega_at _ v 0).mpr ow)
  have vl : Source.Derives Γ (SyntaxVariableSyntax.code true 0 7 9) := .hyp ((variable_at v true 0 7 9).mpr vx)
  have sub : Source.Derives Γ (SyntaxCodedMixedTermSyntax.substituted 0 1 2 3 4 5 6 9 10) :=
    .hyp ((mixedTerm_at v 0 1 2 3 4 5 6 9 10).mpr mix)
  have lists := Source.Derives.conjL (SyntaxCodedMixedTermTyping.input_of_substituted 0 1 2 3 4 5 6 9 10 sub)
  have inSource : Source.Derives Γ (.mem 7 3) := .hyp (by change (V).mem j a; exact inside)
  have back := Source.Derives.impE (.conjR (SyntaxCodedMixedTermFields.at_field zf true 0 1 2 3 4 5 6 9 11 7 om lists vl))
    (.conjI inSource (.hyp ((field_at v 0 1 7 11).mpr field)))
  have equal : y = t := SourceInterpretation.read v (SyntaxCodedMixedTermUnique.unique zf 0 1 2 3 4 5 6 9 10 11 om sub back)
  have typ := SyntaxMixedImageCodeFields.field_type 0 3 5 6 1 7 11 (.conjL lists) inSource
    (.hyp ((field_at v 0 1 7 11).mpr field))
  have vc : Source.Derives Γ (SyntaxVariableSyntax.code true 0 7 11) := .hyp ((variable_at v true 0 7 11).mpr vt)
  have small := SourceInterpretation.read v (SyntaxTerms.member zf true 0 5 6 11 7 om vc typ)
  have jw := SourceInterpretation.read v (SyntaxNumerals.range zf k 0 7 om (.hyp ((num_at v k 7).mpr index)))
  exact ⟨j,jw,index,small,equal.symm ▸ vt⟩

end PPAC.Migration.HenkinBoundFields
