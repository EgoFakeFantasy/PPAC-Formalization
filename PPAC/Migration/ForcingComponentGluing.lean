/- Pinned ComponentGluing.gluingSetoid/Glued/toGlued:349-400.
The quotient uses the actual Matches relation on the entire chosen component.
Only existing native Separation/functional image/set-function constructors are
used. Consumers: ConcreteSystem.gluedLabel_cardinal, QuotientTransport and
CodeLinks; no host Quotient replaces the internal construction. -/
import PPAC.Migration.ModelFormulaContract
import PPAC.Migration.ForcingComponentMatches

namespace PPAC.Migration.ForcingComponentGluing
ppac_model M in_universe u
open ForcingSupportSize (MapsTo Injection)
open ConstructionComponentCofinal (EncodedArrow EncodedCommon)
open ForcingComponentFibers (VertexFiber ArrowMap Coherent)
open ForcingComponentMatches (Point Matches Related Laws)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def ComponentPoint (D I mul q objects maps root p : M.Carrier .set) : Prop :=
  Point D I mul q objects maps p ∧ ∃ v x, PureKuratowski.Code M p v x ∧ EncodedCommon D I mul q root v

def Component (D I mul q objects maps root P : M.Carrier .set) : Prop := ∀ p,
  (Project.FirstOrderSemantics.reduct M).mem p P ↔ ComponentPoint D I mul q objects maps root p

def Class (D I mul q objects maps P p C : M.Carrier .set) : Prop := ∀ r,
  (Project.FirstOrderSemantics.reduct M).mem r C ↔
    (Project.FirstOrderSemantics.reduct M).mem r P ∧ Matches D I mul q objects maps p r

def Classes (D I mul q objects maps P Q : M.Carrier .set) : Prop := ∀ C,
  (Project.FirstOrderSemantics.reduct M).mem C Q ↔
    ∃ p, (Project.FirstOrderSemantics.reduct M).mem p P ∧ Class D I mul q objects maps P p C

def Projection (D I mul q objects maps P pr : M.Carrier .set) : Prop := ∀ p C,
  PureKuratowski.PairMember M p C pr ↔
    (Project.FirstOrderSemantics.reduct M).mem p P ∧ Class D I mul q objects maps P p C

theorem class_unique (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q objects maps P p C E : M.Carrier .set}
    (hC : Class D I mul q objects maps P p C) (hE : Class D I mul q objects maps P p E) : C = E :=
  (ModelTransfer.extensionality hM).eq_of_same_members C E (fun r => (hC r).trans (hE r).symm)

theorem class_eq_iff (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q objects maps root P p r C E : M.Carrier .set}
    (hL : Laws D I mul q objects maps) (hP : Component D I mul q objects maps root P)
    (hr : (Project.FirstOrderSemantics.reduct M).mem r P)
    (hC : Class D I mul q objects maps P p C) (hE : Class D I mul q objects maps P r E) :
    C = E ↔ Matches D I mul q objects maps p r := by
  constructor
  · intro he
    have hself := (hE r).mpr ⟨hr,hL.1 r ((hP r).mp hr).1⟩
    exact ((hC r).mp (he.symm ▸ hself)).2
  · intro h
    apply (ModelTransfer.extensionality hM).eq_of_same_members
    intro s
    rw [hC s,hE s]
    exact and_congr_right fun _ => ⟨
      fun hs => hL.2.2.1 r p s (hL.2.1 p r h) hs,
      fun hs => hL.2.2.1 p r s h hs⟩

theorem common_between (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e q root v w : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hv : EncodedCommon D I mul q root v) (hw : EncodedCommon D I mul q root w) :
    EncodedCommon D I mul q v w := by
  obtain ⟨r,a,U,s,b,V,hroot,hv,hr,hs,hvC⟩ := hv
  obtain ⟨r',a',U',t,c,W,hroot',hw,_,ht,hwC⟩ := hw
  obtain ⟨rfl,rfl,rfl⟩ := ConstructionComponentCarrier.code_injective hroot hroot'
  exact ⟨s,b,V,t,c,W,hv,hw,hs,ht,ConstructionComponentVertices.common_trans hM hm hJ hs hr ht
    (ConstructionComponentVertices.common_symm hvC) hwC⟩

def ToGlued (w X Q pr b : M.Carrier .set) : Prop := MapsTo X Q b ∧ ∀ x C,
  PureKuratowski.PairMember M x C b ↔ (Project.FirstOrderSemantics.reduct M).mem x X ∧
    ∃ p, PureKuratowski.Code M p w x ∧ PureKuratowski.PairMember M p C pr

def componentPoint {m : Nat} (D I mul q objects maps root p : Fin m) : Project.Formula 1 m :=
  (.conj (ForcingComponentMatches.point D I mul q objects maps p) (.existsE (.existsE (.conj (ProjectSyntax.encode id (PairSyntax.ordered p.succ.succ 1 0)) (ConstructionComponentCofinal.encodedCommon D.succ.succ I.succ.succ mul.succ.succ q.succ.succ root.succ.succ 1)))))

interpret_project_formula componentPoint {m} (D I mul q objects maps root p) ↔ ComponentPoint
  closed_with [ProjectSyntax.freeClosed, ForcingComponentMatches.point_freeClosed,
    ConstructionComponentCofinal.encodedCommon_freeClosed]
  interpreted_with [GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_code,
    ForcingComponentMatches.point_semantics hM, ConstructionComponentCofinal.encodedCommon_semantics hM]

def component {m : Nat} (D I mul q objects maps root P : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound P.succ)) (componentPoint D.succ I.succ mul.succ q.succ objects.succ maps.succ root.succ 0)))

interpret_project_formula component {m} (D I mul q objects maps root P) ↔ Component
  closed_with [componentPoint_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, componentPoint_semantics hM]

def eqClass {m : Nat} (D I mul q objects maps P p C : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound C.succ)) (.conj (.mem (.bound 0) (.bound P.succ)) (ForcingComponentMatches.matching D.succ I.succ mul.succ q.succ objects.succ maps.succ p.succ 0))))

interpret_project_formula eqClass {m} (D I mul q objects maps P p C) ↔ Class
  closed_with [ForcingComponentMatches.matching_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, ForcingComponentMatches.matching_semantics hM]

def classes {m : Nat} (D I mul q objects maps P Q : Fin m) : Project.Formula 1 m :=
  (.forallE (.iff (.mem (.bound 0) (.bound Q.succ)) (.existsE (.conj (.mem (.bound 0) (.bound P.succ.succ)) (eqClass D.succ.succ I.succ.succ mul.succ.succ q.succ.succ objects.succ.succ maps.succ.succ P.succ.succ 0 1)))))

interpret_project_formula classes {m} (D I mul q objects maps P Q) ↔ Classes
  closed_with [eqClass_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff, eqClass_semantics hM]

def projection {m : Nat} (D I mul q objects maps P pr : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge pr.succ.succ 1 0)) (.conj (.mem (.bound 1) (.bound P.succ.succ)) (eqClass D.succ.succ I.succ.succ mul.succ.succ q.succ.succ objects.succ.succ maps.succ.succ P.succ.succ 1 0)))))

interpret_project_formula projection {m} (D I mul q objects maps P pr) ↔ Projection
  closed_with [ProjectSyntax.freeClosed, eqClass_freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge,
    eqClass_semantics hM]

def toGlued {m : Nat} (w X Q pr b : Fin m) : Project.Formula 1 m :=
  (.conj (ProjectSyntax.encode id (Source.SetLanguage.mapsTo b X Q)) (.forallE (.forallE (.iff (ProjectSyntax.encode id (Source.SetLanguage.edge b.succ.succ 1 0)) (.conj (.mem (.bound 1) (.bound X.succ.succ)) (.existsE (.conj (ProjectSyntax.encode id (PairSyntax.ordered 0 w.succ.succ.succ 2)) (ProjectSyntax.encode id (Source.SetLanguage.edge pr.succ.succ.succ 0 1)))))))))

interpret_project_formula toGlued {m} (w X Q pr b) ↔ ToGlued
  closed_with [ProjectSyntax.freeClosed]
  interpreted_with [Project.Formula.satisfies_iff_iff,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_code,
    KuratowskiZF.source_edge, ForcingSupportSize.mapsTo_semantics (M := M)]

theorem exists_component (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q objects maps root A : M.Carrier .set}
    (hA : ForcingComponentMatches.Carrier D I mul q objects maps A) :
    ∃ P, Component D I mul q objects maps root P := by
  let schema : Project.UnarySchema 7 := { body := componentPoint 1 2 3 4 5 6 7 0, freeClosed := componentPoint_freeClosed _ _ _ _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 7 := {
    bound := Fin.cases D (Fin.cases I (Fin.cases mul (Fin.cases q (Fin.cases objects (Fin.cases maps (fun _ => root)))))), free := fun _ => A }
  have he p : schema.denote env p ↔ ComponentPoint D I mul q objects maps root p := componentPoint_semantics hM (env.push p) 1 2 3 4 5 6 7 0
  obtain ⟨P,hP⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env A
  exact ⟨P,fun p => ⟨fun hp => (he p).mp ((hP p).mp hp).2,
    fun hp => (hP p).mpr ⟨(hA p).mpr hp.1,(he p).mpr hp⟩⟩⟩

theorem exists_class (hM : FirstOrder.Theory.Models M nativeZF)
    (D I mul q objects maps P p : M.Carrier .set) : ∃ C, Class D I mul q objects maps P p C := by
  let schema : Project.UnarySchema 7 := {
    body := ForcingComponentMatches.matching 1 2 3 4 5 6 7 0
    freeClosed := ForcingComponentMatches.matching_freeClosed _ _ _ _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 7 := {
    bound := Fin.cases D (Fin.cases I (Fin.cases mul (Fin.cases q (Fin.cases objects (Fin.cases maps (fun _ => p)))))), free := fun _ => P }
  have he r : schema.denote env r ↔ Matches D I mul q objects maps p r := ForcingComponentMatches.matching_semantics hM (env.push r) 1 2 3 4 5 6 7 0
  obtain ⟨C,hC⟩ := ZF.separation_exists_d (ModelTransfer.project_models_iff.mp hM) schema env P
  exact ⟨C,fun r => (hC r).trans (and_congr Iff.rfl (he r))⟩

theorem exists_quotient (hM : FirstOrder.Theory.Models M nativeZF)
    (D I mul q objects maps P : M.Carrier .set) :
    ∃ Q pr, MapsTo P Q pr ∧ Classes D I mul q objects maps P Q ∧ Projection D I mul q objects maps P pr := by
  let schema : Project.BinarySchema 7 := { body := eqClass 2 3 4 5 6 7 8 1 0, freeClosed := eqClass_freeClosed _ _ _ _ _ _ _ _ _ }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 7 := {
    bound := Fin.cases D (Fin.cases I (Fin.cases mul (Fin.cases q (Fin.cases objects (Fin.cases maps (fun _ => P)))))), free := fun _ => P }
  have he p C : schema.denote env p C ↔ Class D I mul q objects maps P p C := eqClass_semantics hM ((env.push p).push C) 2 3 4 5 6 7 8 1 0
  have ht : ∀ p, (Project.FirstOrderSemantics.reduct M).mem p P → ∃ C, schema.denote env p C := by
    intro p _
    obtain ⟨C,hC⟩ := exists_class hM D I mul q objects maps P p
    exact ⟨C,(he p C).mpr hC⟩
  have hu : ∀ p C E, schema.denote env p C → schema.denote env p E → C = E :=
    fun p C E hC hE => class_unique hM ((he p C).mp hC) ((he p E).mp hE)
  obtain ⟨Q,hQ⟩ := ZF.exists_functionalImage (ModelTransfer.project_models_iff.mp hM) schema env P ht hu
  obtain ⟨pr,hpr,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env ht (fun p _ C E hC hE => hu p C E hC hE)
    (fun p C hp hC => (hQ C).mpr ⟨p,hp,hC⟩)
  refine ⟨Q,pr,(ForcingSupportSize.native_mapsTo hM P Q pr).mpr hpr,?_,?_⟩
  · intro C
    exact (hQ C).trans ⟨fun ⟨p,hp,hC⟩ => ⟨p,hp,(he p C).mp hC⟩,
      fun ⟨p,hp,hC⟩ => ⟨p,hp,(he p C).mpr hC⟩⟩
  · exact fun p C => (hEdge p C).trans (and_congr Iff.rfl (he p C))

theorem point_mem {D I mul q objects maps root P w X x p : M.Carrier .set}
    (hP : Component D I mul q objects maps root P) (hw : EncodedCommon D I mul q root w)
    (hX : VertexFiber D mul objects maps w X) (hx : (Project.FirstOrderSemantics.reduct M).mem x X)
    (hp : PureKuratowski.Code M p w x) : (Project.FirstOrderSemantics.reduct M).mem p P := by
  have hCommon := hw
  obtain ⟨r,a,U,s,b,V,_,hwCode,_,hwV,_⟩ := hw
  exact (hP p).mpr ⟨⟨w,X,x,hp,⟨s,b,V,hwCode,hwV⟩,hX,hx⟩,w,x,hp,hCommon⟩

theorem exists_toGlued (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul q objects maps root P Q pr w X : M.Carrier .set}
    (hP : Component D I mul q objects maps root P) (hpr : MapsTo P Q pr)
    (hw : EncodedCommon D I mul q root w) (hX : VertexFiber D mul objects maps w X) :
    ∃ b, ToGlued w X Q pr b := by
  let schema : Project.BinarySchema 2 := {
    body := .existsE (.conj (ProjectSyntax.encode id (PairSyntax.ordered 0 3 2))
      (ProjectSyntax.encode id (Source.SetLanguage.edge 4 0 1)))
    freeClosed := by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,ProjectSyntax.freeClosed] }
  let env : SetTheory.Env (Project.FirstOrderSemantics.reduct M) 2 := { bound := Fin.cases w (fun _ => pr), free := fun _ => P }
  have he x C : schema.denote env x C ↔ ∃ p, PureKuratowski.Code M p w x ∧ PureKuratowski.PairMember M p C pr := by
    simp only [schema,env,Project.BinarySchema.denote,Project.Formula.satisfies_exists_iff,Project.Formula.satisfies_conj_iff,
      GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),KuratowskiZF.source_code,KuratowskiZF.source_edge]
    rfl
  have ht : ∀ x, (Project.FirstOrderSemantics.reduct M).mem x X → ∃ C, schema.denote env x C := by
    intro x hx
    obtain ⟨p,hp⟩ := KuratowskiZF.exists_code hM w x
    obtain ⟨C,hC,_⟩ := hpr.1.2 p (point_mem hP hw hX hx hp)
    exact ⟨C,(he x C).mpr ⟨p,hp,hC⟩⟩
  have hu : ∀ x C E, schema.denote env x C → schema.denote env x E → C = E := by
    intro x C E hC hE
    obtain ⟨p,hp,hC⟩ := (he x C).mp hC
    obtain ⟨r,hr,hE⟩ := (he x E).mp hE
    have e := KuratowskiZF.code_unique hM hp hr
    subst r
    exact ForcingConditionGraphs.function_unique hpr.1 hC hE
  obtain ⟨b,hb,hEdge⟩ := ZF.exists_setFunctionFromTo_of_denote (ModelTransfer.project_models_iff.mp hM)
    (KuratowskiZF.interpretation hM) schema env ht (fun x _ C E hC hE => hu x C E hC hE)
    (fun x C _ hC => by obtain ⟨p,_,hp⟩ := (he x C).mp hC; exact hpr.2 p C hp)
  exact ⟨b,(ForcingSupportSize.native_mapsTo hM X Q b).mpr hb,
    fun x C => (hEdge x C).trans (and_congr Iff.rfl (he x C))⟩

theorem toGlued_bijective (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e q diagrams objImage objects S mapImage maps root P Q pr w X b : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams) (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S) (hMaps : MapsTo S mapImage maps)
    (hSys : ForcingEligibleSystem.System D objects maps)
    (hP : Component D I mul q objects maps root P) (hpr : MapsTo P Q pr)
    (hQ : Classes D I mul q objects maps P Q) (hProjection : Projection D I mul q objects maps P pr)
    (hw : EncodedCommon D I mul q root w) (hX : VertexFiber D mul objects maps w X)
    (hb : ToGlued w X Q pr b) : Injection X Q b ∧
      ∀ C, (Project.FirstOrderSemantics.reduct M).mem C Q →
        ∃ x, (Project.FirstOrderSemantics.reduct M).mem x X ∧ PureKuratowski.PairMember M x C b := by
  have hL := ForcingComponentMatches.laws_of_system hM hm hJ hDiagrams hObj hS hMaps hSys (q := q)
  have hCoh := ForcingComponentFibers.coherent_of_system hM hm hJ hDiagrams hObj hS hMaps hSys (q := q)
  constructor
  · refine ⟨hb.1,?_⟩
    intro x y C hx hy
    obtain ⟨hx,p,hp,hpC⟩ := (hb.2 x C).mp hx
    obtain ⟨_,r,hr,hrC⟩ := (hb.2 y C).mp hy
    obtain ⟨_,hCp⟩ := (hProjection p C).mp hpC
    obtain ⟨hrP,hCr⟩ := (hProjection r C).mp hrC
    have hMatch := (class_eq_iff hM hL hP hrP hCp hCr).mp rfl
    obtain ⟨_,_,_,s,c,V,_,hwCode,_,hwV,_⟩ := hw
    exact (hL.2.2.2.1 w X x y p r ⟨s,c,V,hwCode,hwV⟩ hX hx hp hr).mp hMatch
  · intro C hCQ
    obtain ⟨p,hpP,hCp⟩ := (hQ C).mp hCQ
    obtain ⟨⟨v,Y,y,hp,hv,hY,hy⟩,v',y',hp',hRoot⟩ := (hP p).mp hpP
    obtain ⟨rfl,rfl⟩ := PureKuratowski.code_injective hp hp'
    obtain ⟨x,hx,hRelated⟩ := ForcingComponentMatches.related_onto_common hM hDiagrams hObj hCoh
      (common_between hM hm hJ hw hRoot) hX hY hy
    obtain ⟨r,hr⟩ := KuratowskiZF.exists_code hM w x
    have hrP := point_mem hP hw hX hx hr
    obtain ⟨E,hrE,_⟩ := hpr.1.2 r hrP
    have hEq : E = C := (class_eq_iff hM hL hP hpP ((hProjection r E).mp hrE).2 hCp).mpr
      ⟨w,X,x,v,Y,y,hr,hp,hX,hY,hRelated⟩
    subst E
    exact ⟨x,hx,(hb.2 x C).mpr ⟨hx,r,hr,hrE⟩⟩

theorem toGlued_arrow (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e q diagrams objImage objects S mapImage maps root P Q pr v w X Y n b f g x y C E : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams) (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S) (hMaps : MapsTo S mapImage maps)
    (hSys : ForcingEligibleSystem.System D objects maps)
    (hP : Component D I mul q objects maps root P) (hProjection : Projection D I mul q objects maps P pr)
    (hX : VertexFiber D mul objects maps v X) (hY : VertexFiber D mul objects maps w Y)
    (hArrow : EncodedArrow D I mul q v w n) (hb : ArrowMap maps v w X Y b)
    (hf : ToGlued v X Q pr f) (hg : ToGlued w Y Q pr g)
    (hyx : PureKuratowski.PairMember M y x b) (hxC : PureKuratowski.PairMember M x C f)
    (hyE : PureKuratowski.PairMember M y E g) : C = E := by
  have hL := ForcingComponentMatches.laws_of_system hM hm hJ hDiagrams hObj hS hMaps hSys (q := q)
  have hCoh := ForcingComponentFibers.coherent_of_system hM hm hJ hDiagrams hObj hS hMaps hSys (q := q)
  obtain ⟨_,p,hp,hpC⟩ := (hf.2 x C).mp hxC
  obtain ⟨hy,r,hr,hrE⟩ := (hg.2 y E).mp hyE
  have hid := ForcingComponentMatches.arrow_id hm (ForcingComponentMatches.arrow_target hArrow)
  obtain ⟨i,hi⟩ := hCoh.1 w w e Y Y hid hY hY
  have hiy := ((hCoh.2.1 w Y i hY hi) y y).mpr ⟨hy,rfl⟩
  have hRelated : Related D I mul q objects maps v X x w Y y :=
    ⟨w,Y,n,e,b,i,y,hArrow,hid,hY,hb,hi,hy,hyx,hiy⟩
  exact (class_eq_iff hM hL hP ((hProjection r E).mp hrE).1
    ((hProjection p C).mp hpC).2 ((hProjection r E).mp hrE).2).mpr
    ⟨v,X,x,w,Y,y,hp,hr,hX,hY,hRelated⟩

def AllFiberMaps (D I mul q objects maps root Q pr : M.Carrier .set) : Prop :=
  ∀ w X, EncodedCommon D I mul q root w → VertexFiber D mul objects maps w X →
    ∃ b, ToGlued w X Q pr b ∧ Injection X Q b ∧
      ∀ C, (Project.FirstOrderSemantics.reduct M).mem C Q →
        ∃ x, (Project.FirstOrderSemantics.reduct M).mem x X ∧ PureKuratowski.PairMember M x C b

def Commuting (D I mul q objects maps Q pr : M.Carrier .set) : Prop :=
  ∀ v w X Y n b f g x y C E,
    VertexFiber D mul objects maps v X → VertexFiber D mul objects maps w Y →
    EncodedArrow D I mul q v w n → ArrowMap maps v w X Y b →
    ToGlued v X Q pr f → ToGlued w Y Q pr g →
    PureKuratowski.PairMember M y x b → PureKuratowski.PairMember M x C f →
    PureKuratowski.PairMember M y E g → C = E

theorem gluing_laws (hM : FirstOrder.Theory.Models M nativeZF)
    {D I mul e q diagrams objImage objects S mapImage maps root P Q pr : M.Carrier .set}
    (hm : ForcingDiagramPoset.LeftCancelMonoid D mul e)
    (hJ : ConstructionProbeSharedIntersections.ConditionalJoins D mul)
    (hDiagrams : ForcingDiagramCarrier.Carrier D I diagrams) (hObj : MapsTo diagrams objImage objects)
    (hS : ForcingEligibleMapFamily.Arrows D mul diagrams S) (hMaps : MapsTo S mapImage maps)
    (hSys : ForcingEligibleSystem.System D objects maps)
    (hP : Component D I mul q objects maps root P) (hpr : MapsTo P Q pr)
    (hQ : Classes D I mul q objects maps P Q) (hProjection : Projection D I mul q objects maps P pr) :
    AllFiberMaps D I mul q objects maps root Q pr ∧ Commuting D I mul q objects maps Q pr := by
  constructor
  · intro w X hw hX
    obtain ⟨b,hb⟩ := exists_toGlued hM hP hpr hw hX
    exact ⟨b,hb,toGlued_bijective hM hm hJ hDiagrams hObj hS hMaps hSys hP hpr hQ hProjection hw hX hb⟩
  · intro v w X Y n b f g x y C E hX hY hArrow hb hf hg hyx hxC hyE
    exact toGlued_arrow hM hm hJ hDiagrams hObj hS hMaps hSys hP hProjection hX hY hArrow hb hf hg hyx hxC hyE

def allFiberMaps {m : Nat} (D I mul q objects maps root Q pr : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.imp (ConstructionComponentCofinal.encodedCommon D.succ.succ I.succ.succ mul.succ.succ q.succ.succ root.succ.succ 1) (.imp (ForcingComponentFibers.vertexFiber D.succ.succ mul.succ.succ objects.succ.succ maps.succ.succ 1 0) (.existsE (.conj (toGlued 2 1 Q.succ.succ.succ pr.succ.succ.succ 0) (.conj (ProjectSyntax.encode id (Source.SetLanguage.injection 0 1 Q.succ.succ.succ)) (.forallE (.imp (.mem (.bound 0) (.bound Q.succ.succ.succ.succ)) (.existsE (.conj (.mem (.bound 0) (.bound 3)) (ProjectSyntax.encode id (Source.SetLanguage.edge 2 0 1)))))))))))))

interpret_project_formula allFiberMaps {m} (D I mul q objects maps root Q pr) ↔ AllFiberMaps
  closed_with [ProjectSyntax.freeClosed, ConstructionComponentCofinal.encodedCommon_freeClosed,
    ForcingComponentFibers.vertexFiber_freeClosed, toGlued_freeClosed]
  interpreted_with [ConstructionComponentCofinal.encodedCommon_semantics hM,
    ForcingComponentFibers.vertexFiber_semantics hM, toGlued_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM),
    ForcingSupportSize.injection_semantics (M := M), KuratowskiZF.source_edge]

def commuting {m : Nat} (D I mul q objects maps Q pr : Fin m) : Project.Formula 1 m :=
  (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.forallE (.imp (ForcingComponentFibers.vertexFiber D.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ objects.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 11 9) (.imp (ForcingComponentFibers.vertexFiber D.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ objects.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ maps.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 10 8) (.imp (ConstructionComponentCofinal.encodedArrow D.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ I.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ mul.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ q.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 11 10 7) (.imp (ForcingComponentFibers.arrowMap maps.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 11 10 9 8 6) (.imp (toGlued 11 9 Q.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ pr.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 5) (.imp (toGlued 10 8 Q.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ pr.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ 4) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge 6 2 3)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge 5 3 1)) (.imp (ProjectSyntax.encode id (Source.SetLanguage.edge 4 2 0)) (Project.Formula.extensionalEq (.bound 1) (.bound 0)))))))))))))))))))))))

interpret_project_formula commuting {m} (D I mul q objects maps Q pr) ↔ Commuting
  closed_with [ProjectSyntax.freeClosed, ConstructionComponentCofinal.encodedArrow_freeClosed,
    ForcingComponentFibers.vertexFiber_freeClosed, ForcingComponentFibers.arrowMap_freeClosed, toGlued_freeClosed]
  interpreted_with [Project.Formula.satisfies_extensionalEq_iff_eq (ModelTransfer.extensionality hM),
    ConstructionComponentCofinal.encodedArrow_semantics hM, ForcingComponentFibers.vertexFiber_semantics hM,
    ForcingComponentFibers.arrowMap_semantics hM, toGlued_semantics hM,
    GodelDefRecursion.encode_semantics (ModelTransfer.extensionality hM), KuratowskiZF.source_edge]

end PPAC.Migration.ForcingComponentGluing
