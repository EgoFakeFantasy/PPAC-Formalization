import PPAC.Migration.Internal.ProofTreeNodeBackward
import YesMetaZFC.Logic.FirstOrder.FormalSystem.Metatheory.ProofT.ZFC.AxiomEncode

/-! 原nativeZF的准确无Choice证书数据及完整schema；本模块的宿主数据对应不替代对象公理测试。 -/
namespace PPAC.Migration.Internal.NativeAxiomCertificateData
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder YesMetaZFC.SetTheory
open FirstOrder.FormalSystem.ProofT
attribute [local implicit_reducible] SetTheory.signature
open SetTheory.Definitional

inductive Certificate where
  | extensionality | emptySet | pairing | union | powerSet | infinity | foundation
  | separation {parameterCount : Nat} (schema : Project.UnarySchema parameterCount)
  | collection {parameterCount : Nat} (schema : Project.BinarySchema parameterCount)

def projectSentence : Certificate → Project.Sentence
  | .extensionality => Axioms.extensionality
  | .emptySet => Axioms.emptySet
  | .pairing => Axioms.pairing
  | .union => Axioms.union
  | .powerSet => Axioms.powerSet
  | .infinity => Axioms.infinity
  | .foundation => Axioms.foundation
  | .separation schema => Axioms.Schema.separation schema
  | .collection schema => Axioms.Schema.collection schema

def sentence (c : Certificate) : FirstOrder.Sentence ℒ := Project.fo_sentence (projectSentence c)

theorem complete {p : FirstOrder.Sentence ℒ} (hp : nativeZF p) : ∃ c : Certificate, sentence c = p := by
  obtain ⟨s,hs,hp⟩ := hp
  cases hs with
  | extensionality => exact ⟨.extensionality,hp.symm⟩
  | emptySet => exact ⟨.emptySet,hp.symm⟩
  | pairing => exact ⟨.pairing,hp.symm⟩
  | union => exact ⟨.union,hp.symm⟩
  | powerSet => exact ⟨.powerSet,hp.symm⟩
  | infinity => exact ⟨.infinity,hp.symm⟩
  | foundation => exact ⟨.foundation,hp.symm⟩
  | separation schema => exact ⟨.separation schema,hp.symm⟩
  | collection schema => exact ⟨.collection schema,hp.symm⟩

def narrow : ZFC.ZFCAxiomCertificate → Option Certificate
  | .extensionality => some .extensionality
  | .emptySet => some .emptySet
  | .pairing => some .pairing
  | .union => some .union
  | .powerSet => some .powerSet
  | .infinity => some .infinity
  | .foundation => some .foundation
  | .choice => none
  | .separation schema => some (.separation schema)
  | .collection schema => some (.collection schema)

def fixedFormula (kind : Fin 10) : FirstOrder.Sentence ℒ :=
  match kind.val with
  | 0 => sentence .extensionality
  | 1 => sentence .emptySet
  | 2 => sentence .pairing
  | 3 => sentence .union
  | 4 => sentence .powerSet
  | 5 => sentence .infinity
  | 6 => sentence .foundation
  | 7 => PP
  | 8 => ACwo
  | _ => notAC

def fixedTag (kind : Fin 10) : Nat := if kind.val < 7 then kind.val else kind.val+3

end PPAC.Migration.Internal.NativeAxiomCertificateData
