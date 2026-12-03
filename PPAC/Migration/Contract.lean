import PPAC.Migration.Translation
import YesMetaZFC.SetTheory.Axioms.ZF
import YesMetaZFC.SetTheory.Definitional.Project.Derivation
import YesMetaZFC.Logic.FirstOrder.Derivation.Propositional

/-! 目标理论公理接入只检查原核连线，不证明其一致，也不证明 ZF 可推出 PP。 -/
namespace PPAC.Migration
open YesMetaZFC YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open YesMetaZFC.SetTheory

def PP : FirstOrder.Sentence ℒ := Translation.sentence Source.SetLanguage.PP
def ACwo : FirstOrder.Sentence ℒ := Translation.sentence Source.SetLanguage.ACwo
/-- 源否定是蕴含假式；保留其精确翻译。 -/
def notAC : FirstOrder.Sentence ℒ := Translation.sentence Source.SetLanguage.AC.neg

/-- 原生 ZF 的纯成员语言像；全 Collection，不加入 Choice。 -/
def nativeZF : FirstOrder.Theory ℒ :=
  Definitional.Project.fo_theory SetTheory.ZF

def Consistent (T : FirstOrder.Theory ℒ) : Prop :=
  FirstOrder.Derives.Consistent T ([] : FirstOrder.Context ℒ [])
end PPAC.Migration
