from pathlib import Path
D=Path(__file__).resolve().parent;R=D.parents[2]
old=(R/'Joint/NativeJointScalarReflectionSemantics.lean').read_text()
s=old[old.index('def valuation '):old.index('theorem inferTyped_sound')]
a=s.index('theorem guardTerm_sound');b=s.index('theorem selected_sound',a);s=s[:a]+s[b:]
s=s.replace('(I : ComplexInterpretation ops)', '(ops : ScalarOps Scalar)').replace('valuation I','valuation ops').replace('atomIndex_sound I','atomIndex_sound ops').replace('reifyAux_sound I','reifyAux_sound ops').replace('reify_sound I','reify_sound ops')
s=s.replace('I.readout ','').replace('Nat → ℂ','Nat → Scalar').replace('| [], _ => 0','| [], _ => ops.zero').replace('NativeGeometrySemantics.evalTerm','scalarEval ops')
s=s.replace('exact I.map_zero.symm','rfl').replace('exact I.map_one.symm','rfl')
s=s.replace('change -scalarEval ops _ b = (ops.neg _)','change ops.neg (scalarEval ops _ b) = ops.neg _')
s=s.replace('change scalarEval ops _ b + scalarEval ops _ c = (ops.add _ _)','change ops.add (scalarEval ops _ b) (scalarEval ops _ c) = ops.add _ _')
s=s.replace('change scalarEval ops _ b * scalarEval ops _ c = (ops.mul _ _)','change ops.mul (scalarEval ops _ b) (scalarEval ops _ c) = ops.mul _ _')
s=s.replace('change (scalarEval ops _ b)⁻¹ = (ops.inv _)','change ops.inv (scalarEval ops _ b) = ops.inv _')
s=s.replace('change star (scalarEval ops _ b) = (ops.star _)','change ops.star (scalarEval ops _ b) = ops.star _')
for field in ['neg','add','mul','inv','star']:s=s.replace(', I.map_'+field,'')
s=s.replace('exact congrArg hp','exact hp')
header='''import NativeJointScalarReflectionCore
import NativeScalarEqualityMeaning

/-! Mathlib-free reification and a soundness boundary for the existing scalar
reflection rule on polynomial-safe equality certificates. The full guarded
inverse rule is deliberately not claimed sound in this constructed ring. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeScalarReflectionMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeJointScalarReflectionCore
universe u
variable {Scalar Index : Type u} {ops : ScalarOps Scalar}

def scalarEval (ops : ScalarOps Scalar) (ρ : Nat → Scalar) : NativeGeometryCore.Term → Scalar
  | .var i => ρ i
  | .zero => ops.zero
  | .one => ops.one
  | .neg a => ops.neg (scalarEval ops ρ a)
  | .add a b => ops.add (scalarEval ops ρ a) (scalarEval ops ρ b)
  | .mul a b => ops.mul (scalarEval ops ρ a) (scalarEval ops ρ b)
  | .inv a => ops.inv (scalarEval ops ρ a)
  | .conj a => ops.star (scalarEval ops ρ a)

'''
(D/'NativeScalarReflectionMeaning.lean').write_text(header+s+'\nend Concise.NativeScalarReflectionMeaning\n')
