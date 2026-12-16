import NativePositiveBits

/-! Every propositional formula here is a wire or a NAND of formulas.
The wire labels need no fixed bound. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.LocalBook

inductive Formula where
  | atom : Nat → Formula
  | nand : Formula → Formula → Formula

def Formula.eval (v : Nat → Bool) : Formula → Bool
  | .atom n => v n
  | .nand p q => !(p.eval v && q.eval v)

#print axioms Formula
#print axioms Formula.eval
end Concise.NativeIncidenceDiagram.LocalBook
