import NativeUniquePairCore
set_option maxRecDepth 100000
namespace Concise.NativeUniquePairScopeChecks
open NativeGeometryCore NativeUniquePairCore

def independentZeroProblem : Problem :=
  ⟨[0, 1, 2], 3, 4, [], [], [(.var 3, .zero), (.var 4, .zero)]⟩

def zeroCertificate : Certificate :=
  ⟨.zero, .zero, [[], []], [.one, .zero], [.zero, .one]⟩

example : check zeroCertificate independentZeroProblem = true := by decide
example : check zeroCertificate { independentZeroProblem with parameters := [3] } = false := by decide
example : check { zeroCertificate with leftWitness := .var 3 } independentZeroProblem = false := by decide
example : check { zeroCertificate with rightWitness := .var 4 } independentZeroProblem = false := by decide
example : check zeroCertificate { independentZeroProblem with guards := [.var 3] } = false := by decide
example : check zeroCertificate { independentZeroProblem with premises := [(.var 4, .zero)] } = false := by decide
example : check { zeroCertificate with existence := [[]] } independentZeroProblem = false := by decide
example : check { zeroCertificate with existence := [[], [], []] } independentZeroProblem = false := by decide
end Concise.NativeUniquePairScopeChecks
