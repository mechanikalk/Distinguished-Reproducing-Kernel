import NativeIncidenceCalculus

/-! A pointwise proof using the actual update. No search through
assignments or extensional equality of functions is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Concise.NativeConstructiveSelection
open NativeGateUpdate NativeIncidenceClaims NativeJointConsistency

def Fixed (b : Nat → Bool) : Prop := ∀ i, update theory [] b i=b i

theorem options (b : Nat → Bool) :
    update theory [] b nonempty = ((b movedUnit && true) || ((b unit && true) || false)) := rfl

#print axioms theory
#print axioms markRules
#print axioms update
#print axioms List.all
#print axioms List.any
#print axioms List.append
#print axioms List.instDecidableMem
#print axioms NativeClosureProof.Table
#print axioms List.getD
#print axioms List.getElem?
#print axioms Nat.decEq
#print axioms Nat.beq
#print axioms Bool.or
#print axioms Bool.and
#print update
#print axioms pattern
end Concise.NativeConstructiveSelection
