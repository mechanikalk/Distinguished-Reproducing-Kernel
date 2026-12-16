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

#print axioms options
#print axioms Fixed
#print axioms consistent
#print axioms fullBits
#print axioms Bool.and_eq_true
#print axioms Bool.or_eq_true
#print axioms Bool.and_eq_true_iff
#print axioms Bool.or_eq_true_iff
#print axioms List.all_eq_true
#print axioms List.any_eq_true
#print axioms Nat.le_of_lt_succ
#print axioms List.getElem?_mem
end Concise.NativeConstructiveSelection
