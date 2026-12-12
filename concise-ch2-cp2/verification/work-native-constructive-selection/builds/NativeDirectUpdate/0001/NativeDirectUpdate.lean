import NativeIncidenceCalculus

/-! The seed disjunction of the original update reduces to false
for an empty seed list. Keep the same table and the same rule tests. -/
set_option genInjectivity false
namespace Concise.NativeDirectUpdate
open NativeIncidenceClaims

def step (b : Nat → Bool) (i : Nat) : Bool :=
  theory.any fun r => decide (r.2=i) && r.1.all b

def Fixed (b : Nat → Bool) : Prop := ∀ i, step b i=b i

#print axioms step
#print axioms Fixed

example (b : Nat → Bool) (i : Nat) : NativeGateUpdate.update theory [] b i=step b i := rfl

end Concise.NativeDirectUpdate
