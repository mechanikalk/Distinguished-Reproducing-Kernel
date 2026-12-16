import SixSum

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

/-- Opposite phases remove odd terms. Conjugate phases then remove the
    two remaining nonconstant powers with one shared cancellation. -/
theorem combine_pairs (unit : z*z† = 𝟙)
    (mass : r*r† + (s*s† + s*s†) = two)
    (cancel : r*r† + s*s†*(z*z + z†*z†) = 𝟘)
    (f : F → F) (C P Q : F)
    (pair : ∀ t : F, t*t† = 𝟙 →
      f t + f (-t) = two * (C + (t†*t† * P + t*t * Q))) :
    avg z r s f = four * C := by
  have one : (𝟙 : F)*𝟙† = 𝟙 := by xring
  have rev : z†*z†† = 𝟙 := by rw [cjJ,mulC,unit]
  unfold avg
  rw [pair _ one,pair _ unit,pair _ rev]
  refine Eq.trans (b:=two * ((r*r† + (s*s† + s*s†)) * C +
    (r*r† + s*s†*(z*z + z†*z†)) * (P + Q))) ?_ ?_
  · xring
  rw [mass,cancel]
  xring [four]

/-- The linear moment has only its constant term after pairing opposites. -/
theorem ph1 (unit : z*z† = 𝟙) (mass : r*r† + (s*s† + s*s†) = two)
    (cancel : r*r† + s*s†*(z*z + z†*z†) = 𝟘) (A B u v : F) :
    avg z r s (fun e => (A + e† * u)*(B + e * v)) =
      four * (A * B + u * v) := by
  refine combine_pairs unit mass cancel _ _ 𝟘 𝟘 ?_
  intro t h
  refine Eq.trans (b:=two * (A * B + (t*t†) * (u*v))) ?_ ?_
  · xring [two]
  rw [h]
  xring

theorem ph2 (unit : z*z† = 𝟙) (mass : r*r† + (s*s† + s*s†) = two)
    (cancel : r*r† + s*s†*(z*z + z†*z†) = 𝟘) (A B u v : F) :
    avg z r s (fun e => (A + e† * u)*(A + e† * u)*((B + e * v)*(B + e * v))) =
      four * (A * A * (B * B) + (four * (A * B * (u * v)) + u * u * (v * v))) := by
  refine combine_pairs unit mass cancel _ _ (B*B*(u*u)) (A*A*(v*v)) ?_
  intro t h
  refine Eq.trans (b:=two * ((A*A*(B*B) + (four * (A*B*(u*v)) * (t*t†) +
    u*u*(v*v) * ((t*t†)*(t*t†)))) + (t†*t† * (B*B*(u*u)) + t*t * (A*A*(v*v))))) ?_ ?_
  · xring [four,two]
  rw [h]
  xring

/-- Only differences of exponents 0 and ±2 survive the opposite pairs.
    The vanishing second moment eliminates the latter in the six-point sum. -/
theorem ph3 (unit : z*z† = 𝟙) (mass : r*r† + (s*s† + s*s†) = two)
    (cancel : r*r† + s*s†*(z*z + z†*z†) = 𝟘) (A B u v : F) :
    avg z r s (fun e => cu (A + e† * u) * cu (B + e * v)) =
      four * (cu A * cu B + (nine * (A * A * (B * B) * (u * v)) +
        (nine * (A * B * (u * u * (v * v))) + cu u * cu v))) := by
  refine combine_pairs unit mass cancel _ _
    (three * (A*cu B*(u*u) + B*B*(cu u*v)))
    (three * (cu A*B*(v*v) + A*A*(u*cu v))) ?_
  intro t h
  refine Eq.trans (b:=two * ((cu A * cu B + (nine * (A*A*(B*B)*(u*v)) * (t*t†) +
    (nine * (A*B*(u*u*(v*v))) * ((t*t†)*(t*t†)) + cu u * cu v * cu (t*t†)))) +
    (t†*t† * (three * (A*cu B*(u*u) + B*B*(cu u*v) * (t*t†))) +
      t*t * (three * (cu A*B*(v*v) + A*A*(u*cu v) * (t*t†)))))) ?_ ?_
  · xring [cu,two,three,nine]
  rw [h]
  xring [cu]

#print axioms combine_pairs
#print axioms ph1
#print axioms ph2
#print axioms ph3
end Concise.ClaudeModel.SixPhase
