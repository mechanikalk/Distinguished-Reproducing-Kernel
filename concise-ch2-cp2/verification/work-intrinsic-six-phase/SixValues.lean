import SixMoments
import SixNodes

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

variable (unit : z*z† = 𝟙) (mass : r*r† + (s*s† + s*s†) = two)
  (cancel : r*r† + s*s†*(z*z + z†*z†) = 𝟘)
include unit mass cancel

theorem sixevS01 (x y : P3 F) : sixS01 z r s (tk x y) =
    four * (cu x.1 * cu (y.1†) + (nine * (x.1 * x.1 * (y.1† * y.1†) * (x.2.1 * y.2.1†)) +
      (nine * (x.1 * y.1† * (x.2.1 * x.2.1 * (y.2.1† * y.2.1†))) +
        cu x.2.1 * cu (y.2.1†)))) := by
  refine Eq.trans ?_ (ph3 unit mass cancel _ _ _ _)
  exact avg_eq z r s (fun e => node2a x y e e† rfl)

theorem sixevS02 (x y : P3 F) : sixS02 z r s (tk x y) =
    four * (cu x.1 * cu (y.1†) + (nine * (x.1 * x.1 * (y.1† * y.1†) * (x.2.2 * y.2.2†)) +
      (nine * (x.1 * y.1† * (x.2.2 * x.2.2 * (y.2.2† * y.2.2†))) +
        cu x.2.2 * cu (y.2.2†)))) := by
  refine Eq.trans ?_ (ph3 unit mass cancel _ _ _ _)
  exact avg_eq z r s (fun e => node2b x y e e† rfl)

theorem sixevS12 (x y : P3 F) : sixS12 z r s (tk x y) =
    four * (cu x.2.1 * cu (y.2.1†) +
      (nine * (x.2.1 * x.2.1 * (y.2.1† * y.2.1†) * (x.2.2 * y.2.2†)) +
      (nine * (x.2.1 * y.2.1† * (x.2.2 * x.2.2 * (y.2.2† * y.2.2†))) +
        cu x.2.2 * cu (y.2.2†)))) := by
  refine Eq.trans ?_ (ph3 unit mass cancel _ _ _ _)
  exact avg_eq z r s (fun e => node2c x y e e† rfl)

theorem sixevS012 (x y : P3 F) : sixS012 z r s (tk x y) =
    four * (four * (cu x.1 * cu (y.1†) + (nine * (x.1 * x.1 * (y.1† * y.1†) * (x.2.1 * y.2.1†)) +
        (nine * (x.1 * y.1† * (x.2.1 * x.2.1 * (y.2.1† * y.2.1†))) + cu x.2.1 * cu (y.2.1†)))) +
      (nine * (four * (x.1 * x.1 * (y.1† * y.1†) + (four * (x.1 * y.1† * (x.2.1 * y.2.1†)) +
          x.2.1 * x.2.1 * (y.2.1† * y.2.1†))) * (x.2.2 * y.2.2†)) +
      (nine * (four * (x.1 * y.1† + x.2.1 * y.2.1†) * (x.2.2 * x.2.2 * (y.2.2† * y.2.2†))) +
        four * (cu x.2.2 * cu (y.2.2†))))) := by
  let A := fun e : F => x.1 + e† * x.2.1
  let B := fun e : F => y.1† + e * y.2.1†
  let u := x.2.2
  let v := y.2.2†
  let C := fun e => cu (A e) * cu (B e)
  let Q := fun e => A e * A e * (B e * B e)
  let R := fun e => A e * B e
  refine Eq.trans ?_ ((collect mass z C Q R (u*v) (u*u*(v*v)) (cu u*cu v)).trans ?_)
  · unfold sixS012 sample
    apply avg_eq
    intro e
    refine Eq.trans ?_ (ph3 unit mass cancel (A e) (B e) u v)
    exact avg_eq z r s (fun t => node3 x y e e† t t† rfl rfl)
  have p : avg z r s C = _ := ph3 unit mass cancel x.1 y.1† x.2.1 y.2.1†
  have q : avg z r s Q = _ := ph2 unit mass cancel x.1 y.1† x.2.1 y.2.1†
  have b : avg z r s R = _ := ph1 unit mass cancel x.1 y.1† x.2.1 y.2.1†
  rw [p,q,b]

#print axioms sixevS01
#print axioms sixevS02
#print axioms sixevS12
#print axioms sixevS012
end Concise.ClaudeModel.SixPhase
