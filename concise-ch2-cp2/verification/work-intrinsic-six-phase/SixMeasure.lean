import SixValues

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

theorem sixM6_value {hlf : F} (h2 : two * hlf = 𝟙) (x y : P3 F) :
    sixM6 z r s hlf (tk x y) = six * kk x y := by
  have hs : hlf† = hlf := self_conj_inv (by xring [two]) h2
  have e1 : E1 (tk x y) =
      cu x.1 * cu (y.1†) + (cu x.2.1 * cu (y.2.1†) + cu x.2.2 * cu (y.2.2†)) := node1 x y
  show E1 (tk x y) + (E1 (tk x y) + E1 (tk x y)) +
    (hlf * hlf† * (sixS01 z r s (tk x y) + (sixS02 z r s (tk x y) + sixS12 z r s (tk x y))) +
      hlf * hlf† * (hlf * hlf† * sixS012 z r s (tk x y))) = _
  rw [e1, sixevS01 unit mass cancel, sixevS02 unit mass cancel, sixevS12 unit mass cancel, sixevS012 unit mass cancel, hs, quarter h2, sixteenth h2]
  xring [kk, cu, hh, six, two, three, four, nine]

/-- The functional reproduces the kernel at every pair of projective points. -/
theorem sixLr_reproduces {hlf scale : F} (h2 : two * hlf = 𝟙) (h6 : six * scale = 𝟙) :
    Reproduces (sixLr z r s hlf scale) := by
  intro x y
  have hs : scale† = scale := self_conj_inv (by xring [six, two, three]) h6
  show scale * scale† * sixM6 z r s hlf (tk x y) + (scale * scale† * sixM6 z r s hlf (tk x y) + (scale * scale† * sixM6 z r s hlf (tk x y) +
    (scale * scale† * sixM6 z r s hlf (tk x y) + (scale * scale† * sixM6 z r s hlf (tk x y) +
      scale * scale† * sixM6 z r s hlf (tk x y))))) = kk x y
  rw [sixM6_value unit mass cancel h2, hs]
  have e : scale * scale * (six * kk x y) + (scale * scale * (six * kk x y) + (scale * scale * (six * kk x y) +
      (scale * scale * (six * kk x y) + (scale * scale * (six * kk x y) + scale * scale * (six * kk x y))))) =
      six * scale * (six * scale) * kk x y := by xring [six, two, three]
  rw [e, h6]; xring

#print axioms sixM6_value
#print axioms sixLr_reproduces
end Concise.ClaudeModel.SixPhase
