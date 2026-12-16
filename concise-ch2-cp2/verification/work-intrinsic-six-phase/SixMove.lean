import SixMeasure

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.ClaudeModel.SixPhase
open Fld RingFast
variable {F : Type} [Fld F] {z r s : F}

open Design

def average (z r s : F) : (Pt F → F) → F :=
  transport (sixLr z r s (Fld.inv two) (Fld.inv six)) (fun v => normalize (rotate v))
    (fun v => cu (rotate v).1)

theorem positive (z r s : F) : Design.Positive (average z r s) :=
  transported (sixLr_pos _ _ _ _ _) _ _

variable (unit : z*z† = 𝟙) (mass : r*r† + (s*s† + s*s†) = two)
  (cancel : r*r† + s*s†*(z*z + z†*z†) = 𝟘)
include unit mass cancel

theorem reproduce (x y : P3 F) :
    average z r s (fun w => kk x (up w) * kk (up w) y) = kk x y := by
  have p := sixLr_reproduces unit mass cancel (mulI two_ne) (mulI six_ne) (rotate x) (rotate y)
  refine Eq.trans ?_ (p.trans (rotate_kk x y))
  unfold average transport
  apply SixPhase.nodes unit
  intro v nz
  apply Eq.trans (normalized_value x (rotate v) y (moved v nz))
  rw [move_to_right x v,move_to_right v y]

theorem table : Design.AverageLaw Concise.FieldModel.compactPoint (average z r s) :=
  (Design.chart_iff (positive z r s)).mpr
    (fun x y => reproduce unit mass cancel (up x) (up y))

#print axioms average
#print axioms positive
#print axioms reproduce
#print axioms table
end Concise.ClaudeModel.SixPhase
