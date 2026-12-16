import CycleForms

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.ClaudeModel.CycleForms
open Fld
variable {F : Type} [Fld F] {v : Pt F}

/-- Projection to the homogeneous axis and the line of a unit vector. -/
def projector (v : Pt F) (x : P3 F) : P3 F := (x.1, sm (h x.2 v) v)

def negative (x : P3 F) : P3 F := (-x.1, -x.2.1, -x.2.2)

theorem projector_idempotent (unit : h v v = 𝟙) (x : P3 F) :
    projector v (projector v x) = projector v x := by
  change (x.1, sm (h (sm (h x.2 v) v) v) v) = (x.1, sm (h x.2 v) v)
  rw [h_sm_left,unit,mul1]

theorem projector_self (v : Pt F) (x y : P3 F) :
    hh (projector v x) y = hh x (projector v y) := by
  dsimp only [hh,projector,h,sm]
  fring

theorem projector_self_minus (v : Pt F) (x y : P3 F) :
    hhMinus (projector v x) y = hhMinus x (projector v y) := by
  dsimp only [hhMinus,projector,h,sm]
  fring

theorem boost_square (unit : h v v = 𝟙) (x : P3 F) :
    boost v (boost v x) = projector v x := by
  change (h (sm x.1 v) v, sm (h x.2 v) v) = (x.1, sm (h x.2 v) v)
  rw [h_sm_left,unit,mul1]

theorem compact_square (unit : h v v = 𝟙) (x : P3 F) :
    compact v (compact v x) = negative (projector v x) := by
  change (-h (sm x.1 v) v, sm (-(h x.2 v)) v) = negative (projector v x)
  rw [h_sm_left,unit,mul1]
  dsimp only [sm,negative,projector]
  rw [neg_mul,neg_mul]

theorem boost_cube (unit : h v v = 𝟙) (x : P3 F) :
    boost v (boost v (boost v x)) = boost v x := by
  rw [boost_square unit (boost v x)]
  change (h x.2 v, sm (h (sm x.1 v) v) v) = (h x.2 v, sm x.1 v)
  rw [h_sm_left,unit,mul1]

theorem compact_cube (unit : h v v = 𝟙) (x : P3 F) :
    compact v (compact v (compact v x)) = negative (compact v x) := by
  rw [compact_square unit (compact v x)]
  apply congrArg negative
  change (-(h x.2 v), sm (h (sm x.1 v) v) v) = (-(h x.2 v), sm x.1 v)
  rw [h_sm_left,unit,mul1]

theorem compact_fourth (unit : h v v = 𝟙) (x : P3 F) :
    compact v (compact v (compact v (compact v x))) = projector v x := by
  rw [compact_cube unit (compact v x),compact_square unit]
  dsimp only [negative]
  rw [neg_neg,neg_neg,neg_neg]

#print axioms projector
#print axioms negative
#print axioms projector_idempotent
#print axioms projector_self
#print axioms projector_self_minus
#print axioms boost_square
#print axioms compact_square
#print axioms boost_cube
#print axioms compact_cube
#print axioms compact_fourth
end Concise.ClaudeModel.CycleForms
