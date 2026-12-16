import ReturnCubicLineData


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]
/-- The first two elementary symmetric functions of a cubic element. -/
def cu_root_trace (x : F × F × F) : F := (Base.one+Base.one+Base.one)*x.1

def cu_root_second (x : F × F × F) : F := (Base.one+Base.one+Base.one)*(cu_adj x).1

theorem cu_root_trace_square (y : F × F × F) :
    cu_root_trace (cu_mul y y) =
      cu_root_trace y * cu_root_trace y + -(cu_root_second y + cu_root_second y) := by
  dsimp only [cu_root_trace, cu_root_second, cu_mul, cu_adj]
  bring_nf

theorem cu_root_second_square (y : F × F × F) :
    cu_root_second (cu_mul y y) =
      cu_root_second y * cu_root_second y +
        -(cu_root_trace y * cu_norm y + cu_root_trace y * cu_norm y) := by
  dsimp only [cu_root_trace, cu_root_second, cu_norm, cu_mul, cu_adj]
  bring_nf

/-- If x = y² and s = tr(y), then (s² − tr(x))/2 is the second
    elementary symmetric function of y. -/
def cu_root_t (x : F × F × F) (s : F) : F :=
  Quadratic.half (s*s + -cu_root_trace x)

theorem cu_root_t_sq (y : F × F × F) :
    cu_root_t (cu_mul y y) (cu_root_trace y) = cu_root_second y := by
  unfold cu_root_t
  rw [cu_root_trace_square]
  exact Eq.trans (by bring_nf [Quadratic.half]) (Quadratic.half_double _)

/-- The right-hand side and the factor multiplying y in its characteristic
    equation involve only x = y² and the trace and norm of y. -/
def cu_root_num (x : F × F × F) (n s : F) : F × F × F :=
  cu_plus (cu_mul (cu_scalar s) x) (cu_scalar n)

def cu_root_den (x : F × F × F) (s : F) : F × F × F :=
  cu_plus x (cu_scalar (cu_root_t x s))

theorem cu_root_characteristic (y : F × F × F) :
    cu_root_num (cu_mul y y) (cu_norm y) (cu_root_trace y) =
      cu_mul y (cu_root_den (cu_mul y y) (cu_root_trace y)) := by
  unfold cu_root_den
  rw [cu_root_t_sq]
  apply Prod.ext
  · dsimp only [cu_root_num, cu_root_trace, cu_root_second, cu_scalar, cu_plus, cu_norm, cu_mul, cu_adj]
    bring_nf
  apply Prod.ext
  · dsimp only [cu_root_num, cu_root_trace, cu_root_second, cu_scalar, cu_plus, cu_norm, cu_mul, cu_adj]
    bring_nf
  dsimp only [cu_root_num, cu_root_trace, cu_root_second, cu_scalar, cu_plus, cu_norm, cu_mul, cu_adj]
  bring_nf

def cu_root_a (u : F) : F := -(u+u)

def cu_root_b (n : F) : F := -((Base.one+Base.one)*(Base.one+Base.one)*(Base.one+Base.one)*n)

def cu_root_c (u v : F) : F := u*u + -((Base.one+Base.one)*(Base.one+Base.one)*v)

/-- Eliminate the second coefficient to get a monic rational quartic. -/
theorem cu_root_polynomial (u v s t n : F) (hu : u = s*s + -(t+t))
    (hv : v = t*t + -(s*n + s*n)) :
    s*s*s*s + cu_root_a u * (s*s) + cu_root_b n * s + cu_root_c u v = Base.zero := by
  rw [hu,hv]
  bring_nf [cu_root_a,cu_root_b,cu_root_c]

theorem cu_root_quartic (y : F × F × F) :
    let x := cu_mul y y
    let s := cu_root_trace y
    let u := cu_root_trace x
    let v := cu_root_second x
    s*s*s*s + cu_root_a u * (s*s) + cu_root_b (cu_norm y) * s + cu_root_c u v = Base.zero :=
  cu_root_polynomial _ _ _ _ _ (cu_root_trace_square y) (cu_root_second_square y)

#print axioms cu_root_trace
#print axioms cu_root_second
#print axioms cu_root_trace_square
#print axioms cu_root_second_square
#print axioms cu_root_t
#print axioms cu_root_t_sq
#print axioms cu_root_num
#print axioms cu_root_den
#print axioms cu_root_characteristic
#print axioms cu_root_a
#print axioms cu_root_b
#print axioms cu_root_c
#print axioms cu_root_polynomial
#print axioms cu_root_quartic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
