import ReturnCubicLineQuarticBound

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 750000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base Concise.FieldModel.Rational

/-- Clearing denominators by x = d*s produces integral coefficients
    d²A, d³B and d⁴C. -/
theorem cu_scaled_equation (A B C s d : Rational.Q)
    (eq : s*s*s*s + A*(s*s) + B*s + C = Base.zero) :
    d*s*(d*s)*(d*s)*(d*s) + d*A*d*(d*s*(d*s)) + d*B*d*d*(d*s) + d*C*d*d*d = Base.zero := by
  calc
    _ = d*d*d*d*(s*s*s*s + A*(s*s) + B*s + C) := by bring_nf
    _ = Base.zero := by rw [eq,mul_zero]

/-- Enumerate rational candidates for the roots of a depressed monic
    quartic. The first component is the inclusive upper index. -/
def cu_candidates (A B C : Rational.Q) : Nat × (Nat → Rational.Q) :=
  let d := cu_nat (cu_common A B C)
  let m := cu_size (d*A*d) + cu_size (d*B*d*d) + cu_size (d*C*d*d*d)
  (m+m,fun i => Base.inv d * (cu_nat i + -cu_nat m))

theorem cu_candidates_cover (A B C s : Rational.Q)
    (eq : s*s*s*s + A*(s*s) + B*s + C = Base.zero) :
    ∃ i, i ≤ (cu_candidates A B C).1 ∧ (cu_candidates A B C).2 i = s := by
  let d := cu_nat (cu_common A B C)
  have hd : cu_int d := cu_int_nat _
  have nz : d ≠ Base.zero := cu_nat_nz (cu_common_pos A B C)
  obtain ⟨ha,hb,hc⟩ := cu_common_clear A B C
  obtain ⟨k,le,sign⟩ := cu_integral_bound (cu_int_mul ha hd)
    (cu_int_mul (cu_int_mul hb hd) hd) (cu_int_mul (cu_int_mul (cu_int_mul hc hd) hd) hd)
    (cu_scaled_equation A B C s d eq)
  obtain ⟨i,hi,e⟩ := cu_grid_cover le sign
  refine ⟨i,hi,?_⟩
  exact (congrArg (fun u => Base.inv d * u) e).trans
    (show Base.inv d * (d*s) = s by rw [← mulA,mulC (Base.inv d),mulI nz,one_mul])

#print axioms cu_scaled_equation
#print axioms cu_candidates
#print axioms cu_candidates_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
