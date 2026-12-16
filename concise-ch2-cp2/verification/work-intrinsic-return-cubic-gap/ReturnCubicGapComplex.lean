import ReturnCubicGapBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- A cube in the ground line already has a root on that line. For a
    nonreal root a + ib the imaginary equation gives 3a² = b², so the
    ground root is -2a. No order or choice of a phase is needed. -/
theorem cb_complex_descent {F : Type} [Fld F] (x : Cplx F) (t : F)
    (eq : Cplx.times (Cplx.times x x) x = Cplx.ofReal t) : ∃ y : F, y*y*y = t := by
  obtain ⟨a,b⟩ := x
  have re : (a*a + -(b*b))*a + -((a*b+b*a)*b) = t := congrArg Cplx.re eq
  have im : (a*a + -(b*b))*b + (a*b+b*a)*a = 𝟘 := congrArg Cplx.im eq
  rcases Fld.dec b 𝟘 with z|nz
  · subst b
    exact ⟨a,Eq.trans (by fring) re⟩
  have factor : (a*a + a*a + a*a + -(b*b))*b = 𝟘 := Eq.trans (by fring) im
  have vanish := congrArg (fun v : F => v * Fld.inv b) factor
  change (a*a + a*a + a*a + -(b*b))*b * Fld.inv b = 𝟘 * Fld.inv b at vanish
  rw [mulA _ b, mulI nz, mul1, zero_mul] at vanish
  refine ⟨-(a+a), ?_⟩
  calc
    _ = (a*a + -(b*b))*a + -((a*b+b*a)*b) +
        (-(a+a+a))*(a*a + a*a + a*a + -(b*b)) := by fring
    _ = t := by rw [vanish, mul_zero, add0, re]

/-- The square-root tower's obstruction persists on its complex plane. -/
theorem cb_complex (miss : ∀ x : Euclid.Line, x*x*x ≠ Fld.one + Fld.one)
    (x : Euclid.Complex) : x*x*x ≠ Fld.one + Fld.one := by
  intro h
  have e : Cplx.times (Cplx.times x x) x = Cplx.ofReal (𝟙 + 𝟙) := by
    apply Eq.trans h
    exact Cplx.ext rfl (add0 𝟘)
  obtain ⟨y,hy⟩ := cb_complex_descent x _ e
  exact miss y hy

#print axioms cb_complex_descent
#print axioms cb_complex
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
