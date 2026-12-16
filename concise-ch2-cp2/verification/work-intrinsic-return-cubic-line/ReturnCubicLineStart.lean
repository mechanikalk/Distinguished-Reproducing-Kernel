import ReturnCubicLineBound
import ReturnCubicLineQuartic
import ReturnCubicLineRoot
import ReturnCubicLineTower


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

/-- The first stage has honest equality on three rational coordinates.
    The square decision includes a witness whenever the test succeeds. -/
def cu_floor : Floor :=
  letI := cu_base rationalTotal cb_rational
  ⟨⟨Rational.Q × Rational.Q × Rational.Q,
    cu_base rationalTotal cb_rational,
    ⟨cu_root_find cb_rational cu_candidates cu_candidates_cover⟩,
    Rational.listing.prod (Rational.listing.prod Rational.listing)⟩,
    cu_total rationalTotal cb_rational,
    cu_bounded rationalTotal cb_rational rationalBounded⟩

theorem cu_generator {F : Type} [Base F] :
    let t := ((Base.zero,Base.one,Base.zero) : F × F × F)
    cu_mul (cu_mul t t) t = cu_plus (cu_scalar Base.one) (cu_scalar Base.one) := by
  intro t
  unfold t
  apply cu_ext <;> bring_nf [cu_mul,cu_scalar,cu_plus]

theorem cu_seed : ∃ t : cu_floor.L.F, t*t*t = Base.one + Base.one :=
  ⟨((Base.zero,Base.one,Base.zero) : Rational.Q × Rational.Q × Rational.Q),
    cu_generator (F:=Rational.Q)⟩

/-- The union retains the generator and closes the ordered line under
    square roots of each nonnegative element, with no field parameter. -/
theorem cu_unconditional :
    let T := cu_series cu_floor
    (∃ t, T.mul (T.mul t t) t = T.add T.one T.one) ∧
    ∀ x, (∃ y, T.mul y y = x) ∨ (∃ y, T.mul y y = T.neg x) :=
  ⟨cu_cube_into cu_floor cu_seed,cu_signs cu_floor⟩

#print axioms cu_floor
#print axioms cu_generator
#print axioms cu_seed
#print axioms cu_unconditional
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
