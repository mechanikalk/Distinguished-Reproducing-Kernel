import Drk.Papers.NoFreeParameters.Basic

/-!
# No Free Parameters: Dimension Forcing

This file records the arithmetic core of the paper's dimension-forcing step.
The admissibility-forced exterior absorption bridge supplies the carrier
`SingleChannelExteriorAbsorption`; Theorem 9.1 is the Lean proof that
`n - 1 = 1` forces `n = 2`.
-/

namespace Drk
namespace NoFreeParameters

/-- The arithmetic content used by the dimension-forcing theorem. -/
theorem nat_eq_two_of_sub_one_eq_one {n : Nat} (h : n - 1 = 1) : n = 2 := by
  omega

/-- Abstract output of the admissibility-forced exterior absorption theorem.

The paper's Theorem 8.6 supplies `complexDimension - 1 = 1` when exact
non-projective closure admissibility forces the selected exterior absorber to
exhaust the admissible boundary response space.
-/
structure SingleChannelExteriorAbsorption where
  complexDimension : Nat
  boundaryContactDegree_eq_one : complexDimension - 1 = 1

/-- Theorem 9.1: admissibility-forced exterior absorption forces
complex dimension `2`.
-/
theorem dimension_forcing
    (h : SingleChannelExteriorAbsorption) : h.complexDimension = 2 :=
  nat_eq_two_of_sub_one_eq_one h.boundaryContactDegree_eq_one

namespace SingleChannelExteriorAbsorption

/-- The packaged admissibility-forced exterior absorption output forces complex
dimension two. -/
theorem complexDimension_eq_two (h : SingleChannelExteriorAbsorption) :
    h.complexDimension = 2 :=
  dimension_forcing h

end SingleChannelExteriorAbsorption

end NoFreeParameters
end Drk
