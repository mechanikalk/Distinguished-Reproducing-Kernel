import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Thermodynamics: Exponential-Family Identities

Formal algebra and derivative-cancellation statements for Sections 2-3 of the
thermodynamics paper.
-/

namespace Drk
namespace Thermodynamics

/-- The algebraic expansion behind Theorem 3.1.

The integral calculation reduces to the stored expansion plus normalization of
the density mass.  This keeps the measure-theoretic part explicit while proving
the entropy identity as a reusable Lean theorem.
-/
structure ExponentialFamilyIdentityData where
  Z : ℝ -> ℝ
  U : ℝ -> ℝ
  H : ℝ -> ℝ
  mass : ℝ -> ℝ
  entropy_expand : ∀ β, H β = β * U β + Real.log (Z β) * mass β
  mass_eq_one : ∀ β, mass β = 1

namespace ExponentialFamilyIdentityData

variable (D : ExponentialFamilyIdentityData)

/-- Theorem 3.1: `H(β) = β U(β) + log Z(β)`. -/
theorem exponential_family_identity (β : ℝ) :
    D.H β = β * D.U β + Real.log (D.Z β) := by
  rw [D.entropy_expand β, D.mass_eq_one β, mul_one]

end ExponentialFamilyIdentityData

/-- Differentiable one-parameter family data for Theorem 3.3.

`log_partition_deriv` is Lemma 3.2, while `mean_energy_deriv` records the
differentiability of `U`.  The cancellation in `dH/dβ = β dU/dβ` is proved
below.
-/
structure DifferentialIdentityData where
  Z : ℝ -> ℝ
  U : ℝ -> ℝ
  H : ℝ -> ℝ
  Uderiv : ℝ -> ℝ
  entropy_identity : ∀ β, H β = β * U β + Real.log (Z β)
  log_partition_deriv :
    ∀ β, HasDerivAt (fun x => Real.log (Z x)) (-(U β)) β
  mean_energy_deriv : ∀ β, HasDerivAt U (Uderiv β) β

namespace DifferentialIdentityData

variable (D : DifferentialIdentityData)

/-- Lemma 3.2 as a named accessor from the differentiable data package. -/
theorem partition_differentiation (β : ℝ) :
    HasDerivAt (fun x => Real.log (D.Z x)) (-(D.U β)) β :=
  D.log_partition_deriv β

/-- The stored entropy identity, in the exact paper-facing shape. -/
theorem entropy_eq_beta_mul_U_add_logZ (β : ℝ) :
    D.H β = β * D.U β + Real.log (D.Z β) :=
  D.entropy_identity β

/-- Theorem 3.3: differentiating the entropy identity cancels the `U` terms. -/
theorem differential_identity_hasDerivAt (β : ℝ) :
    HasDerivAt D.H (β * D.Uderiv β) β := by
  have hraw :
      HasDerivAt
        (fun x => x * D.U x + Real.log (D.Z x))
        ((D.U β + β * D.Uderiv β) + (-(D.U β))) β := by
    simpa [one_mul] using
      ((hasDerivAt_id β).mul (D.mean_energy_deriv β)).add
        (D.log_partition_deriv β)
  have hclean :
      HasDerivAt
        (fun x => x * D.U x + Real.log (D.Z x))
        (β * D.Uderiv β) β := by
    simpa [add_assoc, add_comm, add_left_comm] using hraw
  exact hclean.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => D.entropy_identity x)

end DifferentialIdentityData

end Thermodynamics
end Drk
