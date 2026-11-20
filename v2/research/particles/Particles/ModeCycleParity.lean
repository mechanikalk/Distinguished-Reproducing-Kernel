import Particles.PhaseMatterObstruction

/-! The actual full-mode successor squared detects the existing section parity.
This constrains equivariant observable realizations, including maps obtained
by composing with a quotient of the original Matter carrier. -/
noncomputable section
set_option autoImplicit false
namespace Particles.ModeCycleParity
open Particles.UnitaryTools Particles.MatterRepresentation
open Particles.PhaseMatterObstruction Particles.FullModeCycle

variable (Index : Type*)

/-- Equivariance of the actual successor keeps the same generated comparison
witness for two successive steps at the starting mode. -/
theorem successor_twice_eq_generated_square (m : ModeOrbit.Orbit Index) :
    ModeOrbit.successor Index (ModeOrbit.successor Index m) =
      ModeOrbit.act Index ((generatedComparison Index m)^2) m := by
  rw [successor_eq_generated_action Index m, ModeOrbit.successor_equivariant]
  rw [successor_eq_generated_action Index m, ← ModeOrbit.act_mul, pow_two]

/-- The comparison witness squared has the forced minus-identity frame part. -/
theorem generated_square_frame (m : ModeOrbit.Orbit Index) :
    ((generatedComparison Index m)^2).val.2.val = (-1 : Matrix FrameIndex FrameIndex ℂ) := by
  rw [pow_two]
  change (generatedComparison Index m).val.2.val * (generatedComparison Index m).val.2.val = _
  rw [generatedComparison_frame]
  exact return_square Index (state Index m)

/-- The inverse square has the same frame action; no inverse-phase convention is hidden. -/
theorem generated_square_inverse_frame (m : ModeOrbit.Orbit Index) :
    (((generatedComparison Index m)^2)⁻¹).val.2.val = (-1 : Matrix FrameIndex FrameIndex ℂ) := by
  change (((generatedComparison Index m)^2).val.2.val).conjTranspose = _
  rw [generated_square_frame]
  simp

/-- The parity operator is already the existing section transport by minus identity. -/
def parity : Matter →ₗ[ℂ] Matter where
  toFun := Drk.FPL.GlobalReturnSuccessor.sectionTransport true (-1)
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' z f := by apply Subtype.ext; rfl

def parityCircle : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

def parityFrame : U FrameIndex := scalar FrameIndex parityCircle

theorem parityFrame_matrix : parityFrame.val = (-1 : Matrix FrameIndex FrameIndex ℂ) := by
  simp [parityFrame, parityCircle, scalar]

theorem parity_transport (f : Matter) : parity f = transport parityFrame f := by
  change Drk.FPL.GlobalReturnSuccessor.sectionTransport true (-1) f =
    Drk.FPL.GlobalReturnSuccessor.sectionTransport true parityFrame.val f
  rw [parityFrame_matrix]

private theorem comparison_matrix (p : DeterminantComparison.Group) (f : Matter) :
    comparisonRepresentation p f =
      Drk.FPL.GlobalReturnSuccessor.sectionTransport true p.val.2.val f := rfl

theorem generated_square_matter (m : ModeOrbit.Orbit Index) (f : Matter) :
    comparisonRepresentation ((generatedComparison Index m)^2) f = parity f := by
  rw [comparison_matrix, generated_square_frame]
  rfl

theorem generated_square_inverse_matter (m : ModeOrbit.Orbit Index) (f : Matter) :
    comparisonRepresentation (((generatedComparison Index m)^2)⁻¹) f = parity f := by
  rw [comparison_matrix, generated_square_inverse_frame]
  rfl

/-- Every comparison-equivariant observable realization sees the actual
successor square as the original section parity. -/
theorem equivariant_map_successor_twice
    (L : Matter →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) f,
      L (comparisonRepresentation p f) = ModeMatrixCoefficients.functionAction Index p (L f))
    (f : Matter) (m : ModeOrbit.Orbit Index) :
    L f (ModeOrbit.successor Index (ModeOrbit.successor Index m)) = L (parity f) m := by
  rw [successor_twice_eq_generated_square]
  have h := congrFun (he (((generatedComparison Index m)^2)⁻¹) f) m
  rw [generated_square_inverse_matter] at h
  change L (parity f) m = L f (ModeOrbit.act Index ((((generatedComparison Index m)^2)⁻¹)⁻¹) m) at h
  rw [inv_inv] at h
  exact h.symm

/-- In particular, a source parity eigenvector has the same eigenvalue for the
actual observable successor square, independent of carrier placement. -/
theorem parity_eigenvector_successor_twice
    (L : Matter →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) f,
      L (comparisonRepresentation p f) = ModeMatrixCoefficients.functionAction Index p (L f))
    (f : Matter) (epsilon : ℂ) (hf : parity f = epsilon • f)
    (m : ModeOrbit.Orbit Index) :
    L f (ModeOrbit.successor Index (ModeOrbit.successor Index m)) = epsilon * L f m := by
  rw [equivariant_map_successor_twice Index L he f m, hf, map_smul]
  rfl

/-- A uniform successor character is incompatible with a source parity
that differs from its square, unless that source vector is killed. -/
theorem incompatible_phase_kills_vector
    (L : Matter →ₗ[ℂ] (ModeOrbit.Orbit Index → ℂ))
    (he : ∀ (p : DeterminantComparison.Group) f,
      L (comparisonRepresentation p f) = ModeMatrixCoefficients.functionAction Index p (L f))
    (z : ℂ) (hp : ∀ f m, L f (ModeOrbit.successor Index m) = z * L f m)
    (f : Matter) (epsilon : ℂ) (hf : parity f = epsilon • f) (hne : epsilon ≠ z^2) :
    L f = 0 := by
  funext m
  have h := parity_eigenvector_successor_twice Index L he f epsilon hf m
  rw [hp, hp] at h
  have hzero : (epsilon - z^2) * L f m = 0 := by
    rw [sub_mul, pow_two]
    rw [← h, mul_assoc, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

end Particles.ModeCycleParity
