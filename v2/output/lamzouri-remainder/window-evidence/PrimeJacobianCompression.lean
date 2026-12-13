import PrimeOrientedTriple
import Mathlib.Tactic.Module

/-!
# Projection and pullback on the two elliptic factors

The geometric input is explicit. The two pushforwards q₀, q₁ transform
by the chord rotation, and their pairings with the pullbacks i₀, i₁ are
the entries of the matrix ((2,−1),(−1,2)). The results below use just
these identities on additive groups. They apply even in the presence
of a third factor on which the pushforwards vanish.
-/

namespace CompactDualSpectrum

/-- Pushforward, pullback and rotation identities for two elliptic projections. -/
structure JacobianPairing (J E : Type*) [AddCommGroup J] [AddCommGroup E] where
  q₀ : J →+ E
  q₁ : J →+ E
  i₀ : E →+ J
  i₁ : E →+ J
  R : J →+ J
  rot₀ (z : J) : q₀ (R z) = q₁ z
  rot₁ (z : J) : q₁ (R z) = -q₀ z - q₁ z
  g₀₀ (x : E) : q₀ (i₀ x) = (2 : ℤ) • x
  g₀₁ (x : E) : q₀ (i₁ x) = -x
  g₁₀ (x : E) : q₁ (i₀ x) = -x
  g₁₁ (x : E) : q₁ (i₁ x) = (2 : ℤ) • x

namespace JacobianPairing

variable {J E : Type*} [AddCommGroup J] [AddCommGroup E] (H : JacobianPairing J E)

def project (a b : ℤ) : J →+ E := a • H.q₀ + b • H.q₁

def lift (c d : ℤ) : E →+ J := c • H.i₀ + d • H.i₁

def weight (a b : ℤ) : ℤ := a^2 - a*b + b^2

theorem rotated_pair (z : J) :
    (H.q₀ (H.R z), H.q₁ (H.R z)) = chordCycle (H.q₀ z, H.q₁ z) :=
  Prod.ext (H.rot₀ z) (H.rot₁ z)

theorem project_rotate (a b : ℤ) (z : J) :
    H.project a b (H.R z) = H.project (-b) (a-b) z := by
  change a • H.q₀ (H.R z) + b • H.q₁ (H.R z) = (-b) • H.q₀ z + (a-b) • H.q₁ z
  rw [H.rot₀, H.rot₁]
  module

/-- Allow the lift and the projection to use unrelated coefficients. -/
theorem project_lift (a b c d : ℤ) (x : E) :
    H.project a b (H.lift c d x) = (a*(2*c-d) + b*(2*d-c)) • x := by
  change a • H.q₀ (c • H.i₀ x + d • H.i₁ x) + b • H.q₁ (c • H.i₀ x + d • H.i₁ x) = _
  simp only [map_add, map_zsmul, H.g₀₀, H.g₀₁, H.g₁₀, H.g₁₁]
  module

theorem project_rotate_lift (a b c d : ℤ) (x : E) :
    H.project a b (H.R (H.lift c d x)) = (a*(2*d-c) - b*(c+d)) • x := by
  rw [H.project_rotate, H.project_lift]
  module

/-- Matching coefficients give twice the norm before rotation and minus the
norm after either nonidentity rotation. -/
theorem matched (a b : ℤ) (x : E) :
    H.project a b (H.lift a b x) = (2*weight a b) • x ∧
    H.project a b (H.R (H.lift a b x)) = (-weight a b) • x ∧
    H.project a b (H.R (H.R (H.lift a b x))) = (-weight a b) • x := by
  rw [H.project_lift, H.project_rotate_lift, H.project_rotate, H.project_rotate_lift]
  unfold weight
  exact ⟨by module, by module, by module⟩

/-- For q₀ there is a family of sections. Rotating once and projecting
depends on the section even though every section projects to the identity. -/
theorem sections (c : ℤ) (x : E) :
    H.q₀ (H.lift c (2*c-1) x) = x ∧
    H.q₀ (H.R (H.lift c (2*c-1) x)) = (3*c-2) • x := by
  have h : H.project 1 0 = H.q₀ := by simp [project]
  rw [← h, H.project_lift, H.project_rotate_lift]
  exact ⟨by module, by module⟩

/-- A vector in the projection kernel can acquire a nonzero projection
under rotation. This is a direct obstruction to descent through the quotient. -/
theorem kernel_test (a b : ℤ) (x : E) :
    H.project a b (H.lift (a-2*b) (2*a-b) x) = 0 ∧
    H.project a b (H.R (H.lift (a-2*b) (2*a-b) x)) = (3*weight a b) • x := by
  rw [H.project_lift, H.project_rotate_lift]
  unfold weight
  exact ⟨by module, by module⟩

/-- No assumptions on the proposed map, even additivity, are needed here. -/
theorem no_descent {a b : ℤ} {x : E} (h : (3*weight a b) • x ≠ 0) :
    ¬ ∃ f : E → E, ∀ z : J, H.project a b (H.R z) = f (H.project a b z) := by
  rintro ⟨f, hf⟩
  have hf0 : f 0 = 0 := by simpa using (hf 0).symm
  obtain ⟨hz, hr⟩ := H.kernel_test a b x
  exact h (hr.symm.trans ((hf _).trans ((congrArg f hz).trans hf0)))

private theorem annihilates {a b : ℤ} {f : E → E}
    (hf : ∀ z : J, H.project a b (H.R z) = f (H.project a b z)) (x : E) :
    (addOrderOf x : ℤ) ∣ 3*weight a b := by
  rw [addOrderOf_dvd_iff_zsmul_eq_zero]
  exact not_not.mp fun h => H.no_descent h ⟨f, hf⟩

/-- Descent on a subgroup with order prime to three requires divisibility
of the integral norm by the order of every element of the subgroup. -/
theorem descent_divisibility {a b : ℤ} {f : E → E}
    (hf : ∀ z : J, H.project a b (H.R z) = f (H.project a b z))
    (x : E) (hc : Nat.Coprime (addOrderOf x) 3) :
    (addOrderOf x : ℤ) ∣ weight a b := by
  have hd := H.annihilates hf x
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Int.natAbs_mul] at hd
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  exact hc.dvd_of_dvd_mul_left hd

/-- An element of infinite order forces the zero row. -/
theorem descent_infinite {a b : ℤ} {f : E → E}
    (hf : ∀ z : J, H.project a b (H.R z) = f (H.project a b z))
    (x : E) (hx : addOrderOf x = 0) : a = 0 ∧ b = 0 := by
  have hd := H.annihilates hf x
  rw [hx, Int.natCast_zero, zero_dvd_iff, weight] at hd
  have he : a^2 + b^2 + (a-b)^2 = 0 := by linarith
  have ha : a^2 = 0 := by nlinarith [sq_nonneg (a-b)]
  have hb : b^2 = 0 := by nlinarith [sq_nonneg (a-b)]
  exact ⟨sq_eq_zero_iff.mp ha, sq_eq_zero_iff.mp hb⟩

end JacobianPairing
end CompactDualSpectrum

#print axioms CompactDualSpectrum.JacobianPairing.rotated_pair
#print axioms CompactDualSpectrum.JacobianPairing.project_rotate_lift
#print axioms CompactDualSpectrum.JacobianPairing.matched
#print axioms CompactDualSpectrum.JacobianPairing.sections
#print axioms CompactDualSpectrum.JacobianPairing.kernel_test
#print axioms CompactDualSpectrum.JacobianPairing.no_descent
#print axioms CompactDualSpectrum.JacobianPairing.descent_divisibility
#print axioms CompactDualSpectrum.JacobianPairing.descent_infinite
