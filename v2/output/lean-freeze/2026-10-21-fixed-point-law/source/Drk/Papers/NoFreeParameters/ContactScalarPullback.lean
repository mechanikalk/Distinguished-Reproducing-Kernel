import Drk.Papers.NoFreeParameters.ScalarBracketPinning

/-!
Transfer a scalar contact-bracket readout across a real-linear horizontal
identification. The source form, the scalarized candidate bracket, and each
lifted symmetry are compared by explicit equations. Scalar preservation
first holds only on the image of the identification. Surjectivity supplies
the full horizontal coverage needed by the candidate contraction theorem.

This is a conditional geometric bridge: an opaque reproductive datum does
not itself supply a contact identification, its coverage, or lifts of every
candidate symmetry. The nonzero source witness and the pulled-back form
refer to the same scalar readout; no complex scalar field is selected here.
-/

noncomputable section
namespace Drk.FPL.ContactScalarPullback

open Matrix PrimitiveGeneratorContraction ScalarBracketPinning

variable {H n k G : Type*} [AddCommGroup H] [Module ℝ H]
variable [Fintype n] [DecidableEq n]
variable (omega : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
variable (beta : (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] (k → ℝ))
variable (ell : (k → ℝ) →ₗ[ℝ] ℝ) (Phi : H →ₗ[ℝ] (n → ℝ))

omit [DecidableEq n] in
/-- Scalar bracket preservation transfers on the image of the contact
identification, using the same source symmetry that lifts the target action. -/
-- Review role: BRIDGE | ContactScalarPullback.scalar_preserved_on_image
theorem scalar_preserved_on_image (U : H →ₗ[ℝ] H) (A : Matrix n n ℝ)
    (hpull : ∀ x y, ell (beta (Phi x) (Phi y)) = omega x y)
    (hlift : ∀ x, A.mulVec (Phi x) = Phi (U x))
    (homega : ∀ x y, omega (U x) (U y) = omega x y) (x y : H) :
    ell (beta (A.mulVec (Phi x)) (A.mulVec (Phi y))) =
      ell (beta (Phi x) (Phi y)) := by
  rw [hlift x, hlift y, hpull, hpull, homega]

omit [DecidableEq n] in
/-- Covering the full candidate horizontal space upgrades the pulled-back
identity to all pairs; a merely local slice does not give this conclusion. -/
-- Review role: BRIDGE | ContactScalarPullback.scalar_preserved_of_surjective
theorem scalar_preserved_of_surjective (U : H →ₗ[ℝ] H) (A : Matrix n n ℝ)
    (hpull : ∀ x y, ell (beta (Phi x) (Phi y)) = omega x y)
    (hcover : Function.Surjective Phi)
    (hlift : ∀ x, A.mulVec (Phi x) = Phi (U x))
    (homega : ∀ x y, omega (U x) (U y) = omega x y) (x y : n → ℝ) :
    ell (beta (A.mulVec x) (A.mulVec y)) = ell (beta x y) := by
  obtain ⟨x, rfl⟩ := hcover x
  obtain ⟨y, rfl⟩ := hcover y
  exact scalar_preserved_on_image omega beta ell Phi U A hpull hlift homega x y

/-- One nonzero value of the pulled-back scalar form already forces the
selected candidate bracket operator to be nonzero. Coverage is not needed. -/
-- Review role: BRIDGE | ContactScalarPullback.bracketOperator_nonzero_of_pullback
theorem bracketOperator_nonzero_of_pullback
    (hpull : ∀ x y, ell (beta (Phi x) (Phi y)) = omega x y)
    (hnonzero : ∃ x y, omega x y ≠ 0) : bracketOperator beta ell ≠ 0 := by
  intro hzero
  obtain ⟨x, y, hxy⟩ := hnonzero
  have hpair := bracketOperator_pairing beta ell (Phi x) (Phi y)
  rw [hzero, Matrix.zero_mulVec, zero_dotProduct, hpull] at hpair
  exact hxy hpair.symm

/-- The same candidate contraction has nonzero energy when the contact
pullback detects a nonzero source response. -/
-- Review role: BRIDGE | ContactScalarPullback.contraction_nonzero_of_pullback
theorem contraction_nonzero_of_pullback
    (hpull : ∀ x y, ell (beta (Phi x) (Phi y)) = omega x y)
    (hnonzero : ∃ x y, omega x y ≠ 0) :
    contraction beta (bracketOperator beta ell) ≠ 0 := by
  exact contraction_nonzero_of_bracketOperator beta ell
    (bracketOperator_nonzero_of_pullback omega beta ell Phi hpull hnonzero)

/-- A covered scalar contact pullback, its symmetry lift, and the same
orthogonal bracket transport fix the candidate contraction. Intertwining of
vertical carrier maps is derived by scalar pinning, not assumed. -/
-- Review role: MAIN | ContactScalarPullback.contraction_fixed_of_pullback
theorem contraction_fixed_of_pullback
    (U : H →ₗ[ℝ] H) (A : Matrix n n ℝ) (B : (k → ℝ) →ₗ[ℝ] (k → ℝ))
    (hpull : ∀ x y, ell (beta (Phi x) (Phi y)) = omega x y)
    (hcover : Function.Surjective Phi)
    (hlift : ∀ x, A.mulVec (Phi x) = Phi (U x))
    (homega : ∀ x y, omega (U x) (U y) = omega x y)
    (hA : A.transpose * A = 1)
    (hbeta : ∀ x y, beta (A.mulVec x) (A.mulVec y) = B (beta x y)) :
    B (contraction beta (bracketOperator beta ell)) =
      contraction beta (bracketOperator beta ell) := by
  exact contraction_fixed_of_scalar_bracket beta A B ell hA hbeta
    (scalar_preserved_of_surjective omega beta ell Phi U A hpull hcover hlift homega)

/-- No-line isotropy excludes a nonzero scalar contact model when its
horizontal identification covers the candidate and every required symmetry
has a source lift preserving the SAME readout. These modeling and lift
obligations remain explicit; this is not an unconditional field exclusion. -/
-- Review role: MAIN | ContactScalarPullback.no_nonzero_contact_model
theorem no_nonzero_contact_model
    (rho : G → (k → ℝ) ≃ₗ[ℝ] (k → ℝ))
    (hno : ¬ BoundaryInvariantLine.HasInvariantLine rho)
    (A : G → Matrix n n ℝ) (U : G → H →ₗ[ℝ] H)
    (hpull : ∀ x y, ell (beta (Phi x) (Phi y)) = omega x y)
    (hcover : Function.Surjective Phi)
    (hlift : ∀ g x, (A g).mulVec (Phi x) = Phi (U g x))
    (homega : ∀ g x y, omega (U g x) (U g y) = omega x y)
    (hA : ∀ g, (A g).transpose * A g = 1)
    (hbeta : ∀ g x y, beta ((A g).mulVec x) ((A g).mulVec y) = rho g (beta x y))
    (hnonzero : ∃ x y, omega x y ≠ 0) : False := by
  exact no_nonzero_pinned_scalar_bracket beta rho hno A ell hA hbeta
    (fun g => scalar_preserved_of_surjective omega beta ell Phi (U g) (A g)
      hpull hcover (hlift g) (homega g))
    (bracketOperator_nonzero_of_pullback omega beta ell Phi hpull hnonzero)

end Drk.FPL.ContactScalarPullback
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
