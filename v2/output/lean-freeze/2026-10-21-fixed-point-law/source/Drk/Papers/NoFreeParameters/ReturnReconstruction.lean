import Drk.Papers.NoFreeParameters.BackwardReturnSelection

/-!
Start with the actual finite carrier return R and recover its Hermitian and
skew-Hermitian parts. Thus the response is reconstructed from R; a generator
does not have to be supplied as an unrelated object. Exact local kernel return
supplies unitarity and the resulting identities between these two parts.
The recovered skew part is not asserted to be an infinitesimal logarithm of R.
The generator-recovery statements concern a specified real two-term family.

Selection is still conditional on the concrete self part being scalar and the
concrete nonzero skew part being one tangent commutator. Those identities are
explicit construction targets, not consequences asserted from kernel symmetry.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.ReturnReconstruction

open KernelJetCarrier BackwardReturnSelection Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian part of the already specified return. -/
def selfPart (R : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (R + R.conjTranspose)

/-- The skew response recovered from the already specified return. -/
def skewPart (R : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℂ) • (R - R.conjTranspose)

omit [Fintype n] [DecidableEq n] in
-- Review role: SUPPORT | ReturnReconstruction.parts_sum
theorem parts_sum (R : Matrix n n ℂ) : selfPart R + skewPart R = R := by
  simp only [selfPart, skewPart]
  module

omit [Fintype n] [DecidableEq n] in
-- Review role: SUPPORT | ReturnReconstruction.selfPart_hermitian
theorem selfPart_hermitian (R : Matrix n n ℂ) :
    (selfPart R).conjTranspose = selfPart R := by
  simp [selfPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]

omit [Fintype n] [DecidableEq n] in
-- Review role: SUPPORT | ReturnReconstruction.skewPart_skew
theorem skewPart_skew (R : Matrix n n ℂ) :
    (skewPart R).conjTranspose = -skewPart R := by
  simp only [skewPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  norm_num [map_ofNat]
  module

-- Review role: BRIDGE | ReturnReconstruction.selfPart_twoTerm
omit [Fintype n] in
theorem selfPart_twoTerm (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) (a b : ℝ) :
    selfPart (twoTerm q a b) = (a : ℂ) • 1 := by
  simp only [selfPart, twoTerm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hq]
  module

-- Review role: BRIDGE | ReturnReconstruction.skewPart_twoTerm
omit [Fintype n] in
theorem skewPart_twoTerm (q : Matrix n n ℂ) (hq : q.conjTranspose = -q) (a b : ℝ) :
    skewPart (twoTerm q a b) = (b : ℂ) • q := by
  simp only [skewPart, twoTerm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hq]
  module

omit [Fintype n] in
/-- The common two-term condition is exactly the assertion that the actual
return's Hermitian part is scalar; its skew part is already determined. -/
-- Review role: BRIDGE | ReturnReconstruction.twoTerm_iff_selfPart
theorem twoTerm_iff_selfPart (R : Matrix n n ℂ) (a : ℝ) :
    R = twoTerm (skewPart R) a 1 ↔ selfPart R = (a : ℂ) • 1 := by
  constructor
  · intro h
    have hs := congrArg selfPart h
    rw [selfPart_twoTerm _ (skewPart_skew R)] at hs
    exact hs
  · intro h
    calc
      R = selfPart R + skewPart R := (parts_sum R).symm
      _ = twoTerm (skewPart R) a 1 := by simp [twoTerm, h]

omit [Fintype n] in
/-- Once a nonzero real response coefficient is chosen, the generator is
uniquely recovered from R. This identity is not a scalar repair of the kernel. -/
-- Review role: BRIDGE | ReturnReconstruction.generator_recovered
theorem generator_recovered (R q : Matrix n n ℂ) (hq : q.conjTranspose = -q)
    (a b : ℝ) (hb : b ≠ 0) (hR : R = twoTerm q a b) :
    q = (b : ℂ)⁻¹ • skewPart R := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [hR, skewPart_twoTerm q hq, smul_smul, inv_mul_cancel₀ hbC, one_smul]

-- Review role: BRIDGE | ReturnReconstruction.generator_unique
omit [Fintype n] in
theorem generator_unique (R q₁ q₂ : Matrix n n ℂ)
    (hq₁ : q₁.conjTranspose = -q₁) (hq₂ : q₂.conjTranspose = -q₂)
    (a₁ a₂ b : ℝ) (hb : b ≠ 0)
    (h₁ : R = twoTerm q₁ a₁ b) (h₂ : R = twoTerm q₂ a₂ b) : q₁ = q₂ := by
  rw [generator_recovered R q₁ hq₁ a₁ b hb h₁,
    generator_recovered R q₂ hq₂ a₂ b hb h₂]

/-- Unitarity makes the two recovered parts commute. -/
-- Review role: BRIDGE | ReturnReconstruction.unitary_parts_commute
theorem unitary_parts_commute (R : Matrix n n ℂ) (hR : R.conjTranspose * R = 1) :
    selfPart R * skewPart R = skewPart R * selfPart R := by
  have hR' : R * R.conjTranspose = 1 := mul_eq_one_comm.mp hR
  simp only [selfPart, skewPart, smul_mul_assoc, mul_smul_comm,
    add_mul, sub_mul, mul_add, mul_sub, hR, hR']
  module

/-- The actual unitary return determines the relation H² - S² = I. -/
-- Review role: BRIDGE | ReturnReconstruction.unitary_parts_quadratic
theorem unitary_parts_quadratic (R : Matrix n n ℂ) (hR : R.conjTranspose * R = 1) :
    selfPart R * selfPart R - skewPart R * skewPart R = 1 := by
  have hR' : R * R.conjTranspose = 1 := mul_eq_one_comm.mp hR
  simp only [selfPart, skewPart, smul_mul_assoc, mul_smul_comm,
    add_mul, sub_mul, mul_add, mul_sub, hR, hR']
  module

set_option maxHeartbeats 800000 in
/-- Start with the actual local kernel return, then read its generator from
that same R. Scalar Hermitian part and single-commutator skew part are the
remaining concrete construction identities; neither is silently assumed to
follow merely from unitarity or from belonging to the Lie algebra. -/
-- Review role: ALTERNATIVE | ReturnReconstruction.dimension_two_of_reconstructed_return
theorem dimension_two_of_reconstructed_return (compact : Bool) {m : ℕ}
    (R : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (a : ℝ)
    (u v : Fin (m + 2) → ℂ)
    (hreturn : ∀ᶠ z in 𝓝 (0 : Fin (m + 2) → ℂ),
      ∀ᶠ w in 𝓝 (0 : Fin (m + 2) → ℂ),
      kernel compact (m + 3) (R.mulVec z) (R.mulVec w) = kernel compact (m + 3) z w)
    (hne : skewPart R ≠ 0)
    (hself : selfPart R = (a : ℂ) • 1)
    (hcomm : skewPart R = CommutatorSelection.tangentGenerator u v) : m + 2 = 2 := by
  have hR := (twoTerm_iff_selfPart R a).mpr hself
  rw [hcomm] at hR
  have hq : CommutatorSelection.tangentGenerator u v ≠ 0 := by
    simpa only [← hcomm] using hne
  rw [hR] at hreturn
  exact dimension_two_of_local_kernel_return compact u v hq (b := 1) (by norm_num) hreturn

end Drk.FPL.ReturnReconstruction
