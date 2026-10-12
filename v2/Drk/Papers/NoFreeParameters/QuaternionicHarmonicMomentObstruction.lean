import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
A finite matrix-moment obstruction for a real scalar compact comparison.
For a normalized SO(4)-invariant polynomial kernel of degree at most three,
the radial/vector harmonic decomposition can have a two-dimensional radial
multiplicity in degree one. Retaining that multiplicity is essential: the
argument must not assume a pure homogeneous harmonic realization.

After the constant reproducing section removes any extra radial component,
write h = q·r, t = |q|², s = |r|². The remaining invariant expression is

  1 + a h + b (t+s) h + c ts h
    + d (h²-ts/4) + e (h³-ts h/2).

The scalar measure moments J₀,J₁,J₂,J₃ = 1,1/2,1/2,1 give the degree-one
radial Gram matrix below. Reproduction on the other two harmonic summands
would give d²=24d and e²=32e. The finite certificate proves these identities
incompatible with positivity and the cubic diagonal, including arbitrary
mixing in the degree-one radial multiplicity.

This file does not derive that decomposition or these moment identities from
the reproductive datum. They are explicit input equations. In particular,
the real part of a quaternion-valued reproducing kernel need not reproduce
by a real scalar convolution, so this is not a general quaternionic or
octonionic exclusion.
-/

noncomputable section
namespace Drk.FPL.QuaternionicHarmonicMomentObstruction

-- Review role: SUPPORT | QuaternionicHarmonicMomentObstruction.coefficientBlock
def coefficientBlock (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, c]

/-- The factor 1/4 is the average of one squared coordinate on S³. -/
-- Review role: SUPPORT | QuaternionicHarmonicMomentObstruction.radialMoment
def radialMoment : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 8, 1 / 8; 1 / 8, 1 / 4]

-- Review role: SUPPORT | QuaternionicHarmonicMomentObstruction.diagonal
def diagonal (a b c d e t : ℝ) : ℝ :=
  1 + a * t + (2 * b + 3 / 4 * d) * t ^ 2 + (c + e / 2) * t ^ 3

/-- Only nonnegative radial arguments are used to identify the coefficients. -/
-- Review role: MAIN | QuaternionicHarmonicMomentObstruction.diagonal_coefficients
theorem diagonal_coefficients (a b c d e : ℝ)
    (hdiag : ∀ t : ℝ, 0 ≤ t → diagonal a b c d e t = (1 + t) ^ 3) :
    a = 3 ∧ 2 * b + 3 / 4 * d = 3 ∧ c + e / 2 = 1 := by
  have h₁ := hdiag 1 (by norm_num)
  have h₂ := hdiag 2 (by norm_num)
  have h₃ := hdiag 3 (by norm_num)
  norm_num [diagonal] at h₁ h₂ h₃
  constructor
  · linarith
  constructor <;> linarith

/-- Once the higher harmonic coefficients vanish, the exact diagonal forces
the radial block to miss the projection identity by a nonzero rational. -/
-- Review role: MAIN | QuaternionicHarmonicMomentObstruction.forced_block_defect
theorem forced_block_defect (a b c : ℝ)
    (hdiag : ∀ t : ℝ, 0 ≤ t → diagonal a b c 0 0 t = (1 + t) ^ 3) :
    ((coefficientBlock a b c * radialMoment * coefficientBlock a b c) -
      coefficientBlock a b c) 0 0 = (-3 / 16 : ℝ) := by
  obtain ⟨ha, hb, hc⟩ := diagonal_coefficients a b c 0 0 hdiag
  have hb' : b = 3 / 2 := by linarith
  have hc' : c = 1 := by linarith
  subst a
  subst b
  subst c
  norm_num [coefficientBlock, radialMoment, Matrix.mul_apply, Fin.sum_univ_two]

/-- The finite harmonic moment equations themselves exclude the cubic
diagonal. Positivity is for the actual entire degree-one radial block. -/
-- Review role: MAIN | QuaternionicHarmonicMomentObstruction.no_harmonic_reproduction
theorem no_harmonic_reproduction (a b c d e : ℝ)
    (hdiag : ∀ t : ℝ, 0 ≤ t → diagonal a b c d e t = (1 + t) ^ 3)
    (hpositive : (coefficientBlock a b c).PosSemidef)
    (hreturn : coefficientBlock a b c * radialMoment * coefficientBlock a b c =
      coefficientBlock a b c)
    (hdegree₂ : d ^ 2 = 24 * d) (hdegree₃ : e ^ 2 = 32 * e) : False := by
  obtain ⟨ha, hb, hc⟩ := diagonal_coefficients a b c d e hdiag
  have hnonneg := hpositive.dotProduct_mulVec_nonneg ![0, 1]
  norm_num [coefficientBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hnonneg
  have he : e = 0 := by
    have hfactor : e * (e - 32) = 0 := by nlinarith [hdegree₃]
    rcases mul_eq_zero.mp hfactor with h | h
    · exact h
    · have : e = 32 := by linarith
      linarith
  have hc' : c = 1 := by rw [he] at hc; linarith
  have hd : d = 0 := by
    have hfactor : d * (d - 24) = 0 := by nlinarith [hdegree₂]
    rcases mul_eq_zero.mp hfactor with h | h
    · exact h
    · have hd' : d = 24 := by linarith
      have hb' : b = -15 / 2 := by rw [hd'] at hb; linarith
      have htest := hpositive.dotProduct_mulVec_nonneg ![1, 1]
      norm_num [coefficientBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        ha, hb', hc'] at htest
  have hdefect := forced_block_defect a b c (by simpa [hd, he] using hdiag)
  rw [hreturn, sub_self] at hdefect
  norm_num at hdefect

end Drk.FPL.QuaternionicHarmonicMomentObstruction
