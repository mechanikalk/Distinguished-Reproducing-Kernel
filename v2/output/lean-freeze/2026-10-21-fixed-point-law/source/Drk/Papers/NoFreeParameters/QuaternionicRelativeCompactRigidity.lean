import Drk.Papers.NoFreeParameters.QuaternionicRelativePrimitive

/-!
Exact compact-kernel rigidity for the SAME full quaternionic pair return
`quarter a` calculated in QuaternionicRelativePrimitive. The literal compact
kernel has the ordered overlap sum p_i star(q_i). Its full-valued return
holds precisely for a=1 or a=-1; no independent unit hypothesis is required.

The proof decodes the norm-cubic coefficient, then uses actual coordinate
probes to recover a b star(a)=b for every quaternion b. The real probe forces
unit norm and the i,j probes force a to be real. This concerns the specified
kernel representative and specified pair family, not every quaternionic
reproductive datum. In particular, the companion inverse kernel has a
different overlap order and is preserved by every unit a.

A purely imaginary phase direction cannot make the entire same pair curve
return the compact kernel: its values at 0 and pi/2 already contradict the
classification. The unit imaginary directions used in the relative-derivative
calculation are included. No derivative or scalar projection replaces exact
full-valued kernel equality in these statements.
-/
noncomputable section
namespace Drk.FPL.QuaternionicRelativeCompactRigidity
open Quaternion QuaternionicRelativePrimitive QuaternionicCoordinateRestriction
open QuaternionicGeneratorContraction
private theorem cubic_injective : Function.Injective (fun q : ℍ => normSq q • q) := by
  intro x y h
  change normSq x • x = normSq y • y at h
  have hn := congrArg normSq h
  simp only [normSq_smul, ← pow_succ] at hn
  have he : normSq x = normSq y := (show Odd 3 by decide).pow_injective hn
  by_cases hx : normSq x = 0
  · have hy : normSq y = 0 := he.symm.trans hx
    rw [normSq_eq_zero.mp hx, normSq_eq_zero.mp hy]
  · rw [← he] at h
    exact (smul_right_injective ℍ hx) h

private theorem conjugate_fixed (a : ℍ)
    (hreturn : ∀ x y : Vec, compactKernel (quarter a x) (quarter a y) = compactKernel x y)
    (b : ℍ) : a * b * star a = b := by
  have h := cubic_injective (hreturn ![b,0] ![1,0])
  simpa [quarter_formula, Fin.sum_univ_two, mul_assoc] using h

private theorem commute_all (a : ℍ)
    (hreturn : ∀ x y : Vec, compactKernel (quarter a x) (quarter a y) = compactKernel x y)
    (b : ℍ) : a*b = b*a := by
  have hunit : normSq a = 1 := by
    have h := conjugate_fixed a hreturn 1
    simpa [self_mul_star] using congrArg (fun q : ℍ => q.re) h
  have hs : star a*a=1 := by rw [star_mul_self,hunit,coe_one]
  have h := congrArg (fun q : ℍ => q*a) (conjugate_fixed a hreturn b)
  simpa only [mul_assoc, hs, mul_one] using h

/-- Exact return forces the same pair parameter to be a real unit. The converse
uses the full compact kernel, including its quaternionic value and order. -/
-- Review role: MAIN | QuaternionicRelativeCompactRigidity.quarter_compact_return_iff
theorem quarter_compact_return_iff (a : ℍ) :
    (∀ x y : Vec, compactKernel (quarter a x) (quarter a y) = compactKernel x y) ↔
      a = 1 ∨ a = -1 := by
  constructor
  · intro hreturn
    have hi := commute_all a hreturn iUnit
    have hj := commute_all a hreturn jUnit
    have hx := congrArg (fun q : ℍ => q.imK) hj
    have hy := congrArg (fun q : ℍ => q.imK) hi
    have hz := congrArg (fun q : ℍ => q.imJ) hi
    norm_num [iUnit,jUnit] at hx hy hz
    have hareal : a = (a.re : ℍ) := by ext <;> simp <;> linarith
    have hu := conjugate_fixed a hreturn 1
    rw [hareal] at hu
    have hr := congrArg (fun q : ℍ => q.re) hu
    simp at hr
    have hs : a.re = 1 ∨ a.re = -1 := by
      have : (a.re-1)*(a.re+1)=0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases hs with h | h
    · left; simpa [h] using hareal
    · right; simpa [h] using hareal
  · rintro (rfl | rfl) x y <;>
      simp [compactKernel, quarter_formula, Fin.sum_univ_two, add_comm]
/-- Two points of the actual phase family already exclude exact compact return
for the whole curve. Unit phase admissibility is a separate proved property
of this same curve in QuaternionicRelativePrimitive. -/
-- Review role: MAIN | QuaternionicRelativeCompactRigidity.phase_compact_return_impossible
theorem phase_compact_return_impossible (z a : ℍ) (hz : z.re = 0) :
    ¬ (∀ t : ℝ, ∀ x y : Vec,
      compactKernel (quarter (phaseCurve z a t) x) (quarter (phaseCurve z a t) y) =
        compactKernel x y) := by
  intro hreturn
  have ha : a = 1 ∨ a = -1 := by
    apply (quarter_compact_return_iff a).mp
    simpa only [phaseCurve_zero] using hreturn 0
  have hb : z*a = 1 ∨ z*a = -1 := by
    apply (quarter_compact_return_iff (z*a)).mp
    simpa [phaseCurve, circle] using hreturn (Real.pi/2)
  have hre : (z*a).re = 0 := by
    rcases ha with rfl | rfl <;> simp [hz]
  rcases hb with h | h
  · have he := congrArg (fun q : ℍ => q.re) h
    simp [hre] at he
  · have he := congrArg (fun q : ℍ => q.re) h
    simp [hre] at he

end Drk.FPL.QuaternionicRelativeCompactRigidity
