import Drk.Papers.NoFreeParameters.CompactCubicCoherentSymbols

/-!
Reflection through the constant section fixes the value at the origin
but sends the section at (1,0) outside the affine kernel rays.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.CubicMirror

open CompactCubicSections CompactCubicKernelLift KernelJetCarrier

private theorem incompatible (b : ℂ) (hp : (1 + b)^3 = -6) (hm : (1 - b)^3 = 2) :
    False := by
  have sq : b^2 = -1 := by linear_combination (hp + hm) / 6
  have val : b = -2 := by linear_combination (hp - hm - 2*b*sq) / 4
  rw [val] at sq
  norm_num at sq

/-- A scalar multiple of a kernel vector cannot give the readings
1, −6, 2 at the three probes 0, (1,0), (−1,0). -/
theorem not_section (y : Vec) (c : ℂ) :
    ((2 : ℂ) • kernelVector 0 - kernelVector ![1,0]) ≠ c • kernelVector y := by
  intro eq
  have at_point (z : Vec) :
      2 * kernel true 3 z 0 - kernel true 3 z ![1,0] = c * kernel true 3 z y :=
    congrArg (fun f : sectionSpace => (f : Vec → ℂ) z) eq
  have hc := at_point 0
  norm_num [kernel,overlap] at hc
  have hp := at_point ![1,0]
  have hm := at_point ![-1,0]
  rw [← hc] at hp hm
  norm_num [kernel,overlap,Fin.sum_univ_two] at hp hm
  exact incompatible (star (y 0)) hp.symm (by simpa [sub_eq_add_neg] using hm.symm)

#print axioms not_section
end Drk.FPL.CubicMirror
