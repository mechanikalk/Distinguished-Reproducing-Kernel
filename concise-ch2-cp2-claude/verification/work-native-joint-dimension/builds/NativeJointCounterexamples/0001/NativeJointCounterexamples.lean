import NativeJointDimension

/-! Countermodels obtained by dropping one test at a time, always in
the same generator and signed chart search. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeJointDimension
open NativeSelection
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag)
open NativeCompletedPhaseCoverage (imag_square imag_skew)
def e : Vec 1 := fun _ => 1
def twist : Vec 1 := fun _ => -imag * (2 : Scalar)⁻¹ * (2 : Scalar)⁻¹

theorem e_unit : overlap e e=1 := by
  simp only [overlap,sum,e,star_one]
  grind only

theorem twist_action (x : Vec 1) : generator e twist x=smul imag x := by
  have ht := NativeCauchyScalars.half_doubles
  have hi : star imag= -imag := imag_skew
  have hs : star ((2 : Scalar)⁻¹)=(2 : Scalar)⁻¹ := by
    rw [show star ((2 : Scalar)⁻¹)=(star 2)⁻¹ from NativeCauchyScalars.star_inverse _,
      show star (2 : Scalar)=2 from NativeCauchyScalars.star_nat 2]
  funext i
  have he : i=0 := by omega
  subst i
  simp only [generator,e,twist,smul,pairTrace,overlap,sum,star_one,star_mul,star_neg,hi,hs]
  grind only

theorem twist_admits (sign : Bool) : Admits sign e twist := by
  apply admits_of_isometry
  intro x y
  rw [twist_action,twist_action,overlap_scale,show star imag= -imag from imag_skew]
  have hi := imag_square
  grind only

theorem twist_unbalanced : generatorTrace e twist ≠ 0 := by
  intro h
  have he := zero_or_two true e twist h ((admits_iff _ _ _).mp (twist_admits true)).2
  omega

theorem identical_balance : generatorTrace e e=0 := by
  simp only [generatorTrace,pairTrace,sum]
  grind only

theorem identical_fails (sign : Bool) : ¬ Admits sign e e := by
  intro h
  have he := zero_or_two sign e e identical_balance ((admits_iff _ _ _).mp h).2
  omega

/-- A nonunit input pair can give exactly the selected two-dimensional
generator. The unit convention was removed, not deduced. -/
def large : Vec 2 := vec 2 0
def small : Vec 2 := vec 0 (2 : Scalar)⁻¹

theorem large_not_unit : overlap large large≠1 := by
  rw [overlap_two]
  change 2*star 2+0*star 0≠(1 : Scalar)
  rw [show star (2 : Scalar)=2 from NativeCauchyScalars.star_nat 2]
  have hn : (3 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n := 3) (by decide)
  grind only

theorem scaled_balance : pairTrace large small=0 := by
  rw [pairTrace_eq,overlap_two,overlap_two]
  change 2*star 0+0*star ((2 : Scalar)⁻¹) - (0*star 2+(2 : Scalar)⁻¹*star 0) = (0 : Scalar)
  rw [star_zero]
  grind only

theorem scaled_action (x : Vec 2) :
    generator large small x=generator anchor (transverse 1) x := by
  rw [generator_axis,star_one]
  have ht := NativeCauchyScalars.half_doubles
  have hs : star ((2 : Scalar)⁻¹)=(2 : Scalar)⁻¹ := by
    rw [show star ((2 : Scalar)⁻¹)=(star 2)⁻¹ from NativeCauchyScalars.star_inverse _,
      show star (2 : Scalar)=2 from NativeCauchyScalars.star_nat 2]
  have h₁ : overlap x large=x 0*2 := by
    rw [overlap_two]
    change x 0*star 2+x 1*star 0=_
    rw [show star (2 : Scalar)=2 from NativeCauchyScalars.star_nat 2,star_zero]
    grind only
  have h₂ : overlap x small=x 1*(2 : Scalar)⁻¹ := by
    rw [overlap_two]
    change x 0*star 0+x 1*star ((2 : Scalar)⁻¹)=_
    rw [hs,star_zero]
    grind only
  apply vec_ext <;> simp only [generator,scaled_balance,h₁,h₂]
  · change _*2-_*0+0*x 0=x 1*1
    grind only
  · change _*0-_*((2 : Scalar)⁻¹)+0*x 1= -(x 0*1)
    grind only

theorem scaled_dual : BalancedDual large small := by
  refine ⟨?_,admits_of_isometry _ _ ?_⟩
  · rw [trace_formula,scaled_balance]
    grind only
  · intro x y
    rw [scaled_action,scaled_action]
    exact axis_isometry 1 NativeCompletedPointGeometry.one_phase_unit x y

/-- The same search with just one condition removed in each case.
In dimension one the anchor can even be held fixed in the two examples. -/
theorem independent_constraints :
    ((∀ sign, Varies sign 1) ∧ overlap e e=1 ∧ (∀ sign, Admits sign e twist) ∧
      generatorTrace e twist≠0) ∧
    ((∀ sign, Varies sign 1) ∧ overlap e e=1 ∧ generatorTrace e e=0 ∧
      ∀ sign, ¬Admits sign e e) ∧
    ((∃ u v : Vec 0, BalancedDual u v) ∧ ∀ sign, ¬Varies sign 0) ∧
    (BalancedDual large small ∧ overlap large large≠1) := by
  have h : ∀ sign, Varies sign 1 := fun sign => (varies_iff sign 1).mpr (by decide)
  exact ⟨⟨h,e_unit,twist_admits,twist_unbalanced⟩,⟨h,e_unit,identical_balance,identical_fails⟩,
    ⟨⟨_,_,zero_branch⟩,fun sign hv => (varies_iff sign 0).mp hv rfl⟩,scaled_dual,large_not_unit⟩

end Concise.NativeJointDimension
