import NativeCompletedDatumBridge

/-! The full unit-phase family generates the constructed Cauchy field.
Every skew scalar is a rational expression in one Cayley phase. The two
skew parts of an arbitrary scalar recover it using the phase i and halving.
Each use of inverse closure has a proved nonzero denominator. -/
noncomputable section
set_option genInjectivity false
namespace Concise.NativeCompletedPhaseCoverage
open NativeCompletedPointGeometry
open NativeCauchyScalars (star imag)

def Skew (t : Scalar) : Prop := star t = -t

def cayley (t : Scalar) : Scalar := (1+t) * (1 + -t)⁻¹

theorem cancel (t : Scalar) (ht : t ≠ 0) : t*t⁻¹ = 1 :=
  NativeCauchyScalarInverse.mul_inverse_cancel _ ht

theorem skew_plus_nonzero (t : Scalar) (ht : Skew t) : 1+t ≠ 0 := by
  intro h
  have h' := congrArg star h
  rw [star_add,star_one,show star t = -t from ht,star_zero] at h'
  exact NativeCauchyScalars.two_ne_zero (by grind)

theorem skew_minus_nonzero (t : Scalar) (ht : Skew t) : 1 + -t ≠ 0 := by
  apply skew_plus_nonzero
  unfold Skew
  rw [star_neg,show star t = -t from ht]

theorem cayley_unit (t : Scalar) (ht : Skew t) : PhaseUnit (cayley t) := by
  have h₁ := cancel _ (skew_plus_nonzero t ht)
  have h₂ := cancel _ (skew_minus_nonzero t ht)
  have h₃ : -(-t)=t := by grind
  unfold PhaseUnit cayley
  rw [star_mul,star_add,star_one,NativeCauchyScalars.star_inverse,star_add,star_one,star_neg,
    show star t = -t from ht,h₃]
  calc
    _ = ((1+t)*(1+t)⁻¹) * ((1 + -t)*(1 + -t)⁻¹) := by grind
    _ = 1 := by rw [h₁,h₂]; grind

theorem cayley_mul (t : Scalar) (ht : Skew t) : cayley t * (1 + -t) = 1+t := by
  have h := cancel _ (skew_minus_nonzero t ht)
  unfold cayley
  grind

theorem cayley_plus_nonzero (t : Scalar) (ht : Skew t) : cayley t + 1 ≠ 0 := by
  intro h
  have h' := cayley_mul t ht
  exact NativeCauchyScalars.two_ne_zero (by grind)

theorem recover_skew (t : Scalar) (ht : Skew t) :
    t = (cayley t + -1) * (cayley t + 1)⁻¹ := by
  have h := cayley_mul t ht
  have h' := cancel _ (cayley_plus_nonzero t ht)
  have h'' : cayley t + -1 = t * (cayley t + 1) := by grind
  rw [h'']
  grind

theorem imag_square : imag * imag = -(1 : Scalar) := NativeCauchyScalars.imag_square
theorem imag_skew : Skew imag := NativeCauchyScalars.star_imag

theorem imag_unit : PhaseUnit imag := by
  unfold PhaseUnit
  rw [show star imag = -imag from imag_skew]
  have h := imag_square
  grind

theorem skew_difference (a : Scalar) : Skew (a + -star a) := by
  unfold Skew
  rw [star_add,star_neg,star_involutive]
  grind

theorem skew_imaginary_sum (a : Scalar) : Skew (imag * (a + star a)) := by
  unfold Skew
  rw [star_mul,star_add,star_involutive,show star imag = -imag from imag_skew]
  grind

theorem recover_from_skew (a : Scalar) :
    a = ((a + -star a) + -imag * (imag * (a + star a))) * (2 : Scalar)⁻¹ := by
  have h := imag_square
  have k := NativeCauchyScalars.half_doubles
  grind

theorem unit_phase_generates_scalar (P : Scalar → Prop)
    (hneg : ∀ a, P a → P (-a))
    (hadd : ∀ a b, P a → P b → P (a+b))
    (hmul : ∀ a b, P a → P b → P (a*b))
    (hinv : ∀ a, P a → a ≠ 0 → P a⁻¹)
    (hphase : ∀ a, PhaseUnit a → P a) (a : Scalar) : P a := by
  have hone := hphase 1 one_phase_unit
  have hskew : ∀ t, Skew t → P t := by
    intro t ht
    have h := hphase _ (cayley_unit t ht)
    rw [recover_skew t ht]
    exact hmul _ _ (hadd _ _ h (hneg _ hone))
      (hinv _ (hadd _ _ h hone) (cayley_plus_nonzero t ht))
  have htwo : P 2 := by
    rw [show (2 : Scalar) = 1+1 by grind]
    exact hadd _ _ hone hone
  rw [recover_from_skew a]
  exact hmul _ _
    (hadd _ _ (hskew _ (skew_difference a))
      (hmul _ _ (hneg _ (hphase _ imag_unit)) (hskew _ (skew_imaginary_sum a))))
    (hinv _ htwo NativeCauchyScalars.two_ne_zero)

end Concise.NativeCompletedPhaseCoverage
