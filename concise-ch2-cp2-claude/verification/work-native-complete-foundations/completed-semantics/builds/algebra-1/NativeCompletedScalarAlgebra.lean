import NativeCauchyScalarField

/-! Notation-compatible laws of the actual Cauchy quotient field and its
conjugation. Every law is proved for this carrier, not supplied as a premise. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
namespace Concise.NativeCompletedScalarAlgebra
abbrev Scalar := NativeCauchyScalars.CompletedScalar
abbrev star := NativeCauchyScalars.star
abbrev inverse := NativeCauchyScalarInverse.inverse

theorem star_zero : star (0 : Scalar) = 0 := NativeCauchyScalars.star_zero
theorem star_one : star (1 : Scalar) = 1 := NativeCauchyScalars.star_one
theorem star_neg (a : Scalar) : star (-a) = -star a := NativeCauchyScalars.star_neg a
theorem star_add (a b : Scalar) : star (a+b) = star a+star b := NativeCauchyScalars.star_add a b
theorem star_mul (a b : Scalar) : star (a*b) = star a*star b := NativeCauchyScalars.star_mul a b
theorem star_involutive (a : Scalar) : star (star a)=a := NativeCauchyScalars.star_involutive a
theorem star_int (a : Int) : star (a : Scalar)=a := NativeCauchyScalars.star_int a
theorem zero_ne_one : (0 : Scalar) ≠ 1 := NativeCauchyScalars.zero_ne_one

theorem mul_eq_zero_iff (a b : Scalar) : a*b=0 ↔ a=0 ∨ b=0 := by
  constructor
  · intro h
    by_cases ha : a=0
    · exact Or.inl ha
    · right
      have hc : a⁻¹*a=1 := Lean.Grind.Field.inv_mul_cancel ha
      have hm := congrArg (fun t => a⁻¹*t) h
      grind
  · intro h
    rcases h with h | h <;> subst_vars <;> grind

end Concise.NativeCompletedScalarAlgebra
