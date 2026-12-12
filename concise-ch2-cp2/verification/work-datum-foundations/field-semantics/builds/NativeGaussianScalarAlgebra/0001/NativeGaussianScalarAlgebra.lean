import NativeGaussianRationalField

/-! Notation-compatible forms of the proved concrete conjugation laws. -/
namespace Concise.NativeGaussianScalarAlgebra
abbrev Scalar := NativeGaussianRational.Scalar
abbrev star := NativeGaussianRational.star

theorem star_zero : star (0 : Scalar) = 0 := NativeGaussianRational.star_zero
theorem star_one : star (1 : Scalar) = 1 := NativeGaussianRational.star_one
theorem star_neg (a : Scalar) : star (-a) = -star a := NativeGaussianRational.star_neg a
theorem star_add (a b : Scalar) : star (a+b) = star a + star b := NativeGaussianRational.star_add a b
theorem star_mul (a b : Scalar) : star (a*b) = star a * star b := NativeGaussianRational.star_mul a b
theorem star_involutive (a : Scalar) : star (star a) = a := NativeGaussianRational.star_involutive a
theorem star_int (a : Int) : star (a : Scalar) = a := NativeGaussianRational.star_int a

end Concise.NativeGaussianScalarAlgebra
