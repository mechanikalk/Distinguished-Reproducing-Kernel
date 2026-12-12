import NativePolarReciprocal
import NativePolarCoordinates

/-! For the compact sign, the Gram determinant on finite readings
is the sum of the squared norms of the two coordinate differences
and the remaining minor. Thus equality of the limiting products
forces agreement of each coordinate sequence. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Grid Quadrance)
open NativeCauchyScalars (Sequence Equivalent sequenceMul sequenceAdd sequenceStar sequenceConstant)
open NativeGaussianRational (Scalar norm star ofRat norm_nonneg)

private def form (a b c d : Scalar) := 1 + (a * star c + b * star d)

private theorem gram (a b c d : Scalar) :
    form a b a b * form c d c d - form a b c d * star (form a b c d) =
      ofRat (norm (a-c) + norm (b-d) + norm (a*d-b*c)) := by
  have sa (x y : Scalar) : star (x+y) = star x + star y := NativeGaussianRational.star_add x y
  have sm (x y : Scalar) : star (x*y) = star x * star y := NativeGaussianRational.star_mul x y
  have ss (x y : Scalar) : star (x-y) = star x - star y := by
    change star (x + -y) = star x + -(star y)
    exact (sa x (-y)).trans (congrArg (star x + ·) (NativeGaussianRational.star_neg y))
  have so : star 1 = 1 := NativeGaussianRational.star_one
  have sq (x : Scalar) : x * star x = ofRat (norm x) :=
    (NativeGaussianRational.mul_comm x _).trans (NativeGaussianRational.star_mul_self x)
  calc
    _ = (a-c)*star (a-c) + (b-d)*star (b-d) +
        (a*d-b*c)*star (a*d-b*c) := by
      simp only [form,sa,sm,ss,so,NativeGaussianRational.star_involutive]
      grind only
    _ = _ := by
      rw [sq,sq,sq]
      apply Scalar.ext
      · rfl
      · change (0 : Rat)+0+0=0
        decide

private theorem gram_small (a b c d : Scalar) {ε : Rat} (he : 0 < ε)
    (small : norm (form a b a b * form c d c d - form a b c d * star (form a b c d)) < ε*ε) :
    norm (a-c) < ε ∧ norm (b-d) < ε := by
  rw [gram] at small
  let s := norm (a-c) + norm (b-d) + norm (a*d-b*c)
  change s*s+0*0 < ε*ε at small
  have lt : s < ε := by
    apply Classical.byContradiction
    intro bad
    have es : ε ≤ s := by grind only
    have le := Rat.mul_le_mul_of_nonneg_right es (Rat.le_of_lt he)
    have le' := Rat.mul_le_mul_of_nonneg_left es (Rat.le_trans (Rat.le_of_lt he) es)
    grind only
  have ha := norm_nonneg (a-c)
  have hb := norm_nonneg (b-d)
  have hd := norm_nonneg (a*d-b*c)
  unfold s at lt
  grind only

end Concise.NativeIncidenceDiagram.LocalBook.Three
