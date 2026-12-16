import NativeSamplingPositive

/-! One signed linear combination of seven diagonal and two origin
observations contradicts positivity. The same formula works for the
homogeneous quaternionic and the affine octonionic compact kernel. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeCubicObstruction
open NativeSampling
open NativeCompletedScalarAlgebra
universe u
variable {Ω : Type u}

def diagonal (a b c t : Scalar) := (a+2*t*c+t^2*b)^3
def marker (a b c t : Scalar) := a*(a+2*t*c+t^2*b)*(a+t*c)
def target (t : Scalar) := (1+t^2)^3

def even (d : Scalar → Scalar) (t : Scalar) := d t+d (-t)-2*d 0

/-- The weights cancel the fourth and sixth powers of t. -/
def combination (r s d₀ d₁ e₁ d₂ e₂ d₃ e₃ : Scalar) : Scalar :=
  1080*(r+s-2*d₀) -
    (270*(d₁+e₁-2*d₀)-27*(d₂+e₂-2*d₀)+2*(d₃+e₃-2*d₀))

theorem even_diagonal (a b c t : Scalar) :
    even (diagonal a b c) t =
      (6*a^2*b+24*a*c^2)*t^2 + (6*a*b^2+24*b*c^2)*t^4 + 2*b^3*t^6 := by
  unfold even diagonal
  grind only

theorem extract (a b c : Scalar) :
    270*even (diagonal a b c) 1-27*even (diagonal a b c) 2+2*even (diagonal a b c) 3 =
      180*(6*a^2*b+24*a*c^2) := by
  rw [even_diagonal,even_diagonal,even_diagonal]
  grind only

theorem pointwise (a b c : Scalar) :
    let d := diagonal a b c
    combination (marker a b c 1) (marker a b c (-1)) (d 0)
      (d 1) (d (-1)) (d 2) (d (-2)) (d 3) (d (-3))=1080*(a*a*b) := by
  dsimp only [combination]
  have he := extract a b c
  unfold even at he
  rw [he]
  unfold diagonal marker
  grind only

theorem proposed :
    combination 1 1 (target 0) (target 1) (target (-1)) (target 2)
      (target (-2)) (target 3) (target (-3))= -1080 := by
  unfold target combination
  grind only

theorem test_eval (S : Sampling Ω) (A B C : Ω → Scalar)
    (hr : S.eval (fun x => marker (A x) (B x) (C x) 1) 1)
    (hs : S.eval (fun x => marker (A x) (B x) (C x) (-1)) 1)
    (hd : ∀ t, star t=t → S.eval (fun x => diagonal (A x) (B x) (C x) t) (target t)) :
    S.eval (fun x => 1080*(A x*A x*B x)) (-1080) := by
  have hn (t : Scalar) (ht : star t=t) : star (-t)= -t := by rw [star_neg,ht]
  have h₂ : star (2 : Scalar)=2 := NativeCauchyScalars.star_nat 2
  have h₃ : star (3 : Scalar)=3 := NativeCauchyScalars.star_nat 3
  have z := S.scale 2 (hd 0 star_zero)
  have hp := S.scale 1080 (S.sub (S.add hr hs) z)
  have w (t : Scalar) (ht : star t=t) := S.sub (S.add (hd t ht) (hd (-t) (hn t ht))) z
  have he := S.add (S.sub (S.scale 270 (w 1 star_one)) (S.scale 27 (w 2 h₂)))
    (S.scale 2 (w 3 h₃))
  exact S.congr (S.sub hp he) (fun x => pointwise (A x) (B x) (C x)) proposed

theorem no_cubic (S : Sampling Ω) (A B C : Ω → Scalar)
    (ha : ∀ x, Nonneg (A x)) (hb : ∀ x, Nonneg (B x))
    (h : ∀ t : Scalar, star t=t →
      S.eval (fun x => A x*(A x+2*t*C x+t^2*B x)*(A x+t*C x)) 1 ∧
      S.eval (fun x => (A x+2*t*C x+t^2*B x)^3) ((1+t^2)^3)) : False := by
  have he := test_eval S A B C (h 1 star_one).1
    (h (-1) (by rw [star_neg,star_one])).1 (fun t ht => (h t ht).2)
  have hc : (1080 : Scalar)⁻¹*1080=1 :=
    NativeCauchyScalarInverse.inverse_mul_cancel _
      (NativeCauchyScalars.cast_nat_ne_zero (n:=1080) (by decide))
  have hi : S.eval (fun x => A x*A x*B x) (-1) :=
    S.congr (S.scale (1080 : Scalar)⁻¹ he) (by intro; grind only) (by grind only)
  exact nonneg_not_neg_one (S.positive hi (fun x => ((ha x).mul (ha x)).mul (hb x)))

end Concise.NativeCubicObstruction
