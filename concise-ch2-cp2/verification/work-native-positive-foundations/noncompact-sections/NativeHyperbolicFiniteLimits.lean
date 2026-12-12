import NativeHyperbolicFiniteGram
import NativeHyperbolicRemainderBounds

/-! Elementary rational squared-norm limits for finite Gram expressions.
No topology, real completion or infinite-dimensional space is imported.
These closure lemmas are used with the separately proved exact kernel error. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicFiniteLimits
open NativeGaussianRational (Scalar ofRat norm square_nonneg)

def Converges (f : Nat → Scalar) (a : Scalar) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat, ∀ n, N ≤ n → norm (f n - a) < epsilon

theorem converges_constant (a : Scalar) : Converges (fun _ => a) a := by
  intro epsilon he
  refine ⟨0, fun _ _ => ?_⟩
  have h : a-a = 0 := by grind
  rw [h, NativeHyperbolicRemainderBounds.norm_zero]
  exact he

theorem norm_add_le (a b : Scalar) : norm (a+b) ≤ 3*(norm a+norm b) := by
  have h := NativeHyperbolicRemainderBounds.norm_three_le a b 0
  have ha : a+b+0 = a+b := by grind
  rw [ha, NativeHyperbolicRemainderBounds.norm_zero] at h
  grind

theorem converges_add {f g : Nat → Scalar} {a b : Scalar}
    (hf : Converges f a) (hg : Converges g b) : Converges (fun n => f n + g n) (a+b) := by
  intro epsilon he
  have hd : 0 < epsilon/8 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/8) hd
  obtain ⟨M,hM⟩ := hg (epsilon/8) hd
  refine ⟨N+M, fun n hn => ?_⟩
  have hfn := hN n (by omega)
  have hgn := hM n (by omega)
  have h := norm_add_le (f n-a) (g n-b)
  have hx : f n + g n - (a+b) = (f n-a)+(g n-b) := by grind
  rw [hx]
  grind

theorem converges_scale {f : Nat → Scalar} {a : Scalar}
    (hf : Converges f a) (s : Scalar) : Converges (fun n => s * f n) (s*a) := by
  intro epsilon he
  have hs := NativeGaussianRational.norm_nonneg s
  have hm : 0 < norm s + 1 := by grind
  have hi : 0 < (norm s + 1)⁻¹ := Rat.inv_pos.mpr hm
  have hd : 0 < epsilon / (norm s+1) := Rat.mul_pos he hi
  obtain ⟨N,hN⟩ := hf (epsilon/(norm s+1)) hd
  refine ⟨N, fun n hn => ?_⟩
  have hfN := hN n hn
  have hscale := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hfN) hs
  have hstrict := Rat.mul_lt_mul_of_pos_right (show norm s < norm s+1 by grind) hd
  have hc : (norm s+1) * (epsilon/(norm s+1)) = epsilon := by grind
  rw [hc] at hstrict
  have hx : s*f n-s*a = s*(f n-a) := by grind
  rw [hx, NativeHyperbolicRemainderBounds.norm_mul]
  grind

theorem square_positive (q : Rat) (hq : q ≠ 0) : 0 < q*q := by
  apply Rat.lt_of_le_of_ne (square_nonneg q)
  intro h
  exact (Rat.mul_eq_zero.mp h.symm).elim hq hq

/-- Nonnegative real values are closed under this elementary limit notion.
The proof excludes nonzero imaginary part and negative real part directly. -/
theorem nonnegative_real_limit {f : Nat → Scalar} {a : Scalar}
    (hf : Converges f a) (hp : ∀ n, ∃ e : Rat, 0 ≤ e ∧ f n = ofRat e) :
    ∃ e : Rat, 0 ≤ e ∧ a = ofRat e := by
  have him : a.im = 0 := by
    by_cases hz : a.im = 0
    · exact hz
    · have hs : 0 < a.im*a.im := square_positive a.im hz
      obtain ⟨N,hN⟩ := hf (a.im*a.im) hs
      have ht := hN N (Nat.le_refl N)
      obtain ⟨e,_,he⟩ := hp N
      rw [he] at ht
      have hd := square_nonneg (e-a.re)
      change (e + -a.re)*(e + -a.re)+(0 + -a.im)*(0 + -a.im) < a.im*a.im at ht
      grind
  have hre : 0 ≤ a.re := by
    by_cases hz : 0 ≤ a.re
    · exact hz
    · have hr : a.re < 0 := by grind
      have hs : 0 < a.re*a.re := square_positive a.re (by grind)
      obtain ⟨N,hN⟩ := hf (a.re*a.re) hs
      have ht := hN N (Nat.le_refl N)
      obtain ⟨e,he,hev⟩ := hp N
      rw [hev] at ht
      have he2 := square_nonneg e
      have hm := Rat.mul_nonneg he (show 0 ≤ -a.re by grind)
      change (e + -a.re)*(e + -a.re)+(0 + -a.im)*(0 + -a.im) < a.re*a.re at ht
      rw [him] at ht
      grind
  refine ⟨a.re,hre,?_⟩
  apply Scalar.ext
  · rfl
  · exact him

end Concise.NativeHyperbolicFiniteLimits
