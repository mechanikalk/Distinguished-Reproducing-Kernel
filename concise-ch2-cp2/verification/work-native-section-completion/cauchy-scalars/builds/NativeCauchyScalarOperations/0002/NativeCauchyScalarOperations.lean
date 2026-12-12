import NativeCauchyScalars

/-! Termwise scalar operations preserve the actual Cauchy sequences and their
vanishing-difference equivalence. Multiplication uses proved sequence bounds. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeCauchyScalars
open NativeGaussianRational (Scalar norm norm_nonneg star)
open NativeHyperbolicRemainderBounds (norm_neg norm_mul)
open NativeHyperbolicFiniteLimits (norm_add_le)

theorem norm_neg_sub (a b : Scalar) : norm (-a- -b)=norm (a-b) := by
  have h : -a- -b=-(a-b) := by grind
  rw [h,norm_neg]

theorem norm_star_sub (a b : Scalar) : norm (star a-star b)=norm (a-b) := by
  have h : star (a-b)=star a-star b := by
    change star (NativeGaussianRational.add a (NativeGaussianRational.neg b)) = _
    rw [NativeGaussianRational.star_add,NativeGaussianRational.star_neg]
    rfl
  rw [←h,NativeGaussianRational.norm_star]

theorem equivalent_neg {f g : Seq} (h : Equivalent f g) : Equivalent (fun n => -f n) (fun n => -g n) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := h epsilon he
  exact ⟨N,fun n hn => by rw [norm_neg_sub]; exact hN n hn⟩

theorem equivalent_star {f g : Seq} (h : Equivalent f g) : Equivalent (fun n => star (f n)) (fun n => star (g n)) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := h epsilon he
  exact ⟨N,fun n hn => by rw [norm_star_sub]; exact hN n hn⟩

theorem equivalent_add {f g h k : Seq} (hfg : Equivalent f g) (hhk : Equivalent h k) :
    Equivalent (fun n => f n+h n) (fun n => g n+k n) := by
  intro epsilon he
  have hd : 0 < epsilon/8 := by grind
  obtain ⟨N,hN⟩ := hfg (epsilon/8) hd
  obtain ⟨M,hM⟩ := hhk (epsilon/8) hd
  refine ⟨N+M,fun n hn => ?_⟩
  have hf := hN n (by omega)
  have hg := hM n (by omega)
  have ht := norm_add_le (f n-g n) (h n-k n)
  have hx : f n+h n-(g n+k n)=(f n-g n)+(h n-k n) := by grind
  rw [hx]
  grind

theorem cauchy_neg {f : Seq} (hf : Cauchy f) : Cauchy (fun n => -f n) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := hf epsilon he
  exact ⟨N,fun m n hm hn => by rw [norm_neg_sub]; exact hN m n hm hn⟩

theorem cauchy_star {f : Seq} (hf : Cauchy f) : Cauchy (fun n => star (f n)) := by
  intro epsilon he
  obtain ⟨N,hN⟩ := hf epsilon he
  exact ⟨N,fun m n hm hn => by rw [norm_star_sub]; exact hN m n hm hn⟩

theorem cauchy_add {f g : Seq} (hf : Cauchy f) (hg : Cauchy g) : Cauchy (fun n => f n+g n) := by
  intro epsilon he
  have hd : 0 < epsilon/8 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/8) hd
  obtain ⟨M,hM⟩ := hg (epsilon/8) hd
  refine ⟨N+M,fun m n hm hn => ?_⟩
  have hff := hN m n (by omega) (by omega)
  have hgg := hM m n (by omega) (by omega)
  have ht := norm_add_le (f m-f n) (g m-g n)
  have hx : f m+g m-(f n+g n)=(f m-f n)+(g m-g n) := by grind
  rw [hx]
  grind

theorem norm_product_difference (a b c d : Scalar) :
    norm (a*b-c*d) ≤ 3*(norm a*norm (b-d)+norm (a-c)*norm d) := by
  have hx : a*b-c*d=a*(b-d)+(a-c)*d := by grind
  rw [hx]
  have h := norm_add_le (a*(b-d)) ((a-c)*d)
  simpa only [norm_mul] using h

def productTolerance (epsilon B C : Rat) : Rat := epsilon/(8*(B+C+1))

theorem productTolerance_positive (epsilon B C : Rat) (he : 0<epsilon) (hB : 0<B) (hC : 0<C) :
    0 < productTolerance epsilon B C := by
  exact Rat.mul_pos he (Rat.inv_pos.mpr (show 0<8*(B+C+1) by grind))

theorem product_difference_small (a b c d : Scalar) (epsilon B C : Rat)
    (he : 0<epsilon) (hB : 0<B) (hC : 0<C)
    (ha : norm a ≤ B) (hd : norm d ≤ C)
    (hac : norm (a-c) < productTolerance epsilon B C)
    (hbd : norm (b-d) < productTolerance epsilon B C) : norm (a*b-c*d) < epsilon := by
  have ht := norm_product_difference a b c d
  have hp := productTolerance_positive epsilon B C he hB hC
  have h1 := Rat.mul_le_mul_of_nonneg_right ha (norm_nonneg (b-d))
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hbd) (Rat.le_of_lt hB)
  have h3 := Rat.mul_le_mul_of_nonneg_left hd (norm_nonneg (a-c))
  have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hac) (Rat.le_of_lt hC)
  have hs := Rat.mul_lt_mul_of_pos_right (show 3*(B+C)<8*(B+C+1) by grind) hp
  have hc : 8*(B+C+1)*productTolerance epsilon B C=epsilon := by unfold productTolerance; grind
  rw [hc] at hs
  grind

theorem cauchy_mul {f g : Seq} (hf : Cauchy f) (hg : Cauchy g) : Cauchy (fun n => f n*g n) := by
  obtain ⟨B,hB,hfB⟩ := cauchy_bounded hf
  obtain ⟨C,hC,hgC⟩ := cauchy_bounded hg
  intro epsilon he
  have hp := productTolerance_positive epsilon B C he hB hC
  obtain ⟨N,hN⟩ := hf _ hp
  obtain ⟨M,hM⟩ := hg _ hp
  refine ⟨N+M,fun m n hm hn => ?_⟩
  exact product_difference_small (f m) (g m) (f n) (g n) epsilon B C he hB hC
    (hfB m) (hgC n) (hN m n (by omega) (by omega)) (hM m n (by omega) (by omega))

theorem equivalent_mul {f g h k : Seq} (hf : Cauchy f) (hk : Cauchy k)
    (hfg : Equivalent f g) (hhk : Equivalent h k) :
    Equivalent (fun n => f n*h n) (fun n => g n*k n) := by
  obtain ⟨B,hB,hfB⟩ := cauchy_bounded hf
  obtain ⟨C,hC,hkC⟩ := cauchy_bounded hk
  intro epsilon he
  have hp := productTolerance_positive epsilon B C he hB hC
  obtain ⟨N,hN⟩ := hfg _ hp
  obtain ⟨M,hM⟩ := hhk _ hp
  refine ⟨N+M,fun n hn => ?_⟩
  exact product_difference_small (f n) (h n) (g n) (k n) epsilon B C he hB hC
    (hfB n) (hkC n) (hN n (by omega)) (hM n (by omega))

end Concise.NativeCauchyScalars
