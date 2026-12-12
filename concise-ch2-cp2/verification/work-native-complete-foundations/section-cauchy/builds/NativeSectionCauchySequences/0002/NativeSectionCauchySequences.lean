import NativeSectionEnergy

/-! Energy-Cauchy sequences of the actual native finite sections. Evaluation
and pairing sequences are proved scalar-Cauchy using the derived estimates. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCauchy
open NativeGaussianRational (Scalar norm norm_nonneg)
open NativeHyperbolicSectionCarrier (Section BallPoint)
open NativeHyperbolicSectionPairing (pairing)

abbrev Seq := Nat → Section

def Cauchy (f : Seq) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ m n : Nat, N ≤ m → N ≤ n → energy (diff (f m) (f n)) < epsilon

def Equivalent (f g : Seq) : Prop :=
  ∀ epsilon : Rat, 0 < epsilon → ∃ N : Nat,
    ∀ n : Nat, N ≤ n → energy (diff (f n) (g n)) < epsilon

def constant (a : Section) : Seq := fun _ => a

theorem constant_cauchy (a : Section) : Cauchy (constant a) := by
  intro epsilon he
  exact ⟨0,fun _ _ _ _ => by simpa only [constant,diff_self,energy_zero] using he⟩

theorem equivalent_refl (f : Seq) : Equivalent f f := by
  intro epsilon he
  exact ⟨0,fun _ _ => by rw [diff_self,energy_zero]; exact he⟩

theorem equivalent_symm {f g : Seq} (h : Equivalent f g) : Equivalent g f := by
  intro epsilon he
  obtain ⟨N,hN⟩ := h epsilon he
  exact ⟨N,fun n hn => by rw [energy_reverse]; exact hN n hn⟩

theorem equivalent_trans {f g h : Seq} (hfg : Equivalent f g) (hgh : Equivalent g h) :
    Equivalent f h := by
  intro epsilon he
  have hd : 0 < epsilon/8 := by grind
  obtain ⟨N,hN⟩ := hfg (epsilon/8) hd
  obtain ⟨M,hM⟩ := hgh (epsilon/8) hd
  refine ⟨N+M,fun n hn => ?_⟩
  have hf := hN n (by omega)
  have hg := hM n (by omega)
  have ht := energy_triangle (f n) (g n) (h n)
  grind

theorem equivalent_of_equal {f g : Seq} (h : f=g) : Equivalent f g := by
  subst g
  exact equivalent_refl f

theorem constant_equivalent_iff (a b : Section) : Equivalent (constant a) (constant b) ↔ a=b := by
  constructor
  · intro h
    have hz : energy (diff a b)=0 := by
      by_cases hz : energy (diff a b)=0
      · exact hz
      · have hp : 0 < energy (diff a b) := Rat.lt_of_le_of_ne (energy_nonneg _) (Ne.symm hz)
        obtain ⟨N,hN⟩ := h (energy (diff a b)) hp
        exact False.elim (Rat.lt_irrefl (hN N (Nat.le_refl N)))
    exact (diff_eq_zero_iff a b).mp ((energy_zero_iff _).mp hz)
  · intro h
    subst b
    exact equivalent_refl _

theorem cauchy_of_equivalent {f g : Seq} (hf : Cauchy f) (hfg : Equivalent f g) : Cauchy g := by
  intro epsilon he
  have hd : 0 < epsilon/16 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/16) hd
  obtain ⟨M,hM⟩ := hfg (epsilon/16) hd
  refine ⟨N+M,fun m n hm hn => ?_⟩
  have hfm := hM m (by omega)
  have hfn := hM n (by omega)
  have hff := hN m n (by omega) (by omega)
  have ht := energy_triangle (g m) (f m) (g n)
  have hu := energy_triangle (f m) (f n) (g n)
  rw [energy_reverse (g m) (f m)] at ht
  grind

theorem cauchy_add {f g : Seq} (hf : Cauchy f) (hg : Cauchy g) :
    Cauchy (fun n => NativeHyperbolicSectionCarrier.add (f n) (g n)) := by
  intro epsilon he
  have hd : 0 < epsilon/8 := by grind
  obtain ⟨N,hN⟩ := hf (epsilon/8) hd
  obtain ⟨M,hM⟩ := hg (epsilon/8) hd
  refine ⟨N+M,fun m n hm hn => ?_⟩
  have ha := hN m n (by omega) (by omega)
  have hb := hM m n (by omega) (by omega)
  rw [diff_add]
  have h := energy_add_le (diff (f m) (f n)) (diff (g m) (g n))
  grind

theorem equivalent_add {f g h k : Seq} (hfg : Equivalent f g) (hhk : Equivalent h k) :
    Equivalent (fun n => NativeHyperbolicSectionCarrier.add (f n) (h n))
      (fun n => NativeHyperbolicSectionCarrier.add (g n) (k n)) := by
  intro epsilon he
  have hd : 0 < epsilon/8 := by grind
  obtain ⟨N,hN⟩ := hfg (epsilon/8) hd
  obtain ⟨M,hM⟩ := hhk (epsilon/8) hd
  refine ⟨N+M,fun n hn => ?_⟩
  have ha := hN n (by omega)
  have hb := hM n (by omega)
  rw [diff_add]
  have h := energy_add_le (diff (f n) (g n)) (diff (h n) (k n))
  grind

theorem tolerance_positive (epsilon C : Rat) (he : 0<epsilon) (hC : 0≤C) :
    0<epsilon/(C+1) := by
  exact (Rat.lt_div_iff (show 0<C+1 by grind)).mpr (by grind)

theorem scaled_small (e C epsilon : Rat) (he : 0≤e) (hC : 0≤C)
    (h : e<epsilon/(C+1)) : C*e<epsilon := by
  have ht := (Rat.lt_div_iff (show 0<C+1 by grind)).mp h
  grind

theorem cauchy_scale (s : Scalar) {f : Seq} (hf : Cauchy f) :
    Cauchy (fun n => NativeHyperbolicSectionCarrier.scale s (f n)) := by
  intro epsilon he
  have hs := norm_nonneg s
  have hd := tolerance_positive epsilon (norm s) he hs
  obtain ⟨N,hN⟩ := hf _ hd
  refine ⟨N,fun m n hm hn => ?_⟩
  have h := hN m n hm hn
  have hz := energy_nonneg (diff (f m) (f n))
  rw [diff_scale,energy_scale]
  exact scaled_small _ _ _ hz hs h

theorem equivalent_scale (s : Scalar) {f g : Seq} (hfg : Equivalent f g) :
    Equivalent (fun n => NativeHyperbolicSectionCarrier.scale s (f n))
      (fun n => NativeHyperbolicSectionCarrier.scale s (g n)) := by
  intro epsilon he
  have hs := norm_nonneg s
  have hd := tolerance_positive epsilon (norm s) he hs
  obtain ⟨N,hN⟩ := hfg _ hd
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  have hz := energy_nonneg (diff (f n) (g n))
  rw [diff_scale,energy_scale]
  exact scaled_small _ _ _ hz hs h

theorem cauchy_neg {f : Seq} (hf : Cauchy f) :
    Cauchy (fun n => NativeHyperbolicSectionCarrier.neg (f n)) := cauchy_scale (-1) hf

theorem equivalent_neg {f g : Seq} (hfg : Equivalent f g) :
    Equivalent (fun n => NativeHyperbolicSectionCarrier.neg (f n))
      (fun n => NativeHyperbolicSectionCarrier.neg (g n)) := equivalent_scale (-1) hfg

theorem cauchy_eventually_bounded {f : Seq} (hf : Cauchy f) :
    ∃ B : Rat, 0 < B ∧ ∃ N : Nat, ∀ n, N ≤ n → energy (f n) ≤ B := by
  obtain ⟨N,hN⟩ := hf 1 (by decide)
  refine ⟨2*(1+energy (f N)),?_,N,fun n hn => ?_⟩
  · have h := energy_nonneg (f N)
    grind
  · have h := hN n N hn (Nat.le_refl N)
    have ht := energy_triangle (f n) (f N) NativeHyperbolicSectionCarrier.zero
    rw [diff_zero,diff_zero] at ht
    grind

theorem evaluation_cauchy {f : Seq} (hf : Cauchy f) (z : BallPoint) :
    NativeCauchyScalars.Cauchy (fun n => NativeHyperbolicSectionCarrier.evaluate (f n) z) := by
  intro epsilon he
  have hb := energy_nonneg (NativeHyperbolicSectionCarrier.coherent z)
  have hd := tolerance_positive epsilon (energy (NativeHyperbolicSectionCarrier.coherent z)) he hb
  obtain ⟨N,hN⟩ := hf _ hd
  refine ⟨N,fun m n hm hn => ?_⟩
  have h := hN m n hm hn
  have ht := evaluation_energy_bound (diff (f m) (f n)) z
  rw [evaluate_diff] at ht
  have hz := energy_nonneg (diff (f m) (f n))
  exact Rat.lt_of_le_of_lt ht (scaled_small _ _ _ hz hb h)

theorem evaluation_equivalent {f g : Seq} (hfg : Equivalent f g) (z : BallPoint) :
    NativeCauchyScalars.Equivalent (fun n => NativeHyperbolicSectionCarrier.evaluate (f n) z)
      (fun n => NativeHyperbolicSectionCarrier.evaluate (g n) z) := by
  intro epsilon he
  have hb := energy_nonneg (NativeHyperbolicSectionCarrier.coherent z)
  have hd := tolerance_positive epsilon (energy (NativeHyperbolicSectionCarrier.coherent z)) he hb
  obtain ⟨N,hN⟩ := hfg _ hd
  refine ⟨N,fun n hn => ?_⟩
  have h := hN n hn
  have ht := evaluation_energy_bound (diff (f n) (g n)) z
  rw [evaluate_diff] at ht
  have hz := energy_nonneg (diff (f n) (g n))
  exact Rat.lt_of_le_of_lt ht (scaled_small _ _ _ hz hb h)

theorem pairing_difference (a b c d : Section) :
    pairing a b-pairing c d=pairing (diff a c) b+pairing c (diff b d) := by
  rw [pairing_diff_left,pairing_diff_right]
  grind

theorem pairing_difference_bound (a b c d : Section) :
    norm (pairing a b-pairing c d) ≤
      3*(energy (diff a c)*energy b+energy c*energy (diff b d)) := by
  rw [pairing_difference]
  have ht := NativeHyperbolicFiniteLimits.norm_add_le (pairing (diff a c) b) (pairing c (diff b d))
  have h1 := pairing_energy_bound (diff a c) b
  have h2 := pairing_energy_bound c (diff b d)
  grind

theorem pairing_difference_small (a b c d : Section) (epsilon B C : Rat)
    (he : 0<epsilon) (hB : 0<B) (hC : 0<C)
    (hc : energy c≤B) (hb : energy b≤C)
    (hac : energy (diff a c)<epsilon/(8*(B+C+1)))
    (hbd : energy (diff b d)<epsilon/(8*(B+C+1))) :
    norm (pairing a b-pairing c d)<epsilon := by
  have ht := pairing_difference_bound a b c d
  have hp := NativeCauchyScalars.productTolerance_positive epsilon B C he hB hC
  have h1 := Rat.mul_le_mul_of_nonneg_left hb (energy_nonneg (diff a c))
  have h2 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hac) (Rat.le_of_lt hC)
  have h3 := Rat.mul_le_mul_of_nonneg_right hc (energy_nonneg (diff b d))
  have h4 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hbd) (Rat.le_of_lt hB)
  have hs := Rat.mul_lt_mul_of_pos_right (show 3*(B+C)<8*(B+C+1) by grind) hp
  have hcancel : 8*(B+C+1)*NativeCauchyScalars.productTolerance epsilon B C=epsilon := by
    unfold NativeCauchyScalars.productTolerance
    grind
  rw [hcancel] at hs
  change 3*(B+C)*(epsilon/(8*(B+C+1)))<epsilon at hs
  grind

theorem pairing_cauchy {f g : Seq} (hf : Cauchy f) (hg : Cauchy g) :
    NativeCauchyScalars.Cauchy (fun n => pairing (f n) (g n)) := by
  obtain ⟨B,hB,N,hN⟩ := cauchy_eventually_bounded hf
  obtain ⟨C,hC,M,hM⟩ := cauchy_eventually_bounded hg
  intro epsilon he
  have hd := NativeCauchyScalars.productTolerance_positive epsilon B C he hB hC
  obtain ⟨P,hP⟩ := hf _ hd
  obtain ⟨Q,hQ⟩ := hg _ hd
  refine ⟨N+M+P+Q,fun m n hm hn => ?_⟩
  have hbn := hN n (by omega)
  have hcm := hM m (by omega)
  have hfm := hP m n (by omega) (by omega)
  have hgm := hQ m n (by omega) (by omega)
  exact pairing_difference_small _ _ _ _ epsilon B C he hB hC hbn hcm hfm hgm

theorem pairing_equivalent {f g h k : Seq} (hh : Cauchy h) (hg : Cauchy g)
    (hfh : Equivalent f h) (hgk : Equivalent g k) :
    NativeCauchyScalars.Equivalent (fun n => pairing (f n) (g n)) (fun n => pairing (h n) (k n)) := by
  obtain ⟨B,hB,N,hN⟩ := cauchy_eventually_bounded hh
  obtain ⟨C,hC,M,hM⟩ := cauchy_eventually_bounded hg
  intro epsilon he
  have hd := NativeCauchyScalars.productTolerance_positive epsilon B C he hB hC
  obtain ⟨P,hP⟩ := hfh _ hd
  obtain ⟨Q,hQ⟩ := hgk _ hd
  refine ⟨N+M+P+Q,fun n hn => ?_⟩
  have hbn := hN n (by omega)
  have hcn := hM n (by omega)
  have hfn := hP n (by omega)
  have hgn := hQ n (by omega)
  exact pairing_difference_small _ _ _ _ epsilon B C he hB hC hbn hcn hfn hgn

end Concise.NativeSectionCauchy
