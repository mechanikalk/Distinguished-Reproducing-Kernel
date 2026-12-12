import CompactPrimeJacobian
import PrimeAKS
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Use the compact sign of the manuscript's normalized affine kernel, with
the common nonzero scalar removed. Restrict to the circle [1 : z/2 : 0]
and probe at [1 : 1/2 : 0]. The full complex response separates all modes.
This is a local statement about a specified chart and needs no global
positivity assumption on the reciprocal cubic kernel.
-/

noncomputable section
namespace CompactDualSpectrum.PrimeChart

def normalizedCompactKernel (u v : Tangent) : ℂ :=
  ((1 + (u.1 * star v.1 + u.2 * star v.2)) ^ 3)⁻¹

def modePoint (z : ℂ) := point (z / 2, 0)

def modeResponse (z : ℂ) : ℂ := normalizedCompactKernel (z / 2, 0) (1 / 2, 0)

theorem modePoint_injective : Function.Injective modePoint := by
  intro z w he
  rw [modePoint, modePoint, point, point, Projectivization.mk_eq_mk_iff'] at he
  obtain ⟨c, hc⟩ := he
  have h1 := congrArg Prod.fst hc
  change c * 1 = 1 at h1
  rw [mul_one] at h1
  rw [h1, one_smul] at hc
  simpa using congrArg (fun a : Homogeneous ↦ a.2.1) hc.symm

/-- This mode point is obtained by the project's homogeneous-coordinate
action on the compact dual, with inverse phase on the first coordinate. -/
theorem modePoint_action {z : ℂ} (hz : z ≠ 0) :
    Projectivization.map (multiplyFirst (z⁻¹)) (multiplyFirst_injective (inv_ne_zero hz))
      (modePoint 1) = modePoint z := by
  rw [modePoint, modePoint, map_point (inv_ne_zero hz)]
  simp [scale, div_eq_mul_inv]

theorem modeResponse_eq (z : ℂ) : modeResponse z = ((1 + z / 4) ^ 3)⁻¹ := by
  simp only [modeResponse, normalizedCompactKernel, star_div₀, star_one, star_ofNat,
    zero_mul, add_zero]
  congr 3
  ring

theorem modeResponse_den_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : 1 + z / 4 ≠ 0 := by
  intro h
  have he : z = -4 := by linear_combination 4 * h
  rw [he] at hz
  norm_num at hz

/-- The three possible branches of a cube root cannot alias this circle. -/
theorem modeResponse_inj {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    modeResponse z = modeResponse w ↔ z = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg modeResponse h⟩
  rw [modeResponse_eq, modeResponse_eq, inv_inj] at h
  have hfac : (z - w) * (48 + (12 * (z + w) + (z ^ 2 + z * w + w ^ 2))) = 0 := by
    linear_combination 64 * h
  rcases mul_eq_zero.mp hfac with he | he
  · exact sub_eq_zero.mp he
  have hzw : ‖z + w‖ ≤ 2 := (norm_add_le z w).trans (by rw [hz, hw]; norm_num)
  have hq : ‖z ^ 2 + z * w + w ^ 2‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_pow, norm_mul, norm_pow, hz, hw]
    norm_num
  have hc : ‖(48 : ℂ)‖ ≤ ‖12 * (z + w)‖ + ‖z ^ 2 + z * w + w ^ 2‖ := by
    calc
      _ = ‖12 * (z + w) + (z ^ 2 + z * w + w ^ 2)‖ := by
        rw [eq_neg_of_add_eq_zero_left he, norm_neg]
      _ ≤ _ := norm_add_le _ _
  rw [norm_mul] at hc
  norm_num at hc
  exfalso
  linarith

/-- The order predicate can be read directly from return times of the
compact kernel. This uses an arbitrary primitive root, before order search. -/
theorem kernel_order_iff {n r D : ℕ} (hr : 1 < r) (hc : n.Coprime r)
    {z : ℂ} (hz : IsPrimitiveRoot z r) :
    D < orderOf (n : ZMod r) ↔
      ∀ k : ℕ, 0 < k → k ≤ D → modeResponse (z ^ (n ^ k)) ≠ modeResponse z := by
  have hnorm := hz.norm'_eq_one (by omega)
  have he (k : ℕ) : modeResponse (z ^ (n ^ k)) = modeResponse z ↔
      orderOf (n : ZMod r) ∣ k := by
    rw [modeResponse_inj (by rw [norm_pow, hnorm, one_pow]) hnorm]
    simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero] using
      (frequency_orbit_eq_iff (i := k) (j := 0) hr hc hz)
  haveI : NeZero r := ⟨by omega⟩
  have hpos := ((ZMod.isUnit_iff_coprime n r).mpr hc).isOfFinOrder.orderOf_pos
  constructor
  · exact fun h k hk hkD heq ↦ h.not_ge ((Nat.le_of_dvd hk ((he k).mp heq)).trans hkD)
  · exact fun h ↦ lt_of_not_ge fun hle ↦ h _ hpos hle ((he _).mpr (dvd_refl _))

/-- For every input n > 1 the bounded search constructs a nonreturning
prefix for the actual compact response, even for composite n. -/
theorem aks_kernel_separation {n : ℕ} (hn : 1 < n)
    {z : ℂ} (hz : IsPrimitiveRoot z (aksOrder n)) :
    ∀ k : ℕ, 0 < k → k ≤ aksThreshold n →
      modeResponse (z ^ (n ^ k)) ≠ modeResponse z :=
  (kernel_order_iff (aksOrder_spec hn).1 (aksOrder_spec hn).2.2.1 hz).mp (aks_order_gt hn)

/-- Kernel nonreturn supplies the order hypothesis of the primality proof. -/
theorem prime_iff_shifts_of_kernel {n r : ℕ} (hn : 1 < n) (hr : 1 < r)
    (hsmall : ∀ d : ℕ, 2 ≤ d → d ≤ r → ¬ d ∣ n)
    (hfree : aksPowerFree n = true) {z : ℂ} (hz : IsPrimitiveRoot z r)
    (hkernel : ∀ k : ℕ, 0 < k → k ≤ aksThreshold n →
      modeResponse (z ^ (n ^ k)) ≠ modeResponse z) :
    n.Prime ↔ ∀ a < r, cyclicShiftLaw n r a := by
  have hp := Nat.minFac_prime hn.ne'
  have hmin : r < n.minFac := lt_of_not_ge (fun h ↦ hsmall _ hp.two_le h (Nat.minFac_dvd n))
  have hc := Nat.coprime_of_lt_minFac (by omega : r ≠ 0) hmin
  have ho := (kernel_order_iff hr hc hz).mpr hkernel
  exact prime_iff_cyclic_shifts hn (aks_bits_bound n) hr hsmall
    ((frequency_order_iff hn hr hc).mp ho)
    (fun _ hp hlt ↦ aksPowerFree_not_pow hp hlt hfree)

/-- An alternative end-to-end proof using the normalized compact kernel.
Here the actual Fourier response supplies the order inequality to the
counting proof. Complex evaluations remain entirely on the proof side. -/
theorem aksPrime_iff_via_kernel (n : ℕ) : aksPrime n = true ↔ n.Prime := by
  unfold aksPrime
  split
  · next hn =>
    obtain ⟨hr, _, _, _⟩ := aksOrder_spec hn
    haveI : NeZero (aksOrder n) := ⟨by omega⟩
    rw [Bool.and_eq_true, aksStage, Bool.and_eq_true, aksTrial_iff, Bool.or_eq_true,
      decide_eq_true_eq, aksShifts_iff]
    constructor
    · rintro ⟨hf, ht, hs⟩
      by_cases h : n.sqrt ≤ aksOrder n
      · rw [min_eq_right h] at ht
        exact Nat.prime_def_le_sqrt.mpr ⟨hn, ht⟩
      rw [min_eq_left (le_of_not_ge h)] at ht
      have hz := Complex.isPrimitiveRoot_exp (aksOrder n) (by omega)
      have hk := aks_kernel_separation hn hz
      exact (prime_iff_shifts_of_kernel hn hr ht hf hz hk).mpr (hs.resolve_left h)
    · intro hp
      exact ⟨aksPowerFree_prime hp,
        fun d hd hb ↦ (Nat.prime_def_le_sqrt.mp hp).2 d hd (le_trans hb (min_le_right _ _)),
        Or.inr (fun a _ ↦ cyclicShiftLaw_of_prime hp (aksOrder n) a)⟩
  · next hn => exact iff_of_false (by decide) (fun hp ↦ hn hp.one_lt)

end CompactDualSpectrum.PrimeChart

#print axioms CompactDualSpectrum.PrimeChart.modePoint_injective
#print axioms CompactDualSpectrum.PrimeChart.modePoint_action
#print axioms CompactDualSpectrum.PrimeChart.modeResponse_eq
#print axioms CompactDualSpectrum.PrimeChart.modeResponse_den_ne_zero
#print axioms CompactDualSpectrum.PrimeChart.modeResponse_inj
#print axioms CompactDualSpectrum.PrimeChart.kernel_order_iff
#print axioms CompactDualSpectrum.PrimeChart.aks_kernel_separation
#print axioms CompactDualSpectrum.PrimeChart.prime_iff_shifts_of_kernel
#print axioms CompactDualSpectrum.PrimeChart.aksPrime_iff_via_kernel
