import GaussianPrimePowerTail
import PrimeWindowMellin
import TiltedPacketHeight
import Mathlib.NumberTheory.LSeries.Nonvanishing

noncomputable section
namespace CompactDualSpectrum.FloorIteration

/-- Nontrivial zeros of the actual Gaussian zeta product. -/
def GaussianStripZero (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ riemannZeta s *
    DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s = 0

/-- All strip zeros through ordinate H lie on the critical line. -/
def HeightFloor (H : ℝ) : Prop :=
  ∀ s : ℂ, GaussianStripZero s → |s.im| ≤ H → s.re = 1/2

/-- The endpoint ordinate is assigned to the high-frequency estimate. -/
def OpenHeightFloor (H : ℝ) : Prop :=
  ∀ s : ℂ, GaussianStripZero s → |s.im| < H → s.re = 1/2

theorem HeightFloor.toOpen {H : ℝ} (h : HeightFloor H) : OpenHeightFloor H :=
  fun s hs hy ↦ h s hs hy.le

def height (n : ℕ) : ℝ := (2 : ℝ)^(24+n)
def bits (n : ℕ) : ℕ := 2*n^2 + 76*n + 712
def reach (n : ℕ) : ℝ := (2 : ℝ)^(2 * bits n)

/-- The signed difference of the two arithmetic prime-power sums. -/
def gaussianDifference (W : ℝ → ℂ) (x : ℝ) : ℂ :=
  let P := normWindowSum (fun n ↦ (gaussianMangoldt n : ℂ)) W
  2 * P x - P (2*x)

def WindowBound (W : ℝ → ℂ) (n : ℕ) : Prop :=
  ∀ x : ℝ, 4 ≤ x → x ≤ reach n → ‖gaussianDifference W x‖ ≤ 10282 * Real.sqrt x

/-- An off-line zero in the next slab must produce a strict violation on the
already accessible scale interval. This is the inverse arithmetic hypothesis. -/
def DetectsNextSlab (W : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ), HeightFloor (height n) → ∀ s : ℂ, GaussianStripZero s →
    height n < |s.im| → |s.im| ≤ height (n+1) → s.re ≠ 1/2 →
    ∃ x : ℝ, 4 ≤ x ∧ x ≤ reach n ∧ 10282 * Real.sqrt x < ‖gaussianDifference W x‖

/-- At each doubled cutoff the original infinite tilted-box product supplies
its optimized suppression power. The first stage has exponent 712. -/
theorem stage_packet_bound (n : ℕ) (z : ℂ) (hσ : |z.re| ≤ 1/2)
    (hγ : height n ≤ |z.im|) :
    ‖CompactDualHeight.boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^bits n * |z.im|^2) := by
  apply CompactDualHeight.boxResponse_sq_le_at_height (19+n) (24+n) (bits n) z (by omega) hσ hγ
  rw [show 4*(19+n)-2 = 74+4*n by omega]
  unfold bits
  ring

/-- The separated Gaussian explicit-formula summand for a zero occurrence. -/
def zeroTerm (s : ℂ) (x : ℝ) : ℂ :=
  ((2 : ℂ)^s - 2) * CompactDualHeight.boxResponse (s-1/2)^2 * (x : ℂ)^s

section ZeroExpansion

variable {ι : Type*} {W : ℝ → ℂ}
    (ρ : ι → ℂ) (hρ : ∀ i, GaussianStripZero (ρ i))
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hmass : ∑' i, w i ≤ 5/2)
    (hline : ∀ i, (ρ i).re = 1/2 → ‖CompactDualHeight.boxResponse (ρ i-1/2)‖^2 ≤ 1028*w i)
    (hweight : ∀ i, 1 ≤ |(ρ i).im| → 1 / |(ρ i).im|^2 ≤ 5*w i)
    (hformula : ∀ x : ℝ, 4 ≤ x → ‖gaussianDifference W x - ∑' i, zeroTerm (ρ i) x‖ ≤ 15/x)
include hρ hw hs hmass hline hweight hformula

/-- A floor at a real height H and b bits of packet suppression yield
the signed bound through 2^(2b). The zero expansion and its mass and
remainder estimates are explicit inputs, with zeros indexed by occurrence. -/
theorem forward_from_packet_bound {H : ℝ} {b : ℕ} (hone : 1 ≤ H)
    (hpacket : ∀ z : ℂ, |z.re| ≤ 1/2 → H ≤ |z.im| →
      ‖CompactDualHeight.boxResponse z‖^2 ≤ 1 / ((2 : ℝ)^b * |z.im|^2))
    (hfloor : OpenHeightFloor H) :
    ∀ x : ℝ, 4 ≤ x → x ≤ (2 : ℝ)^(2*b) → ‖gaussianDifference W x‖ ≤ 10282 * Real.sqrt x := by
  intro x hx hr
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hp : 0 < (2 : ℝ)^b := by positivity
  have hroot : Real.sqrt x ≤ (2 : ℝ)^b := by
    apply (Real.sqrt_le_left hp.le).mpr
    simpa only [←pow_mul, Nat.mul_comm b 2] using hr
  have hratio : x / (2 : ℝ)^b ≤ Real.sqrt x := by
    apply (div_le_iff₀ hp).mpr
    calc
      x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
      _ ≤ Real.sqrt x * (2 : ℝ)^b := by gcongr
  have hmajor (i : ι) : ‖zeroTerm (ρ i) x‖ ≤ (4112 * Real.sqrt x) * w i := by
    obtain ⟨hlo, hhi, _⟩ := hρ i
    have hwi := hw i
    have hmul : ‖(2 : ℂ)^(ρ i) - 2‖ ≤ 4 := by
      refine (norm_sub_le _ _).trans ?_
      rw [show ‖(2 : ℂ)^(ρ i)‖ = (2 : ℝ)^(ρ i).re from
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : 0 < (2 : ℝ)) (ρ i)]
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hhi.le
      norm_num at hpow ⊢
      linarith
    rw [zeroTerm, norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    by_cases hlow : |(ρ i).im| < H
    · have hmid := hfloor (ρ i) (hρ i) hlow
      rw [hmid, ←Real.sqrt_eq_rpow]
      calc
        _ ≤ 4 * (1028*w i) * Real.sqrt x := by gcongr; exact hline i hmid
        _ = _ := by ring
    · have hheight : H ≤ |(ρ i).im| := le_of_not_gt hlow
      have hz : |(ρ i-1/2).re| ≤ 1/2 := by
        simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; rw [abs_le]; constructor <;> linarith
      have him : (ρ i-1/2).im = (ρ i).im := by simp
      have hbox := hpacket (ρ i-1/2) hz (him ▸ hheight)
      rw [him, ←div_div, div_right_comm] at hbox
      have hb := hbox.trans (div_le_div_of_nonneg_right (hweight i (hone.trans hheight)) hp.le)
      have hpow : x^(ρ i).re ≤ x := by simpa using Real.rpow_le_rpow_of_exponent_le hx1 hhi.le
      calc
        _ ≤ 4 * (5*w i / (2 : ℝ)^b) * x := by gcongr
        _ = (20 * (x / (2 : ℝ)^b)) * w i := by ring
        _ ≤ (20 * Real.sqrt x) * w i := by gcongr
        _ ≤ (4112 * Real.sqrt x) * w i := by gcongr; norm_num
  have hmajS := hs.mul_left (4112 * Real.sqrt x)
  have htermS : Summable (fun i ↦ ‖zeroTerm (ρ i) x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmajor hmajS
  have hsum : ‖∑' i, zeroTerm (ρ i) x‖ ≤ 10280*Real.sqrt x := calc
    _ ≤ ∑' i, ‖zeroTerm (ρ i) x‖ := norm_tsum_le_tsum_norm htermS
    _ ≤ ∑' i, (4112 * Real.sqrt x)*w i := htermS.tsum_le_tsum hmajor hmajS
    _ = (4112 * Real.sqrt x) * ∑' i, w i := tsum_mul_left
    _ ≤ (4112 * Real.sqrt x) * (5/2) := by gcongr
    _ = _ := by ring
  have hr2 : 2 ≤ Real.sqrt x := by have h := Real.sqrt_le_sqrt hx; norm_num at h; exact h
  have hsmall : 15/x ≤ 4 := (div_le_iff₀ hx0).mpr (by linarith)
  calc
    _ ≤ ‖gaussianDifference W x - ∑' i, zeroTerm (ρ i) x‖ + ‖∑' i, zeroTerm (ρ i) x‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 15/x + 10280*Real.sqrt x := add_le_add (hformula x hx) hsum
    _ ≤ _ := by linarith

/-- Specialize the forward bound to the dyadic height sequence. -/
theorem forward_from_zero_expansion :
    ∀ n, OpenHeightFloor (height n) → WindowBound W n := by
  intro n
  exact forward_from_packet_bound ρ hρ w hw hs hmass hline hweight hformula
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (stage_packet_bound n)

/-- The published common height of the zeta and beta factors suffices for
the second dyadic scale window. Its numerical zero certificate is an input. -/
theorem signed_window_at_twenty_five_million (hfloor : OpenHeightFloor 25000000) :
    ∀ x : ℝ, 4 ≤ x → x ≤ (2 : ℝ)^1580 → ‖gaussianDifference W x‖ ≤ 10282 * Real.sqrt x :=
  forward_from_packet_bound ρ hρ w hw hs hmass hline hweight hformula (by norm_num)
    CompactDualHeight.boxResponse_height_twenty_five_million hfloor

end ZeroExpansion

theorem cofinal_height (y : ℝ) : ∃ n : ℕ, y ≤ height n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt y (by norm_num : 1 < (2 : ℝ))
  exact ⟨n, hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega : n ≤ 24+n))⟩

private theorem cofinal_reach (x : ℝ) : ∃ n : ℕ, x ≤ reach n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x (by norm_num : 1 < (2 : ℝ))
  refine ⟨n, hn.le.trans (pow_le_pow_right₀ (by norm_num) ?_)⟩
  unfold bits
  omega

/-- Finite-scale detection excludes every actual off-line zero in the next slab. -/
theorem raise_floor {W : ℝ → ℂ} (hd : DetectsNextSlab W) {n : ℕ}
    (hfloor : HeightFloor (height n)) (hwindow : WindowBound W n) :
    HeightFloor (height (n+1)) := by
  intro s hs hnext
  by_cases hlow : |s.im| ≤ height n
  · exact hfloor s hs hlow
  · by_contra hoff
    obtain ⟨x, hx, hr, hviol⟩ := hd n hfloor s hs (lt_of_not_ge hlow) hnext hoff
    exact (hwindow x hx hr).not_gt hviol

/-- The forward bound uses a single constant and a single arithmetic weight at
all stages. Under the inverse detection hypothesis both heights and physical
scales are exhausted, including all real x at least four. -/
theorem iterate_height_and_scale {W : ℝ → ℂ} (hseed : HeightFloor (height 0))
    (hforward : ∀ n, HeightFloor (height n) → WindowBound W n)
    (hd : DetectsNextSlab W) :
    (∀ s, GaussianStripZero s → s.re = 1/2) ∧
      ∀ x : ℝ, 4 ≤ x → ‖gaussianDifference W x‖ ≤ 10282 * Real.sqrt x := by
  have floors (n : ℕ) : HeightFloor (height n) := by
    induction n with
    | zero => exact hseed
    | succ n ih => exact raise_floor hd ih (hforward n ih)
  constructor
  · intro s hs
    obtain ⟨n, hn⟩ := cofinal_height |s.im|
    exact floors n s hs hn
  · intro x hx
    obtain ⟨n, hn⟩ := cofinal_reach x
    exact hforward n (floors n) x hx hn

/-- For the original annular support (contained in [1/2,2]), the small scales
require only finitely many prime powers. Consequently the cofinal estimate
extends to every positive scale with one finite constant. -/
theorem all_positive_scales_of_large_bound {W : ℝ → ℂ} {B K : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, ‖W u‖ ≤ B) (hsupp : Function.support W ⊆ Set.Icc (1/2) 2)
    (hlarge : ∀ x, 4 ≤ x → ‖gaussianDifference W x‖ ≤ K * Real.sqrt x) :
    ∃ C : ℝ, ∀ x, 0 < x → ‖gaussianDifference W x‖ ≤ C * Real.sqrt x := by
  let c := fun n ↦ (gaussianMangoldt n : ℂ)
  let P := normWindowSum c W
  let A := ∑ n ∈ Finset.range 17, ‖c n‖ * B
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) hB)
  have hcut {t : ℝ} (ht : 2 < t) : W t = 0 := by
    by_contra hn
    exact ht.not_ge (hsupp hn).2
  have hfinite {y : ℝ} (hy : 0 < y) (hy8 : y ≤ 8) : ‖P y‖ ≤ A := by
    have h (n : ℕ) (hn : n ∉ Finset.range 17) : c n * W ((n : ℝ)/y) = 0 := by
      have hn' : (17 : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt (Finset.mem_range.not.mp hn))
      rw [hcut ((lt_div_iff₀ hy).mpr (by linarith)), mul_zero]
    change ‖∑' n : ℕ, c n * W ((n : ℝ)/y)‖ ≤ A
    rw [tsum_eq_sum h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro n _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hW _) (norm_nonneg _)
  have hzero {y : ℝ} (hy : 0 < y) (hhalf : y < 1/2) : P y = 0 := by
    have h (n : ℕ) : c n * W ((n : ℝ)/y) = 0 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [c, gaussianMangoldt]
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        rw [hcut ((lt_div_iff₀ hy).mpr (by linarith)), mul_zero]
    change (∑' n : ℕ, c n * W ((n : ℝ)/y)) = 0
    simp [h]
  let C := max K (6*A)
  have hC : 0 ≤ C := (show 0 ≤ 6*A by positivity).trans (le_max_right _ _)
  refine ⟨C, fun x hx ↦ ?_⟩
  rcases le_or_gt 4 x with hx4 | hx4
  · exact (hlarge x hx4).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  change ‖(2 : ℂ) * P x - P (2*x)‖ ≤ C * Real.sqrt x
  by_cases hxq : x < 1/4
  · rw [hzero hx (by linarith), hzero (by positivity) (by linarith), mul_zero, sub_self, norm_zero]
    exact mul_nonneg hC (Real.sqrt_nonneg _)
  · have hr : 1/2 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx.le]
      linarith
    have hsame : ‖(2:ℂ)*P x - P (2*x)‖ ≤ 3*A := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
      linarith [hfinite hx (by linarith), hfinite (y := 2*x) (by positivity) (by linarith)]
    calc
      _ ≤ 3*A := hsame
      _ = (6*A)*(1/2) := by ring
      _ ≤ C * Real.sqrt x := mul_le_mul (le_max_right _ _) hr (by norm_num) hC

/-- The cofinal estimate with the constant supplied by the height iteration. -/
theorem all_positive_scales {W : ℝ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ u, ‖W u‖ ≤ B) (hsupp : Function.support W ⊆ Set.Icc (1/2) 2)
    (hlarge : ∀ x, 4 ≤ x → ‖gaussianDifference W x‖ ≤ 10282 * Real.sqrt x) :
    ∃ C : ℝ, ∀ x, 0 < x → ‖gaussianDifference W x‖ ≤ C * Real.sqrt x :=
  all_positive_scales_of_large_bound hB hW hsupp hlarge

/-- Relative to the finite-height seed and the forward estimates, exactly the
remaining arithmetic detection assertion is equivalent to the Gaussian
critical-line assertion. -/
theorem detection_iff_gaussian_critical_line {W : ℝ → ℂ} (hseed : HeightFloor (height 0))
    (hforward : ∀ n, HeightFloor (height n) → WindowBound W n) :
    DetectsNextSlab W ↔ ∀ s, GaussianStripZero s → s.re = 1/2 := by
  constructor
  · exact fun hd ↦ (iterate_height_and_scale hseed hforward hd).1
  · intro h n _ s hs _ _ hoff
    exact (hoff (h s hs)).elim

/-- Pass from the Riemann zeta strip statement to mathlib's Riemann hypothesis.
The exclusion of trivial zeros follows using the completed functional equation
and mathlib's nonvanishing on Re(s)≥1. -/
theorem riemannHypothesis_of_strip_critical_line
    (h : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1/2) :
    RiemannHypothesis := by
  intro s hz hnontrivial _
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hgamma : Complex.Gammaℝ s ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h0
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n => exact hnontrivial ⟨n, by simpa [Nat.cast_add, Nat.cast_one] using hn⟩
  have hcompleted : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hgamma
  have hpos : 0 < s.re := by
    by_contra hn
    have hs1 : 1 - s ≠ 0 := by
      intro heq
      apply_fun Complex.re at heq
      simp at heq
      linarith
    have hz1 : riemannZeta (1-s) = 0 := by
      rw [riemannZeta_def_of_ne_zero hs1, completedRiemannZeta_one_sub, hcompleted, zero_div]
    exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith) hz1
  exact h s hpos (lt_of_not_ge (fun hn ↦ riemannZeta_ne_zero_of_one_le_re hn hz)) hz

theorem riemannHypothesis_of_gaussian_critical_line
    (h : ∀ s, GaussianStripZero s → s.re = 1/2) : RiemannHypothesis :=
  riemannHypothesis_of_strip_critical_line fun s hpos hlt hz ↦
    h s ⟨hpos, hlt, by rw [hz, zero_mul]⟩

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.stage_packet_bound
#print axioms CompactDualSpectrum.FloorIteration.raise_floor
#print axioms CompactDualSpectrum.FloorIteration.iterate_height_and_scale
#print axioms CompactDualSpectrum.FloorIteration.detection_iff_gaussian_critical_line
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_gaussian_critical_line
#print axioms CompactDualSpectrum.FloorIteration.forward_from_zero_expansion
#print axioms CompactDualSpectrum.FloorIteration.forward_from_packet_bound
#print axioms CompactDualSpectrum.FloorIteration.signed_window_at_twenty_five_million
#print axioms CompactDualSpectrum.FloorIteration.all_positive_scales
