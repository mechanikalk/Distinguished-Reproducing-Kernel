import FloorIteration
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic

open Set Filter
open scoped Topology

namespace CompactDualSpectrum.FloorIteration

private abbrev χ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
private noncomputable abbrev Z (s : ℂ) := riemannZeta s * χ.LFunction s

/-- The full set of Gaussian zeros meets each compact set in finitely many points.
At one, the residue of the Riemann factor and nonvanishing of the beta factor
give a punctured zero-free neighborhood. -/
private theorem finite_gaussian_zeros_inter (K : Set ℂ) (hK : IsCompact K) :
    ({z : ℂ | Z z = 0} ∩ K).Finite := by
  let U : Set ℂ := {1}ᶜ
  have hZ : AnalyticOnNhd ℂ Z U := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro z hz
    exact ((differentiableAt_riemannZeta hz).mul
      (χ.differentiableAt_LFunction z (.inl hz))).differentiableWithinAt
  have hnot : ¬ EqOn Z 0 U := by
    intro he
    have h2 := he (show (2:ℂ) ∈ U by simp [U])
    have h2r : 1 < (2:ℂ).re := by norm_num
    exact (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re h2r)
      (χ.LFunction_ne_zero_of_one_le_re (.inr (by norm_num)) h2r.le)) h2
  have hne := (hZ.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected).resolve_left hnot
  have hpunct (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, Z w ≠ 0 := by
    by_cases hz : z = 1
    · subst z
      have hχ : χ ≠ 1 := by
        intro he
        have hv := DFunLike.congr_fun he (3 : ZMod 4)
        rw [MulChar.one_apply (show IsUnit (3 : ZMod 4) by decide)] at hv
        change ((ZMod.χ₄ 3 : ℤ) : ℂ) = 1 at hv
        norm_num [ZMod.χ₄] at hv
      have hb := (χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt.eventually_ne
        (χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (by simp))
      have hr := riemannZeta_residue_one.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)
      filter_upwards [hr, hb.filter_mono nhdsWithin_le_nhds] with w hw hw'
      exact mul_ne_zero (right_ne_zero_of_mul hw) hw'
    · have hu : z ∈ U := hz
      have ho : IsOpen U := isOpen_compl_singleton
      have h := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hne z hu
      filter_upwards [h, nhdsWithin_le_nhds (ho.mem_nhds hu)] with w hw hwu
      exact hw.resolve_right (not_not_intro hwu)
  let S := {z : ℂ | Z z = 0}
  have hc : Sᶜ ∈ codiscreteWithin K := by
    apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
    intro x _
    filter_upwards [hpunct x] with w hw
    exact Or.inl hw
  have hclosed : IsClosed (S ∩ K) := by
    simpa [sdiff_eq, inter_comm] using isClosed_sdiff_of_codiscreteWithin hc hK.isClosed
  exact (hK.of_isClosed_subset hclosed inter_subset_right).finite (isDiscrete_of_codiscreteWithin hc)

/-- Actual strip zeros between two ordinate cutoffs. Points in this set are distinct. -/
def slabZeros (H K : ℝ) : Set ℂ := {z | GaussianStripZero z ∧ H < |z.im| ∧ |z.im| ≤ K}

/-- A list of certified on-line zeros fills the next slab once its length
meets an independent upper bound on the number of distinct zeros there.
An upper bound counting multiplicities is also an upper bound on distinct zeros. -/
theorem heightFloor_of_slab_count {H K : ℝ} (floor : HeightFloor H) (L : Finset ℂ)
    (hzeros : (↑L : Set ℂ) ⊆ slabZeros H K) (hline : ∀ z ∈ L, z.re = 1/2)
    (hcount : (slabZeros H K).ncard ≤ L.card) : HeightFloor K := by
  have hf : (slabZeros H K).Finite := by
    apply (finite_gaussian_zeros_inter (Complex.reProdIm (Icc (0:ℝ) 1) (Icc (-K) K))
      (isCompact_Icc.reProdIm isCompact_Icc)).subset
    intro z hz
    exact ⟨hz.1.2.2, ⟨hz.1.1.le, hz.1.2.1.le⟩, abs_le.mp hz.2.2⟩
  have hfull : (↑L : Set ℂ) = slabZeros H K :=
    Set.eq_of_subset_of_ncard_le hzeros (by simpa using hcount) hf
  intro z hz hK
  by_cases hH : |z.im| ≤ H
  · exact floor z hz hH
  · apply hline
    change z ∈ (↑L : Set ℂ)
    exact hfull.symm ▸ (show z ∈ slabZeros H K from ⟨hz, lt_of_not_ge hH, hK⟩)

/-- A counterexample in the strip, if one exists, has a first absolute ordinate.
The valid inclusive heights are then exactly the heights strictly below it. -/
theorem first_off_line_zero (h : ∃ z, GaussianStripZero z ∧ z.re ≠ 1/2) :
    ∃ z, GaussianStripZero z ∧ z.re ≠ 1/2 ∧ ∀ H : ℝ, HeightFloor H ↔ H < |z.im| := by
  obtain ⟨w, hw, hoff⟩ := h
  let bad : Set ℂ := {z | GaussianStripZero z ∧ z.re ≠ 1/2 ∧ |z.im| ≤ |w.im|}
  let K := Complex.reProdIm (Icc (0:ℝ) 1) (Icc (-|w.im|) |w.im|)
  have hf : bad.Finite := by
    apply (finite_gaussian_zeros_inter K (isCompact_Icc.reProdIm isCompact_Icc)).subset
    intro z hz
    exact ⟨hz.1.2.2, ⟨hz.1.1.le, hz.1.2.1.le⟩, abs_le.mp hz.2.2⟩
  obtain ⟨z, hz, hmin⟩ := bad.exists_min_image (fun z ↦ |z.im|) hf ⟨w, hw, hoff, le_rfl⟩
  refine ⟨z, hz.1, hz.2.1, fun H ↦ ⟨fun hf ↦ lt_of_not_ge (fun hle ↦ hz.2.1 (hf z hz.1 hle)), ?_⟩⟩
  intro hlt v hv hH
  by_contra hv'
  exact (not_lt_of_ge (hmin v ⟨hv, hv', (hH.trans hlt.le).trans hz.2.2⟩)) (hH.trans_lt hlt)

/-- Every valid maximum height increases by a strictly positive amount by
isolation alone, even in the case where the valid heights have a finite supremum. -/
theorem heightFloor_local_extension {H : ℝ} (hH : HeightFloor H) :
    ∃ δ : ℝ, 0 < δ ∧ HeightFloor (H + δ) := by
  by_cases h : ∃ z, GaussianStripZero z ∧ z.re ≠ 1/2
  · obtain ⟨z, _, _, hcrit⟩ := first_off_line_zero h
    have hlt := (hcrit H).mp hH
    refine ⟨(|z.im| - H)/2, by linarith, (hcrit _).mpr ?_⟩
    linarith
  · push Not at h
    exact ⟨1, one_pos, fun z hz _ ↦ h z hz⟩

/-- If every step crosses the absolute ordinate of an actual Gaussian strip
zero, the heights eventually reach every real threshold. -/
theorem cofinal_of_new_zero_ordinates {H : ℕ → ℝ}
    (hstep : ∀ n, ∃ z, GaussianStripZero z ∧ H n < |z.im| ∧ |z.im| ≤ H (n+1)) :
    ∀ y : ℝ, ∃ n, y ≤ H n := by
  choose z hz hlo hhi using hstep
  have hord : StrictMono (fun n : ℕ ↦ |(z n).im|) :=
    strictMono_nat_of_lt_succ (fun n ↦ (hhi n).trans_lt (hlo (n+1)))
  have hinj : Function.Injective z :=
    fun _ _ he ↦ hord.injective (congrArg (fun w : ℂ ↦ |w.im|) he)
  intro y
  by_contra! hb
  let K := Complex.reProdIm (Icc (0:ℝ) 1) (Icc (-y) y)
  apply (infinite_range_of_injective hinj)
  apply (finite_gaussian_zeros_inter K (isCompact_Icc.reProdIm isCompact_Icc)).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨(hz n).2.2, ⟨(hz n).1.le, (hz n).2.1.le⟩,
    abs_le.mp ((hhi n).trans (hb (n+1)).le)⟩

/-- Valid floors that cross a new zero ordinate at every step cover every
Gaussian strip zero, even without a uniform lower bound on the increments. -/
theorem gaussian_critical_line_of_new_zero_ordinates {H : ℕ → ℝ}
    (hstep : ∀ n, ∃ z, GaussianStripZero z ∧ H n < |z.im| ∧ |z.im| ≤ H (n+1))
    (hfloor : ∀ n, HeightFloor (H n)) : ∀ z, GaussianStripZero z → z.re = 1/2 := by
  intro z hz
  obtain ⟨n, hn⟩ := cofinal_of_new_zero_ordinates hstep |z.im|
  exact hfloor n z hz hn

/-- Closure of the valid heights under limits is exactly the extra property
which turns their locally extensible interval into the whole real axis. -/
theorem closed_heightFloors_iff :
    IsClosed {H : ℝ | HeightFloor H} ↔ ∀ z, GaussianStripZero z → z.re = 1/2 := by
  constructor
  · intro hclosed z hz
    by_contra hoff
    obtain ⟨w, _, _, hcrit⟩ := first_off_line_zero ⟨z, hz, hoff⟩
    have heq : {H : ℝ | HeightFloor H} = Iio |w.im| := Set.ext hcrit
    rw [heq] at hclosed
    have hmem : |w.im| ∈ closure (Iio |w.im|) := by
      rw [closure_Iio]
      exact (show |w.im| ≤ |w.im| from le_rfl)
    rw [hclosed.closure_eq] at hmem
    exact (lt_irrefl |w.im|) (show |w.im| < |w.im| from hmem)
  · intro h
    have heq : {H : ℝ | HeightFloor H} = univ :=
      Set.eq_univ_of_forall (fun _ z hz _ ↦ h z hz)
    rw [heq]
    exact isClosed_univ

/-- At a limit of valid inclusive heights, every zero strictly below
the endpoint is on the line. An off-line zero can sit at the endpoint. -/
theorem closure_heightFloors_eq_open_heightFloors :
    closure {H : ℝ | HeightFloor H} = {H : ℝ | OpenHeightFloor H} := by
  by_cases h : ∃ z, GaussianStripZero z ∧ z.re ≠ 1/2
  · obtain ⟨w, hw, hoff, hcrit⟩ := first_off_line_zero h
    rw [show {H : ℝ | HeightFloor H} = Iio |w.im| from Set.ext hcrit, closure_Iio]
    ext H
    change H ≤ |w.im| ↔ OpenHeightFloor H
    constructor
    · intro hH z hz hy
      exact (hcrit |z.im|).mpr (hy.trans_le hH) z hz le_rfl
    · intro hH
      exact le_of_not_gt (fun hlt ↦ hoff (hH w hw hlt))
  · push Not at h
    have hf (H : ℝ) : HeightFloor H := fun z hz _ ↦ h z hz
    have h₁ : {H : ℝ | HeightFloor H} = univ := Set.eq_univ_of_forall hf
    have h₂ : {H : ℝ | OpenHeightFloor H} = univ := Set.eq_univ_of_forall (fun H ↦ (hf H).toOpen)
    rw [h₁, closure_univ, h₂]

/-- If the actual spectrum has a first off-line zero above the seed, the last
successful dyadic height still gives the arithmetic window bound. The first
bad zero lies in the following slab. -/
theorem passing_window_before_first_off_line_zero {W : ℝ → ℂ}
    (seed : HeightFloor (height 0)) (forward : ∀ n, OpenHeightFloor (height n) → WindowBound W n)
    (h : ∃ z, GaussianStripZero z ∧ z.re ≠ 1/2) :
    ∃ z n, GaussianStripZero z ∧ z.re ≠ 1/2 ∧
      (∀ H, HeightFloor H ↔ H < |z.im|) ∧
      height n < |z.im| ∧ |z.im| ≤ height (n+1) ∧
      WindowBound W n ∧ ¬ HeightFloor (height (n+1)) := by
  classical
  obtain ⟨z, hz, hoff, hcrit⟩ := first_off_line_zero h
  have hex := cofinal_height |z.im|
  have hafter := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hafter
    exact ((hcrit _).mp seed).not_ge hafter
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hbefore : height n < |z.im| := lt_of_not_ge (Nat.find_min hex (by omega : n < Nat.find hex))
  rw [hn] at hafter
  exact ⟨z, n, hz, hoff, hcrit, hbefore, hafter,
    forward n ((hcrit _).mpr hbefore).toOpen, fun hnxt ↦ hoff (hnxt z hz hafter)⟩

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.first_off_line_zero
#print axioms CompactDualSpectrum.FloorIteration.heightFloor_of_slab_count
#print axioms CompactDualSpectrum.FloorIteration.heightFloor_local_extension
#print axioms CompactDualSpectrum.FloorIteration.cofinal_of_new_zero_ordinates
#print axioms CompactDualSpectrum.FloorIteration.gaussian_critical_line_of_new_zero_ordinates
#print axioms CompactDualSpectrum.FloorIteration.closed_heightFloors_iff
#print axioms CompactDualSpectrum.FloorIteration.closure_heightFloors_eq_open_heightFloors
#print axioms CompactDualSpectrum.FloorIteration.passing_window_before_first_off_line_zero
