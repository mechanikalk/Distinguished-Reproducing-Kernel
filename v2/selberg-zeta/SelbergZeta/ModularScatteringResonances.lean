import SelbergZeta.ModularScatteringPoleOrder
import SelbergZeta.ModularScatteringRH

namespace SelbergZeta

/-- Classical RH is equivalent to all poles of the explicit modular coefficient
in the open left half of the critical strip lying on the quarter line.
A pole is detected by its meromorphic order, including for totalized quotients. -/
theorem riemannHypothesis_iff_modularScattering_poles_on_quarter_line :
    RiemannHypothesis ↔ ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      meromorphicOrderAt modularScattering s < 0 → s.re = 1 / 4 := by
  constructor
  · intro rh s hlo hhi hpole
    have hre : (2 * s).re = 2 * s.re := by simp
    have hpos : 0 < (2 * s).re := by rw [hre]; linarith
    have hlt : (2 * s).re < 1 := by rw [hre]; linarith
    have hζ := (modularScattering_pole_half_iff (2 * s) hpos hlt).mp
      (by simpa only [show 2 * s / 2 = s by ring] using hpole)
    have hnt : ¬ ∃ n : ℕ, 2 * s = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      rw [hn] at hpos
      norm_num [Complex.mul_re] at hpos
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne : 2 * s ≠ 1 := by intro h; rw [h] at hlt; norm_num at hlt
    have hhalf := rh (2 * s) hζ hnt hne
    rw [hre] at hhalf
    linarith
  · intro hline
    apply riemannHypothesis_of_modularScattering_ne_zero
    intro s hlo hhi
    have hre : (2 * s).re = 2 * s.re := by simp
    have hpos : 0 < (2 * s).re := by rw [hre]; linarith
    have hlt : (2 * s).re < 1 := by rw [hre]; linarith
    have hn : 1 < (2 - 2 * s).re := by simp [Complex.sub_re, hre]; linarith
    rw [modularScattering_eq_reflected_quotient]
    apply div_ne_zero (completedZeta_ne_zero_right_halfPlane hn)
    intro hden
    have hne : 2 * s ≠ 0 := by intro h; rw [h] at hpos; norm_num at hpos
    have hζ : riemannZeta (2 * s) = 0 := by
      rw [riemannZeta_def_of_ne_zero hne, hden, zero_div]
    have hp := (modularScattering_pole_half_iff (2 * s) hpos hlt).mpr hζ
    rw [show 2 * s / 2 = s by ring] at hp
    exact (ne_of_gt hlo) (hline s (by linarith) hhi hp)

end SelbergZeta
