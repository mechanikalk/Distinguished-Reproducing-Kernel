import ScaleSemigroup

/-! The smoothed Möbius approximants of Báez-Duarte and the estimate they
must satisfy.

`baezDuarteApproximant N = -Σ_{2 ≤ n ≤ N} μ(n)(1 - log n/log N) ρ_{1/n}`. The sign
is forced: on `(0,1)` the sharp Möbius sum satisfies `Σ_n μ(n) ρ_{1/n} = -1`
(from `Σ_{d ∣ m} μ(d) = [m = 1]`), so the approximants of the constant `1`
carry the weight `-μ(n)`.
Its Mellin transform is the smoothed truncated inverse Euler product, with its
value at `1` subtracted, times `ζ(s)/s` (`mellin_baezDuarteApproximant`).
`BaezDuarteEstimate` states that these approximants converge to the constant
section in the carrier norm. It is the one analytic statement of the programme
not proved here; under RH it is Báez-Duarte's theorem, whose proof needs the
Perron contour shift and the `|t|^ε` bound for `1/ζ`. -/

noncomputable section

namespace CompactDualSpectrum

open MeasureTheory Set Filter Topology

/-- The smoothed Möbius weight `-μ(n)(1 - log n / log N)`. -/
def baezDuarteWeight (N n : ℕ) : ℂ :=
  -((ArithmeticFunction.moebius n : ℤ) : ℂ) * (1 - (Real.log n / Real.log N : ℝ))

/-- The smoothed Möbius approximant of the constant section. -/
def baezDuarteApproximant (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 N, baezDuarteWeight N n • nymanBeurling (1 / n) x

theorem mellin_baezDuarteApproximant (N : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin (baezDuarteApproximant N) s =
      -(((∑ n ∈ Finset.Icc 2 N, baezDuarteWeight N n * (n : ℂ) ^ (-s)) -
        ∑ n ∈ Finset.Icc 2 N, baezDuarteWeight N n * (n : ℂ)⁻¹) * riemannZeta s / s) :=
  mellin_natCombination (Finset.Icc 2 N) (fun _ hn => (Finset.mem_Icc.mp hn).1)
    (baezDuarteWeight N) hs hs1

/-- The target estimate: the approximants converge to the constant section in
the carrier norm. Not proved here. -/
def BaezDuarteEstimate : Prop :=
  Tendsto (fun N : ℕ => ∫ x, ‖(1 : ℂ) - baezDuarteApproximant N x‖ ^ 2 ∂unitScaleMeasure)
    atTop (𝓝 0)

end CompactDualSpectrum

end

#print axioms CompactDualSpectrum.mellin_baezDuarteApproximant
