import HilbertPolya.CasimirFrameBalance
import HilbertPolya.OneEdgeArithmeticFit
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! Transfer of arithmetic zero location to the compact-dual Gram form.
The input `DirichletStripStatement` has the quantifiers of the published
`LFunction_eq_zero_re` statement in Alpöge's release. We use mathlib's
complex L-function with the Gaussian character of conductor four. -/

noncomputable section
namespace HilbertPolya.DirichletCriticalLineTransfer

open HilbertPolya.CasimirFrameBalance HilbertPolya.CriticalLineEnergyNecessity
  HilbertPolya.ResponseJet HilbertPolya.DeformedProjectorHardy HilbertPolya.OneEdgeArithmeticFit

/-- The Dirichlet GRH strip statement, including imprimitive characters. -/
def DirichletStripStatement : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- The quadratic character of the Gaussian rationals, with complex values. -/
def gaussianCharacter : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- The arithmetic product `ζ(s) β(s)`, with `β = L(χ₋₄, ·)`. -/
def gaussianZetaProduct (s : ℂ) : ℂ :=
  riemannZeta s * DirichletCharacter.LFunction gaussianCharacter s

/-- The Gram condition at each Dirichlet zero is equivalent to Dirichlet GRH
in the strip, for either presentation of the compact-dual form. -/
theorem dirichletStrip_iff_gramBalance (compact : Bool) :
    DirichletStripStatement ↔
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
          nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0 := by
  constructor
  · intro h N _ χ s hlo hhi hz
    exact (nativePullbackGram_balanced_iff_critical_line compact s).mpr (h N χ s hlo hhi hz)
  · intro h N _ χ s hlo hhi hz
    exact (nativePullbackGram_balanced_iff_critical_line compact s).mp (h N χ s hlo hhi hz)

/-- Moduli one and four supply both factors of the Gaussian product. -/
theorem gaussianZetaProduct_zero_re (h : DirichletStripStatement) {s : ℂ}
    (hlo : 0 < s.re) (hhi : s.re < 1) (hz : gaussianZetaProduct s = 0) :
    s.re = 1 / 2 := by
  rcases mul_eq_zero.mp hz with hζ | hβ
  · apply h 1 (1 : DirichletCharacter ℂ 1) s hlo hhi
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hζ
  · exact h 4 gaussianCharacter s hlo hhi hβ

/-- The compact and noncompact presentations both balance at the arithmetic
zeros. The positive-energy conclusion also records the threshold exception
when `im s = 0`. This conclusion concerns the explicitly evaluated Gram
matrix and two-component response. -/
theorem gaussianZetaProduct_zero_geometry (h : DirichletStripStatement) {s : ℂ}
    (hlo : 0 < s.re) (hhi : s.re < 1) (hz : gaussianZetaProduct s = 0) :
    (∀ compact : Bool, nativePullbackGram compact s 2 2 = nativePullbackGram compact s 0 0) ∧
      (AdmitsPositiveEnergy (casimir s) ↔ s.im ≠ 0) := by
  have hr := gaussianZetaProduct_zero_re h hlo hhi hz
  exact ⟨fun compact => (nativePullbackGram_balanced_iff_critical_line compact s).mpr hr,
    (positive_energy_iff_critical_line s).trans (and_iff_right hr)⟩

/-- For a prescribed stiffness profile, an arithmetic zero solves the first
endpoint equation exactly at the height determined by that first edge. -/
theorem gaussianZetaProduct_zero_one_edge_iff (h : DirichletStripStatement)
    {s : ℂ} (hlo : 0 < s.re) (hhi : s.re < 1) (hz : gaussianZetaProduct s = 0)
    (a : ℕ → ℝ) (ha : 0 < a 0) :
    deformedResponse a (casimir s) 1 = 0 ↔ a 0 = (1 + 4 * s.im ^ 2) / 2 :=
  one_edge_zero_iff_stiffness a ha s (gaussianZetaProduct_zero_re h hlo hhi hz)

/-- Each arithmetic zero in the strip determines its unique positive
one-edge fit. The stiffness is chosen for that particular zero. -/
theorem gaussianZetaProduct_zero_unique_one_edge_fit (h : DirichletStripStatement)
    {s : ℂ} (hlo : 0 < s.re) (hhi : s.re < 1) (hz : gaussianZetaProduct s = 0) :
    ∃! k : ℝ, 0 < k ∧ deformedResponse (fun _ ↦ k) (casimir s) 1 = 0 :=
  existsUnique_positive_one_edge_fit s (gaussianZetaProduct_zero_re h hlo hhi hz)

end HilbertPolya.DirichletCriticalLineTransfer
