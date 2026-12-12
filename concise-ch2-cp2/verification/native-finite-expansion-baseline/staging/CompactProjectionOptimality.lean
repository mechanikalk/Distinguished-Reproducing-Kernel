import Concise.QuadranceSpread
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Checked prerequisite for CDI 4189–4237, not a Fubini–Study distance theorem.
The actual compact Hermitian pairing is compared with the actual Euclidean
inner product. Cauchy–Schwarz supplies projective overlap optimality. No metric
readout, geodesic law, or minimization assertion is assumed. -/
noncomputable section
namespace CompactProjectionOptimalityDraft
open Concise HermitianCycles QuadranceSpread
open scoped InnerProductSpace

def feature (x : Homogeneous) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 x

theorem feature_ne_zero (x : Homogeneous) (hx : x ≠ 0) : feature x ≠ 0 := by
  simpa [feature] using hx

def energy (x : Homogeneous) : ℝ := ‖feature x‖ ^ 2

theorem energy_pos (x : Homogeneous) (hx : x ≠ 0) : 0 < energy x :=
  sq_pos_of_pos (norm_pos_iff.mpr (feature_ne_zero x hx))

/-- Lean's complex inner product is conjugate-linear in its first slot. -/
theorem pairing_eq_inner (x y : Homogeneous) :
    signedHermitian true x y = inner ℂ (feature y) (feature x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [signedHermitian, feature, dotProduct, Fin.sum_univ_three]
  ring

theorem diagonal_eq_energy (x : Homogeneous) :
    signedHermitian true x x = (energy x : ℂ) := by
  rw [pairing_eq_inner, inner_self_eq_norm_sq_to_K]
  simp [energy]

theorem diagonal_ne_zero (x : Homogeneous) (hx : x ≠ 0) :
    signedHermitian true x x ≠ 0 := by
  rw [diagonal_eq_energy]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (energy_pos x hx))

/-- The compact Cauchy–Schwarz inequality for the actual source pairing. -/
theorem compact_cauchy (x y : Homogeneous) :
    Complex.normSq (signedHermitian true x y) ≤ energy x * energy y := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (feature y) (feature x)
  rw [← pairing_eq_inner] at h
  rw [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (‖feature y‖ * ‖feature x‖) ^ 2 := by nlinarith [norm_nonneg (signedHermitian true x y)]
    _ = energy x * energy y := by unfold energy; ring

def realPair (x y : Homogeneous) : ℝ :=
  Complex.normSq (signedHermitian true x y) / (energy x * energy y)

theorem pairEta_eq_realPair (x y : Homogeneous) :
    GramTriangle.pairEta true x y = (realPair x y : ℂ) := by
  simp only [GramTriangle.pairEta, diagonal_eq_energy, realPair,
    Complex.ofReal_div, Complex.ofReal_mul]

/-- Incidence makes the discarded component orthogonal to every candidate
representative in the polar plane. -/
theorem pairing_projected_incident (x p y : Homogeneous)
    (hy : signedHermitian true y p = 0) :
    signedHermitian true (projected true x p) y = signedHermitian true x y := by
  have hpy : signedHermitian true p y = 0 := by
    rw [signedHermitian_swap true y p, hy, star_zero]
  rw [projected, pairing_sub_left, pairing_smul_left, hpy, mul_zero, sub_zero]

/-- Every actual nonzero incident vector has overlap at most the normalized
retained norm. This is the extremal inequality required before metric descent. -/
theorem incident_pair_bound (x p y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0)
    (hincident : signedHermitian true y p = 0) :
    realPair x y ≤ energy (projected true x p) / energy x := by
  have hcs := compact_cauchy (projected true x p) y
  rw [pairing_projected_incident x p y hincident] at hcs
  have hex := energy_pos x hx
  have hey := energy_pos y hy
  calc
    realPair x y ≤ (energy (projected true x p) * energy y) / (energy x * energy y) :=
      div_le_div_of_nonneg_right hcs (mul_pos hex hey).le
    _ = energy (projected true x p) / energy x := mul_div_mul_right _ _ (ne_of_gt hey)

/-- The actual nonzero projection attains the bound. -/
theorem projected_pair_attains (x p : Homogeneous) (hx : x ≠ 0) (hp : p ≠ 0)
    (hq : projected true x p ≠ 0) :
    realPair x (projected true x p) = energy (projected true x p) / energy x := by
  have h := pairEta_projection true x p ⟨diagonal_ne_zero x hx, diagonal_ne_zero p hp⟩
    (diagonal_ne_zero _ hq)
  rw [pairEta_eq_realPair, quadrance, diagonal_eq_energy, diagonal_eq_energy] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_div] using h

/-- Genuine compact projective overlap optimality on all nonzero vectors in
the actual polar plane. This does not assert a Fubini–Study metric identity. -/
theorem compact_projection_optimal (x p y : Homogeneous)
    (hx : x ≠ 0) (hp : p ≠ 0) (hy : y ≠ 0)
    (hq : projected true x p ≠ 0) (hincident : signedHermitian true y p = 0) :
    (GramTriangle.pairEta true x y).re ≤
      (GramTriangle.pairEta true x (projected true x p)).re := by
  simp only [pairEta_eq_realPair, Complex.ofReal_re]
  exact (incident_pair_bound x p y hx hy hincident).trans_eq
    (projected_pair_attains x p hx hp hq).symm

/-- The global zero-projection branch cannot be represented by a projective
projection point: every incident overlap vanishes instead. -/
theorem zero_projection_incident_pairings (x p : Homogeneous)
    (hq : projected true x p = 0) (y : Homogeneous)
    (hincident : signedHermitian true y p = 0) :
    signedHermitian true x y = 0 ∧ GramTriangle.pairEta true x y = 0 := by
  have hh := pairing_projected_incident x p y hincident
  have hz : signedHermitian true x y = 0 := by
    rw [hq] at hh
    simpa [signedHermitian] using hh.symm
  exact ⟨hz, by simp [GramTriangle.pairEta, hz]⟩

/-- Both exhaustive projection branches, with the source's compact point and
pole domains and every candidate incident projective representative retained. -/
theorem compact_projection_cases (x p : Homogeneous) (hx : x ≠ 0) (hp : p ≠ 0) :
    (projected true x p = 0 → ∀ y, signedHermitian true y p = 0 →
      signedHermitian true x y = 0 ∧ GramTriangle.pairEta true x y = 0) ∧
    (projected true x p ≠ 0 →
      signedHermitian true (projected true x p) p = 0 ∧
      ∀ y, y ≠ 0 → signedHermitian true y p = 0 →
        (GramTriangle.pairEta true x y).re ≤
          (GramTriangle.pairEta true x (projected true x p)).re) := by
  constructor
  · exact fun hq y hy => zero_projection_incident_pairings x p hq y hy
  · intro hq
    exact ⟨projection_incident true x p (diagonal_ne_zero p hp),
      fun y hy hi => compact_projection_optimal x p y hx hp hy hq hi⟩

/-- The actual compact normalized pair modulus lies in the closed unit interval.
This supplies the domain of a future arccos readout, but does not define a metric. -/
theorem realPair_range (x y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ realPair x y ∧ realPair x y ≤ 1 := by
  have hd := mul_pos (energy_pos x hx) (energy_pos y hy)
  constructor
  · exact div_nonneg (Complex.normSq_nonneg _) hd.le
  · exact (div_le_iff₀ hd).mpr (by simpa using compact_cauchy x y)

theorem compact_pairEta_range (x y : Homogeneous) (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ (GramTriangle.pairEta true x y).re ∧ (GramTriangle.pairEta true x y).re ≤ 1 := by
  simp only [pairEta_eq_realPair, Complex.ofReal_re]
  exact realPair_range x y hx hy

end CompactProjectionOptimalityDraft
