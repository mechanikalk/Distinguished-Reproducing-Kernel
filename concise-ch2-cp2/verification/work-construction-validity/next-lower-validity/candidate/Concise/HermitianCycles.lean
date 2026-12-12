import Drk.Papers.NoFreeParameters.KernelTriplePhase
import Concise.SignedCarrier
import Concise.ProductSolution

/-!
# Source-facing signed Hermitian triangle and cross-ratio algebra

The actual rank-three forms are `diag(1, ε, ε)`, with ε = +1 on the compact
face and ε = -1 on the noncompact face. Their restriction to `(1,u)` is the
manuscript's `Bε(u,v) = 1 + ε ⟨u,v⟩`, with the first slot linear. Multiplying
the noncompact form by -1 gives the alternative signature-(2,1) convention;
the normalized invariants here are unaffected by that global sign.

Source: `algebraic/compact-dual-invariants/tex/main.tex`. Exact source IDs are
attached to the exported results. Domain hypotheses remain explicit even
where the underlying totalized complex-field identity extends beyond them.
This module proves algebraic statements; it does not itself encode these
statements as `SolutionMembership.ProofMember` arithmetic certificates.
-/

noncomputable section

namespace Concise.HermitianCycles

/-- Exactly the nonnull diagonal domain of signed triangle data, CDI 2696–2719. -/
def TriangleDomain (compact : Bool) (x y z : Homogeneous) : Prop :=
  signedHermitian compact x x ≠ 0 ∧ signedHermitian compact y y ≠ 0 ∧
    signedHermitian compact z z ≠ 0

/-- Unsigned cyclic product with all three diagonal normalizations. -/
def omega (compact : Bool) (x y z : Homogeneous) : ℂ :=
  Drk.FPL.KernelTriplePhase.normalizedTriple (signedHermitian compact) x y z

theorem omega_affine (compact : Bool) (u v w : Affine) :
    omega compact (affineLift u) (affineLift v) (affineLift w) =
      (signedDenominator compact u v * signedDenominator compact v w *
        signedDenominator compact w u) /
      (signedDenominator compact u u * signedDenominator compact v v *
        signedDenominator compact w w) := by
  simp [omega, Drk.FPL.KernelTriplePhase.normalizedTriple,
    Drk.FPL.KernelTriplePhase.triple, affine_pairing]

/-- The m=3 component of
`CDI:signed-closed-kernel-cycles:proposition:diagonal-projective-descent`
(2902–2916). This does not claim the arbitrary-cycle proposition. -/
theorem normalized_triangle_rescaling (compact : Bool) (x y z : Homogeneous)
    (_hdomain : TriangleDomain compact x y z)
    (a b c : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    omega compact (a • x) (b • y) (c • z) = omega compact x y z := by
  unfold omega Drk.FPL.KernelTriplePhase.normalizedTriple
    Drk.FPL.KernelTriplePhase.triple
  simp only [signedHermitian_smul]
  have hsa : star a ≠ 0 := star_ne_zero.mpr ha
  have hsb : star b ≠ 0 := star_ne_zero.mpr hb
  have hsc : star c ≠ 0 := star_ne_zero.mpr hc
  have hscale : (a * star a) * (b * star b) * (c * star c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hsa) (mul_ne_zero hb hsb))
      (mul_ne_zero hc hsc)
  convert mul_div_mul_left
    (signedHermitian compact x y * signedHermitian compact y z *
      signedHermitian compact z x)
    (signedHermitian compact x x * signedHermitian compact y y *
      signedHermitian compact z z) hscale using 1
  ring

/-- The source's conjugate-linear bijection on the actual signed carrier,
including its defining signed-pairing identity (CDI 3640–3657). -/
structure SignedAntiunitary (compact : Bool) where
  toEquiv : Homogeneous ≃ Homogeneous
  map_add : ∀ z w, toEquiv (z + w) = toEquiv z + toEquiv w
  map_smul : ∀ (a : ℂ) z, toEquiv (a • z) = star a • toEquiv z
  pairing_map : ∀ z w, signedHermitian compact (toEquiv z) (toEquiv w) =
    star (signedHermitian compact z w)

def coordinateConjugation (compact : Bool) : SignedAntiunitary compact where
  toEquiv :=
    { toFun := fun z i => star (z i)
      invFun := fun z i => star (z i)
      left_inv := by intro z; funext i; exact star_star (z i)
      right_inv := by intro z; funext i; exact star_star (z i) }
  map_add := by intro z w; funext i; simp
  map_smul := by intro a z; funext i; simp [smul_eq_mul]
  pairing_map := by
    intro z w
    cases compact <;> simp [signedHermitian, star_add, star_mul, mul_comm]

theorem antiunitary_triangle_domain (compact : Bool) (C : SignedAntiunitary compact)
    (x y z : Homogeneous) (h : TriangleDomain compact x y z) :
    TriangleDomain compact (C.toEquiv x) (C.toEquiv y) (C.toEquiv z) := by
  exact ⟨by rw [C.pairing_map]; exact star_ne_zero.mpr h.1,
    by rw [C.pairing_map]; exact star_ne_zero.mpr h.2.1,
    by rw [C.pairing_map]; exact star_ne_zero.mpr h.2.2⟩

/-- `CDI:antiunitary-phase-reversal:corollary:triangle-phase-reversal`,
CDI 3750–3763: exact unsigned, normalized triangle conjugation. -/
theorem triangle_phase_reversal (compact : Bool) (C : SignedAntiunitary compact)
    (x y z : Homogeneous) (_hdomain : TriangleDomain compact x y z) :
    omega compact (C.toEquiv x) (C.toEquiv y) (C.toEquiv z) =
      star (omega compact x y z) := by
  exact Drk.FPL.KernelTriplePhase.normalized_conjugating_transport
    (signedHermitian compact) C.toEquiv (fun _ => 1)
    (by simpa only [star_one, one_mul] using C.pairing_map)
    x y z one_ne_zero one_ne_zero one_ne_zero

/-- The unordered orbit in the second clause of the same corollary.
The set may have one element when the triangle value is real. -/
theorem triangle_phase_orbit (compact : Bool) (C : SignedAntiunitary compact)
    (x y z : Homogeneous) (hdomain : TriangleDomain compact x y z) :
    ({omega compact x y z,
      omega compact (C.toEquiv x) (C.toEquiv y) (C.toEquiv z)} : Set ℂ) =
      {omega compact x y z, star (omega compact x y z)} := by
  rw [triangle_phase_reversal compact C x y z hdomain]

/-- Every simultaneous iterate remains in the signed triangle's domain. -/
theorem antiunitary_triangle_iterate_domain (compact : Bool)
    (C : SignedAntiunitary compact) (x y z : Homogeneous)
    (hdomain : TriangleDomain compact x y z) (n : ℕ) :
    TriangleDomain compact
      ((C.toEquiv : Homogeneous → Homogeneous)^[n] x)
      ((C.toEquiv : Homogeneous → Homogeneous)^[n] y)
      ((C.toEquiv : Homogeneous → Homogeneous)^[n] z) := by
  induction n with
  | zero => exact hdomain
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      antiunitary_triangle_domain compact C _ _ _ ih

/-- The value along the actual orbit of one antiunitary on all three points. -/
def triangleOrbitValue (compact : Bool) (C : SignedAntiunitary compact)
    (x y z : Homogeneous) (n : ℕ) : ℂ :=
  omega compact
    ((C.toEquiv : Homogeneous → Homogeneous)^[n] x)
    ((C.toEquiv : Homogeneous → Homogeneous)^[n] y)
    ((C.toEquiv : Homogeneous → Homogeneous)^[n] z)

theorem triangleOrbitValue_succ (compact : Bool) (C : SignedAntiunitary compact)
    (x y z : Homogeneous) (hdomain : TriangleDomain compact x y z) (n : ℕ) :
    triangleOrbitValue compact C x y z (n + 1) =
      star (triangleOrbitValue compact C x y z n) := by
  unfold triangleOrbitValue
  simp only [Function.iterate_succ_apply']
  exact triangle_phase_reversal compact C _ _ _
    (antiunitary_triangle_iterate_domain compact C x y z hdomain n)

theorem triangleOrbitValue_cases (compact : Bool) (C : SignedAntiunitary compact)
    (x y z : Homogeneous) (hdomain : TriangleDomain compact x y z) (n : ℕ) :
    triangleOrbitValue compact C x y z n = omega compact x y z ∨
      triangleOrbitValue compact C x y z n = star (omega compact x y z) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [triangleOrbitValue_succ compact C x y z hdomain n]
    rcases ih with h | h
    · exact Or.inr (congrArg star h)
    · exact Or.inl ((congrArg star h).trans (star_star _))

/-- The full orbit clause of
`CDI:antiunitary-phase-reversal:corollary:triangle-phase-reversal`
(3750–3763): the range of all simultaneous iterates is precisely the unordered
conjugation orbit. Both values are realized, at iterates zero and one, although
they may coincide. No involutivity of the antiunitary itself is assumed. -/
theorem triangle_phase_orbit_range (compact : Bool) (C : SignedAntiunitary compact)
    (x y z : Homogeneous) (hdomain : TriangleDomain compact x y z) :
    Set.range (triangleOrbitValue compact C x y z) =
      {omega compact x y z, star (omega compact x y z)} := by
  ext value
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact triangleOrbitValue_cases compact C x y z hdomain n
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, triangleOrbitValue_succ compact C x y z hdomain 0⟩

def crossRatio (compact : Bool) (x₁ x₂ x₃ x₄ : Homogeneous) : ℂ :=
  (signedHermitian compact x₁ x₃ * signedHermitian compact x₂ x₄) /
    (signedHermitian compact x₁ x₄ * signedHermitian compact x₂ x₃)

/-- The nonzero denominator from CDI 3564–3573; the numerator may vanish. -/
def CrossRatioDomain (compact : Bool) (x₁ x₂ x₃ x₄ : Homogeneous) : Prop :=
  signedHermitian compact x₁ x₄ * signedHermitian compact x₂ x₃ ≠ 0

theorem crossRatio_affine (compact : Bool) (u₁ u₂ u₃ u₄ : Affine) :
    crossRatio compact (affineLift u₁) (affineLift u₂) (affineLift u₃) (affineLift u₄) =
      (signedDenominator compact u₁ u₃ * signedDenominator compact u₂ u₄) /
      (signedDenominator compact u₁ u₄ * signedDenominator compact u₂ u₃) := by
  simp [crossRatio, affine_pairing]

/-- `CDI:compact-dual-cross-ratios:proposition:projective-cancellation`,
CDI 3575–3587, in its unrestricted scalar-entry form. The entries may come
from any Hermitian form; no dimension, sign or rank hypothesis is required. -/
theorem projective_cancellation_entries (H₁₃ H₂₄ H₁₄ H₂₃ : ℂ)
    (hdomain : H₁₄ * H₂₃ ≠ 0)
    (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ((a * star c * H₁₃) * (b * star d * H₂₄)) /
      ((a * star d * H₁₄) * (b * star c * H₂₃)) =
      (H₁₃ * H₂₄) / (H₁₄ * H₂₃) :=
  (ProductSolution.projective_cancellation a b (star c) (star d) H₁₃ H₂₄ H₁₄ H₂₃
    ha hb (star_ne_zero.mpr hc) (star_ne_zero.mpr hd) hdomain).2

/-- The same generic cancellation specialized to the actual signed carrier. -/
theorem projective_cancellation (compact : Bool) (x₁ x₂ x₃ x₄ : Homogeneous)
    (hdomain : CrossRatioDomain compact x₁ x₂ x₃ x₄)
    (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    crossRatio compact (a • x₁) (b • x₂) (c • x₃) (d • x₄) =
      crossRatio compact x₁ x₂ x₃ x₄ := by
  simpa only [crossRatio, signedHermitian_smul] using
    projective_cancellation_entries
      (signedHermitian compact x₁ x₃) (signedHermitian compact x₂ x₄)
      (signedHermitian compact x₁ x₄) (signedHermitian compact x₂ x₃)
      hdomain a b c d ha hb hc hd

theorem antiunitary_crossRatio_domain (compact : Bool) (C : SignedAntiunitary compact)
    (x₁ x₂ x₃ x₄ : Homogeneous) (h : CrossRatioDomain compact x₁ x₂ x₃ x₄) :
    CrossRatioDomain compact (C.toEquiv x₁) (C.toEquiv x₂)
      (C.toEquiv x₃) (C.toEquiv x₄) := by
  unfold CrossRatioDomain at h ⊢
  rw [C.pairing_map, C.pairing_map]
  exact mul_ne_zero (star_ne_zero.mpr (mul_ne_zero_iff.mp h).1)
    (star_ne_zero.mpr (mul_ne_zero_iff.mp h).2)

/-- `CDI:antiunitary-phase-reversal:proposition:cross-ratios-are-conjugated`,
CDI 3772–3781, in the source's H₁₃ H₂₄ / (H₁₄ H₂₃) ordering. -/
theorem crossRatios_conjugated (compact : Bool) (C : SignedAntiunitary compact)
    (x₁ x₂ x₃ x₄ : Homogeneous) (_hdomain : CrossRatioDomain compact x₁ x₂ x₃ x₄) :
    crossRatio compact (C.toEquiv x₁) (C.toEquiv x₂) (C.toEquiv x₃) (C.toEquiv x₄) =
      star (crossRatio compact x₁ x₂ x₃ x₄) := by
  simp only [crossRatio, C.pairing_map, star_div₀, star_mul, mul_comm]

end Concise.HermitianCycles
