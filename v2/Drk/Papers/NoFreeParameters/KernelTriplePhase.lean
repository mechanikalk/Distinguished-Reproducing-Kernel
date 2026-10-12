import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
The scalar phase of a three-point kernel product eliminates the endpoint
weights of complex line transport. The label type is arbitrary: no complex
geometry, compact cubic restriction, or prescribed dimension is assumed.

An ordinary weighted transport preserves the normalized triple, while a
scalar-conjugating weighted transport conjugates it. Either category has an
ordinary square. For a Hermitian kernel, reversing the ordered triple also
conjugates it; a nonreal triple therefore obstructs an ordinary reversing
transport, or a reversing square in either category.

The nonreal triple and the transport law remain explicit inputs. This module
does not derive primitive phase nonvanishing from metric preservation, and it
does not exclude a single conjugating inverter (which can preserve all the
stated data). Weights may vanish for the unnormalized formulas. Only the
weights at the three tested labels must be nonzero for normalized transport;
no nonzero-diagonal premise is needed because complex division is total.
-/

noncomputable section
namespace Drk.FPL.KernelTriplePhase

variable {X : Type*}

/-- The ordered three-point kernel product. -/
-- Review role: SUPPORT | KernelTriplePhase.triple
def triple (K : X → X → ℂ) (x y z : X) : ℂ :=
  K x y * K y z * K z x

/-- The endpoint-weight-independent triple, with the usual diagonal
normalization. A zero diagonal gives zero by total complex division. -/
-- Review role: SUPPORT | KernelTriplePhase.normalizedTriple
def normalizedTriple (K : X → X → ℂ) (x y z : X) : ℂ :=
  triple K x y z / (K x x * K y y * K z z)

private def weight (a : X → ℂ) (x y z : X) : ℂ :=
  (a x * star (a x)) * (a y * star (a y)) * (a z * star (a z))

private theorem weight_ne_zero (a : X → ℂ) (x y z : X)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) : weight a x y z ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx (star_ne_zero.mpr hx))
    (mul_ne_zero hy (star_ne_zero.mpr hy))) (mul_ne_zero hz (star_ne_zero.mpr hz))

/-- Ordinary line weights contribute only their three norm squares. -/
-- Review role: BRIDGE | KernelTriplePhase.triple_weighted_transport
theorem triple_weighted_transport (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (h : ∀ x y, K (f x) (f y) = a x * star (a y) * K x y) (x y z : X) :
    triple K (f x) (f y) (f z) =
      (a x * star (a x)) * (a y * star (a y)) * (a z * star (a z)) *
        triple K x y z := by
  simp only [triple, h]
  ring

/-- Conjugating scalar transport has the same real weight and conjugates
the entire ordered triple. -/
-- Review role: BRIDGE | KernelTriplePhase.triple_conjugating_transport
theorem triple_conjugating_transport (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (h : ∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)) (x y z : X) :
    triple K (f x) (f y) (f z) =
      (a x * star (a x)) * (a y * star (a y)) * (a z * star (a z)) *
        star (triple K x y z) := by
  simp only [triple, h, star_mul]
  ring

/-- All endpoint weights cancel, including nonconstant weights, with no
fixed-base normalization of the original kernel. -/
-- Review role: MAIN | KernelTriplePhase.normalized_weighted_transport
theorem normalized_weighted_transport (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (h : ∀ x y, K (f x) (f y) = a x * star (a y) * K x y)
    (x y z : X) (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    normalizedTriple K (f x) (f y) (f z) = normalizedTriple K x y z := by
  have hd : K (f x) (f x) * K (f y) (f y) * K (f z) (f z) =
      weight a x y z * (K x x * K y y * K z z) := by
    simp only [h, weight]
    ring
  unfold normalizedTriple
  rw [triple_weighted_transport K f a h, hd]
  change (weight a x y z * triple K x y z) /
    (weight a x y z * (K x x * K y y * K z z)) = _
  exact mul_div_mul_left _ _ (weight_ne_zero a x y z hx hy hz)

/-- The normalized triple still records scalar conjugation; cancellation
of the endpoint weights does not remove this distinction. -/
-- Review role: MAIN | KernelTriplePhase.normalized_conjugating_transport
theorem normalized_conjugating_transport (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (h : ∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y))
    (x y z : X) (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    normalizedTriple K (f x) (f y) (f z) = star (normalizedTriple K x y z) := by
  have hd : K (f x) (f x) * K (f y) (f y) * K (f z) (f z) =
      weight a x y z * star (K x x * K y y * K z z) := by
    simp only [h, weight, star_mul]
    ring
  unfold normalizedTriple
  rw [triple_conjugating_transport K f a h, hd, star_div₀]
  change (weight a x y z * star (triple K x y z)) /
    (weight a x y z * star (K x x * K y y * K z z)) = _
  exact mul_div_mul_left _ _ (weight_ne_zero a x y z hx hy hz)

/-- Reversal of a Hermitian kernel triple conjugates its phase. -/
-- Review role: BRIDGE | KernelTriplePhase.triple_reverse
theorem triple_reverse (K : X → X → ℂ)
    (hHermitian : ∀ x y, K y x = star (K x y)) (x y z : X) :
    triple K x z y = star (triple K x y z) := by
  unfold triple
  rw [hHermitian z x, hHermitian y z, hHermitian x y]
  simp only [star_mul]
  ring

/-- Diagonal normalization respects the same Hermitian reversal. -/
-- Review role: BRIDGE | KernelTriplePhase.normalized_reverse
theorem normalized_reverse (K : X → X → ℂ)
    (hHermitian : ∀ x y, K y x = star (K x y)) (x y z : X) :
    normalizedTriple K x z y = star (normalizedTriple K x y z) := by
  unfold normalizedTriple
  rw [triple_reverse K hHermitian, star_div₀]
  congr 1
  simp only [star_mul, ← hHermitian x x, ← hHermitian y y, ← hHermitian z z]
  ring

/-- A nonreal Hermitian triple cannot be reversed by ordinary weighted
scalar transport. Only the three tested nonzero weights are required. -/
-- Review role: MAIN | KernelTriplePhase.no_weighted_reversal
theorem no_weighted_reversal (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (hHermitian : ∀ x y, K y x = star (K x y))
    (h : ∀ x y, K (f x) (f y) = a x * star (a y) * K x y)
    (x y z : X) (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0)
    (hfx : f x = x) (hfy : f y = z) (hfz : f z = y)
    (hnonreal : (normalizedTriple K x y z).im ≠ 0) : False := by
  have heq := normalized_weighted_transport K f a h x y z hx hy hz
  rw [hfx, hfy, hfz, normalized_reverse K hHermitian] at heq
  have hi := congrArg Complex.im heq
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply hnonreal
  linarith

/-- The square of either uniform scalar category preserves the normalized
triple. This does not claim that a conjugating first step preserves it. -/
-- Review role: MAIN | KernelTriplePhase.normalized_square_of_semilinear
theorem normalized_square_of_semilinear (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (ha : ∀ x, a x ≠ 0)
    (h : (∀ x y, K (f x) (f y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y))) (x y z : X) :
    normalizedTriple K (f (f x)) (f (f y)) (f (f z)) = normalizedTriple K x y z := by
  rcases h with h | h
  · rw [normalized_weighted_transport K f a h _ _ _ (ha _) (ha _) (ha _),
      normalized_weighted_transport K f a h _ _ _ (ha _) (ha _) (ha _)]
  · rw [normalized_conjugating_transport K f a h _ _ _ (ha _) (ha _) (ha _),
      normalized_conjugating_transport K f a h _ _ _ (ha _) (ha _) (ha _), star_star]

/-- A calculated scalar-conjugating square contradicts a nonreal triple,
even without a Hermitian kernel or a literal permutation of the three labels.
The square law may itself carry arbitrary nonvanishing endpoint weights. -/
-- Review role: MAIN | KernelTriplePhase.no_semilinear_conjugating_square
theorem no_semilinear_conjugating_square (K : X → X → ℂ) (f : X → X)
    (a b : X → ℂ) (ha : ∀ x, a x ≠ 0)
    (h : (∀ x y, K (f x) (f y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)))
    (hsquare : ∀ x y, K (f (f x)) (f (f y)) = b x * star (b y) * star (K x y))
    (x y z : X) (hx : b x ≠ 0) (hy : b y ≠ 0) (hz : b z ≠ 0)
    (hnonreal : (normalizedTriple K x y z).im ≠ 0) : False := by
  have hfixed := normalized_square_of_semilinear K f a ha h x y z
  have hconj := normalized_conjugating_transport K (fun x => f (f x)) b hsquare
    x y z hx hy hz
  have hi := congrArg Complex.im (hfixed.symm.trans hconj)
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply hnonreal
  linarith

/-- If a required reversing transport is the square of a transport in either
scalar category, a single nonreal Hermitian triple obstructs it. -/
-- Review role: MAIN | KernelTriplePhase.no_semilinear_reversing_square
theorem no_semilinear_reversing_square (K : X → X → ℂ) (f : X → X) (a : X → ℂ)
    (hHermitian : ∀ x y, K y x = star (K x y)) (ha : ∀ x, a x ≠ 0)
    (h : (∀ x y, K (f x) (f y) = a x * star (a y) * K x y) ∨
      (∀ x y, K (f x) (f y) = a x * star (a y) * star (K x y)))
    (x y z : X) (hfx : f (f x) = x) (hfy : f (f y) = z) (hfz : f (f z) = y)
    (hnonreal : (normalizedTriple K x y z).im ≠ 0) : False := by
  have heq := normalized_square_of_semilinear K f a ha h x y z
  rw [hfx, hfy, hfz, normalized_reverse K hHermitian] at heq
  have hi := congrArg Complex.im heq
  simp only [Complex.star_def, Complex.conj_im] at hi
  apply hnonreal
  linarith

end Drk.FPL.KernelTriplePhase
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
