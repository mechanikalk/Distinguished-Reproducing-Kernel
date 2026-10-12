import Drk.Papers.NoFreeParameters.KernelTriplePhase

/-!
Reconstruct scalar kernel transport from its normalized anchored triple
observable. The label type is arbitrary and can be a real base. A globally
normalized base column and row, K(x,o)=K(o,x)=1, fix the local scalar gauge.
Repeated-anchor triples first recover each diagonal; the remaining triples
then recover every scalar kernel value. Both ordinary and scalar-conjugating
transport are calculated, without supplied endpoint weights or an operator.

Nonzero diagonals are needed only when undoing the triple normalization.
No positive kernel, complex manifold, or geometric dimension is assumed.
The full reproductive datum does not yet supply preservation of this complex
observable by every required H/O base transport. In particular preservation
of a real metric or the absolute values of the triples is insufficient.
-/

noncomputable section
namespace Drk.FPL.KernelTripleTransportReconstruction

open KernelTriplePhase

variable {X : Type*}

private theorem anchored_formula (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1) (x y : X) :
    normalizedTriple K x y o = K x y / (K x x * K y y) := by
  simp [normalizedTriple, triple, hcolumn, hrow]

private theorem repeated_formula (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1) (x : X) :
    normalizedTriple K x o o = (K x x)⁻¹ := by
  simp [normalizedTriple, triple, hcolumn, hrow]

/-- Repeated-anchor observables already recover the diagonal, even when a
zero diagonal is allowed. No off-diagonal transport law is supplied. -/
-- Review role: BRIDGE | KernelTripleTransportReconstruction.diagonal_of_anchored_triples
theorem diagonal_of_anchored_triples (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1)
    (f : X → X) (hfix : f o = o)
    (htriple : ∀ x y, normalizedTriple K (f x) (f y) o =
      normalizedTriple K x y o) (x : X) : K (f x) (f x) = K x x := by
  have h := htriple x o
  rw [hfix, repeated_formula K o hcolumn hrow,
    repeated_formula K o hcolumn hrow] at h
  exact inv_inj.mp h

/-- The same normalized observable reconstructs exact scalar kernel
transport. Its repeated-anchor instances supply diagonal preservation. -/
-- Review role: MAIN | KernelTripleTransportReconstruction.exact_of_anchored_triples
theorem exact_of_anchored_triples (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1)
    (hdiag : ∀ x, K x x ≠ 0) (f : X → X) (hfix : f o = o)
    (htriple : ∀ x y, normalizedTriple K (f x) (f y) o =
      normalizedTriple K x y o) (x y : X) : K (f x) (f y) = K x y := by
  have h := htriple x y
  rw [anchored_formula K o hcolumn hrow, anchored_formula K o hcolumn hrow,
    diagonal_of_anchored_triples K o hcolumn hrow f hfix htriple,
    diagonal_of_anchored_triples K o hcolumn hrow f hfix htriple] at h
  exact (div_left_inj' (mul_ne_zero (hdiag x) (hdiag y))).mp h

/-- In this normalized gauge the anchored observable is equivalent to the
entire scalar kernel transport law, not merely a necessary test of it. -/
-- Review role: MAIN | KernelTripleTransportReconstruction.exact_iff_anchored_triples
theorem exact_iff_anchored_triples (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1)
    (hdiag : ∀ x, K x x ≠ 0) (f : X → X) (hfix : f o = o) :
    (∀ x y, K (f x) (f y) = K x y) ↔
      (∀ x y, normalizedTriple K (f x) (f y) o = normalizedTriple K x y o) := by
  constructor
  · intro h x y
    have ht := normalized_weighted_transport K f (fun _ => 1)
      (by simpa only [star_one, one_mul] using h) x y o one_ne_zero one_ne_zero one_ne_zero
    simpa only [hfix] using ht
  · exact fun h => exact_of_anchored_triples K o hcolumn hrow hdiag f hfix h

/-- A conjugated repeated-anchor observable recovers the conjugated diagonal;
no Hermitian-diagonal hypothesis is silently added. -/
-- Review role: BRIDGE | KernelTripleTransportReconstruction.conjugate_diagonal_of_anchored_triples
theorem conjugate_diagonal_of_anchored_triples (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1)
    (f : X → X) (hfix : f o = o)
    (htriple : ∀ x y, normalizedTriple K (f x) (f y) o =
      star (normalizedTriple K x y o)) (x : X) : K (f x) (f x) = star (K x x) := by
  have h := htriple x o
  rw [hfix, repeated_formula K o hcolumn hrow,
    repeated_formula K o hcolumn hrow, star_inv₀] at h
  exact inv_inj.mp h

/-- Scalar conjugation of the complete anchored observable reconstructs
conjugating kernel transport, with no presumed unitary or antiunitary lift. -/
-- Review role: MAIN | KernelTripleTransportReconstruction.conjugating_of_anchored_triples
theorem conjugating_of_anchored_triples (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1)
    (hdiag : ∀ x, K x x ≠ 0) (f : X → X) (hfix : f o = o)
    (htriple : ∀ x y, normalizedTriple K (f x) (f y) o =
      star (normalizedTriple K x y o)) (x y : X) : K (f x) (f y) = star (K x y) := by
  have h := htriple x y
  rw [anchored_formula K o hcolumn hrow, anchored_formula K o hcolumn hrow,
    conjugate_diagonal_of_anchored_triples K o hcolumn hrow f hfix htriple,
    conjugate_diagonal_of_anchored_triples K o hcolumn hrow f hfix htriple,
    star_div₀, star_mul] at h
  exact (div_left_inj' (mul_ne_zero (star_ne_zero.mpr (hdiag x))
    (star_ne_zero.mpr (hdiag y)))).mp (by simpa only [mul_comm] using h)

/-- The conjugating scalar category is likewise characterized by the
anchored observable. It is not confused with ordinary scalar preservation. -/
-- Review role: MAIN | KernelTripleTransportReconstruction.conjugating_iff_anchored_triples
theorem conjugating_iff_anchored_triples (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1)
    (hdiag : ∀ x, K x x ≠ 0) (f : X → X) (hfix : f o = o) :
    (∀ x y, K (f x) (f y) = star (K x y)) ↔
      (∀ x y, normalizedTriple K (f x) (f y) o = star (normalizedTriple K x y o)) := by
  constructor
  · intro h x y
    have ht := normalized_conjugating_transport K f (fun _ => 1)
      (by simpa only [star_one, one_mul] using h) x y o one_ne_zero one_ne_zero one_ne_zero
    simpa only [hfix] using ht
  · exact fun h => conjugating_of_anchored_triples K o hcolumn hrow hdiag f hfix h

/-- Either uniform category of the anchored observable forces ordinary
scalar preservation by the square, now calculated without weight hypotheses. -/
-- Review role: MAIN | KernelTripleTransportReconstruction.square_exact_of_anchored_triples
theorem square_exact_of_anchored_triples (K : X → X → ℂ) (o : X)
    (hcolumn : ∀ x, K x o = 1) (hrow : ∀ x, K o x = 1)
    (hdiag : ∀ x, K x x ≠ 0) (f : X → X) (hfix : f o = o)
    (htriple : (∀ x y, normalizedTriple K (f x) (f y) o = normalizedTriple K x y o) ∨
      (∀ x y, normalizedTriple K (f x) (f y) o = star (normalizedTriple K x y o)))
    (x y : X) : K (f (f x)) (f (f y)) = K x y := by
  rcases htriple with h | h
  · have ht := exact_of_anchored_triples K o hcolumn hrow hdiag f hfix h
    rw [ht, ht]
  · have ht := conjugating_of_anchored_triples K o hcolumn hrow hdiag f hfix h
    rw [ht, ht, star_star]

end Drk.FPL.KernelTripleTransportReconstruction
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
