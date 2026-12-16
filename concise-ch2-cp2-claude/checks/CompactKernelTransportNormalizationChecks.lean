import Drk.Papers.NoFreeParameters.CompactKernelTransportNormalization

noncomputable section
open Drk.FPL CompactKernelTransportNormalization KernelJetCarrier

-- A nontrivial constant unit phase survives normalization: only the pair
-- multiplier, not the individual multiplier, is forced to be one.
example :
    (∀ z w : Fin 2 → ℂ, kernel true 3 z w =
      Complex.I * star Complex.I * kernel true 3 z w) ∧ Complex.I ≠ 1 := by
  constructor
  · intro z w
    simp
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi

-- Zero weights need not be excluded by an additional hypothesis: the
-- normalized column itself forbids them, even for the constant kernel.
example (a : Bool → ℂ) (hzero : a false = 0)
    (htransport : ∀ x y, (1 : ℂ) = a x * star (a y) * 1) : False := by
  have h := htransport false false
  simp [hzero] at h

-- Fixing the normalized base is essential. This two-point kernel has a
-- nonconstant weighted transport under the base-swapping map, but it is
-- not bare invariant. This is a test of the lemma's hypotheses, not a
-- proposed reproductive construction.
example :
    let K : Bool → Bool → ℂ := fun x y => if x then (if y then 4 else 1) else 1
    let a : Bool → ℂ := fun x => if x then 1 / 2 else 2
    (∀ x, K x false = 1) ∧
      (∀ x y, K (!x) (!y) = a x * star (a y) * K x y) ∧
      K (!false) (!false) ≠ K false false := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases x <;> norm_num
  · intro x y
    cases x <;> cases y <;> norm_num [map_ofNat]
  · norm_num

-- The source kernel has the exact normalized column used by the theorem;
-- both multiplier placements and inverse weights reduce to bare transport.
example (a : (Fin 2 → ℂ) → ℂ) (f : (Fin 2 → ℂ) → (Fin 2 → ℂ))
    (hfix : f 0 = 0)
    (htransport : ∀ z w, kernel true 3 z w =
      a z * star (a w) * kernel true 3 (f z) (f w)) :
    ∀ z w, kernel true 3 (f z) (f w) = kernel true 3 z w := by
  apply exact_of_reverse_weighted_transport (kernel true 3) a f 0 _ hfix htransport
  intro z
  simp [kernel, overlap]

-- Scalar-conjugating transport is deliberately a different category and
-- remains valid, although arbitrary complex-line weights cannot repair it.
example :
    (∀ z w : Fin 2 → ℂ, kernel true 3 (fun i => star (z i)) (fun i => star (w i)) =
      star (kernel true 3 z w)) ∧
    ¬ ∃ a : (Fin 2 → ℂ) → ℂ, ∀ z w : Fin 2 → ℂ,
      kernel true 3 (fun i => star (z i)) (fun i => star (w i)) =
        a z * star (a w) * kernel true 3 z w := by
  refine ⟨OctonionicCompactPhaseAudit.compact_kernel_conjugated, ?_⟩
  rintro ⟨a, ha⟩
  exact no_weighted_compact_conjugation a ha

-- The inverse-weight convention also cannot repair this exact compact
-- scalar kernel, with no precondition that its individual weights be nonzero.
example : ¬ ∃ a : (Fin 2 → ℂ) → ℂ, ∀ z w : Fin 2 → ℂ,
    kernel true 3 (fun i => star (z i)) (fun i => star (w i)) =
      (a z * star (a w))⁻¹ * kernel true 3 z w := by
  rintro ⟨a, ha⟩
  exact no_inverse_weighted_compact_conjugation a ha

#print axioms constant_unit_of_column
#print axioms constant_unit_of_weighted_transport
#print axioms multiplier_pair_eq_one
#print axioms exact_of_weighted_transport
#print axioms exact_of_reverse_weighted_transport
#print axioms exact_of_inverse_weights
#print axioms no_weighted_compact_conjugation
#print axioms no_inverse_weighted_compact_conjugation
