import HilbertPolya.NativePersistentGram
import HilbertPolya.CasimirChannelMetric

/-!
Antipodal symmetry transfers to a pullback metric when the coefficient map
commutes with the same fixed half-turn. Together with weighted-cycle metric
preservation and a nonzero first diagonal entry, this forces standard unitarity.
The requested diagonal positive-weight formulation is also proved explicitly.

The zero-defect theorems below are conditional algebra: their defect
factorization, commuting frame, and weight requirements are explicit hypotheses.
No arithmetic readout is asserted to supply them. Moreover, identifying this swap
with the exact square of the native return imposes the stronger restriction
`c = d = 1` on an injectively intertwined cycle, hence `s = 1/2` for the proposed
Casimir ratio. Native Gram symmetry alone does not construct such a frame.
-/

noncomputable section
namespace HilbertPolya.AntipodalMetricTransfer

open Matrix HilbertPolya.FourChannelReturn HilbertPolya.FourChannelMetric
  HilbertPolya.CasimirChannelMetric HilbertPolya.NativePersistentGram

/-- The fixed two-step permutation of the four marker slots. -/
def antipodalSwap : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]

theorem antipodalSwap_square : antipodalSwap ^ 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antipodalSwap, pow_two, Matrix.mul_apply, Fin.sum_univ_four]

theorem antipodalSwap_conjTranspose : antipodalSwap.conjTranspose = antipodalSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antipodalSwap, Matrix.conjTranspose_apply]

/-- The standard cycle, in either orientation, has this half-turn. -/
theorem standard_cycle_square : cycleMatrix 1 1 ^ 2 = antipodalSwap := by
  rw [cycleMatrix_square]
  rfl

theorem antipodal_conjugation (G : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) :
    (antipodalSwap.conjTranspose * G * antipodalSwap) i j = G (i+2) (j+2) := by
  fin_cases i <;> fin_cases j <;>
    simp [antipodalSwap, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.conjTranspose_apply]

/-- This is derived from the actual maintained-kernel cyclic invariance. -/
theorem gram_antipodal (compact : Bool) (i j : Fin 4) :
    gram compact (i+2) (j+2) = gram compact i j := by
  calc
    gram compact (i+2) (j+2) = gram compact ((i+1)+1) ((j+1)+1) := by
      simp only [add_assoc]
      rfl
    _ = gram compact (i+1) (j+1) := gram_cyclic compact (i+1) (j+1)
    _ = gram compact i j := gram_cyclic compact i j

theorem gram_antipodal_invariant (compact : Bool) :
    antipodalSwap.conjTranspose * gram compact * antipodalSwap = gram compact := by
  ext i j
  rw [antipodal_conjugation, gram_antipodal]

/-- Symmetry of a carrier metric transfers only along a commuting frame. -/
theorem pullback_antipodal_invariant (G J : Matrix (Fin 4) (Fin 4) ℂ)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hJ : antipodalSwap * J = J * antipodalSwap) :
    antipodalSwap.conjTranspose * (J.conjTranspose * G * J) * antipodalSwap =
      J.conjTranspose * G * J := by
  calc
    _ = (J * antipodalSwap).conjTranspose * G * (J * antipodalSwap) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (antipodalSwap * J).conjTranspose * G * (antipodalSwap * J) := by rw [hJ]
    _ = J.conjTranspose * (antipodalSwap.conjTranspose * G * antipodalSwap) * J := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hG]

theorem diagonal_antipodal_weights (w : Fin 4 → ℂ)
    (hw : antipodalSwap.conjTranspose * diagonal w * antipodalSwap = diagonal w) :
    w 0 = w 2 ∧ w 1 = w 3 := by
  have h0 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0) hw
  have h1 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 1 1) hw
  dsimp only at h0 h1
  rw [antipodal_conjugation] at h0 h1
  exact ⟨h0.symm, h1.symm⟩

theorem diagonal_pullback_antipodal_weights (G J : Matrix (Fin 4) (Fin 4) ℂ)
    (w : Fin 4 → ℂ)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hJ : antipodalSwap * J = J * antipodalSwap)
    (hdiag : J.conjTranspose * G * J = diagonal w) :
    w 0 = w 2 ∧ w 1 = w 3 := by
  apply diagonal_antipodal_weights
  simpa only [hdiag] using pullback_antipodal_invariant G J hG hJ

/-- Pullback preservation does not require normalization of the frame. -/
theorem pullback_metric_preserved {n : ℕ}
    (G R : Matrix (Fin n) (Fin n) ℂ) (J : Matrix (Fin n) (Fin 4) ℂ)
    (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hR : R.conjTranspose * G * R = G) (htransport : R * J = J * M) :
    M.conjTranspose * (J.conjTranspose * G * J) * M = J.conjTranspose * G * J := by
  calc
    _ = (J*M).conjTranspose * G * (J*M) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (R*J).conjTranspose * G * (R*J) := by rw [htransport]
    _ = J.conjTranspose * (R.conjTranspose * G * R) * J := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hR]

theorem cycleMatrix_weighted_gram (c d : ℂ) (w : Fin 4 → ℂ) :
    (cycleMatrix c d).conjTranspose * diagonal w * cycleMatrix c d =
      diagonal ![star d * w 3 * d, w 0, star c * w 1 * c, w 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.conjTranspose_apply, Matrix.diagonal]

/-- The unweighted links and antipodal symmetry equalize all four weights. -/
theorem invariant_antipodal_weights_constant (c d : ℂ) (w : Fin 4 → ℂ)
    (hbalance : w 0 = w 2 ∧ w 1 = w 3)
    (hmetric : (cycleMatrix c d).conjTranspose * diagonal w * cycleMatrix c d =
      diagonal w) : ∀ i, w i = w 0 := by
  rw [cycleMatrix_weighted_gram] at hmetric
  have h01 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 1 1) hmetric
  change w 0 = w 1 at h01
  intro i
  fin_cases i
  · rfl
  · exact h01.symm
  · exact hbalance.1.symm
  · exact hbalance.2.symm.trans h01.symm

/-- Only diagonal entries are used; the preserved balanced metric need not be
diagonal, and no reciprocal-entry premise is required. -/
theorem cycleMatrix_unitary_of_balanced_metric
    (K : Matrix (Fin 4) (Fin 4) ℂ) (c d : ℂ)
    (hKswap : antipodalSwap.conjTranspose * K * antipodalSwap = K)
    (hmetric : (cycleMatrix c d).conjTranspose * K * cycleMatrix c d = K)
    (hK0 : K 0 0 ≠ 0) : (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 := by
  have h02 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0) hKswap
  dsimp only at h02
  rw [antipodal_conjugation] at h02
  change K 2 2 = K 0 0 at h02
  have hd := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0) hmetric
  have h01 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 1 1) hmetric
  have hc := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 2 2) hmetric
  have h23 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 3 3) hmetric
  simp [cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.conjTranspose_apply] at hd h01 hc h23
  rw [← h01, h02] at hc
  rw [← h23, h02] at hd
  apply (cycleMatrix_metric_iff c d).mpr
  constructor
  · apply mul_right_cancel₀ hK0
    calc
      (star c * c) * K 0 0 = star c * K 0 0 * c := by ring
      _ = 1 * K 0 0 := by simpa using hc
  · apply mul_right_cancel₀ hK0
    calc
      (star d * d) * K 0 0 = star d * K 0 0 * d := by ring
      _ = 1 * K 0 0 := by simpa using hd

/-- A single nonzero balanced weight suffices for the diagonal special case. -/
theorem cycleMatrix_unitary_of_antipodal_metric (c d : ℂ) (w : Fin 4 → ℂ)
    (hw : w 0 ≠ 0) (hbalance : w 0 = w 2 ∧ w 1 = w 3)
    (hmetric : (cycleMatrix c d).conjTranspose * diagonal w * cycleMatrix c d =
      diagonal w) : (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 := by
  apply cycleMatrix_unitary_of_balanced_metric (diagonal w) c d ?_ hmetric
    (by simpa using hw)
  ext i j
  rw [antipodal_conjugation]
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, hbalance.1, hbalance.2]

/-- A hypothesized scalar defect vanishes at its zero. This lemma does not
derive the factorization from a native or arithmetic readout. -/
theorem intertwining_of_zero_defect (R J M E : Matrix (Fin 4) (Fin 4) ℂ)
    (xi : ℂ) (hdefect : R * J - J * M = xi • E) (hzero : xi = 0) :
    R * J = J * M := by
  apply sub_eq_zero.mp
  simpa only [hzero, zero_smul] using hdefect

/-- No orthogonalization is required: a nonzero first pullback weight and the
two preserved symmetries already suffice. -/
theorem unitary_of_balanced_zero_defect
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ) (c d xi : ℂ)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hJ : antipodalSwap * J = J * antipodalSwap)
    (hweight : (J.conjTranspose * G * J) 0 0 ≠ 0)
    (hR : R.conjTranspose * G * R = G)
    (hdefect : R * J - J * cycleMatrix c d = xi • E) (hzero : xi = 0) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 := by
  apply cycleMatrix_unitary_of_balanced_metric (J.conjTranspose * G * J) c d
    (pullback_antipodal_invariant G J hG hJ) ?_ hweight
  exact pullback_metric_preserved G R J _ hR
    (intertwining_of_zero_defect R J _ E xi hdefect hzero)

/-- Conditional critical-line transfer without a diagonal pullback premise. -/
theorem critical_line_of_balanced_zero_defect
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ) (Xi : ℂ → ℂ)
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hJ : antipodalSwap * J = J * antipodalSwap)
    (hweight : (J.conjTranspose * G * J) 0 0 ≠ 0)
    (hR : R.conjTranspose * G * R = G)
    (hdefect : R * J - J * casimirCycleMatrix s = Xi s • E) (hzero : Xi s = 0) :
    (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1 ∧ s.re = 1/2 := by
  have hu := unitary_of_balanced_zero_defect G R J E
    (casimirChannel s) (casimirReciprocalChannel s) (Xi s)
    hG hJ hweight hR hdefect hzero
  exact ⟨hu, (casimirCycleMatrix_unitary_iff_critical_line s hs0 hs1).mp hu⟩

/-- Conditional transfer with every frame and defect requirement explicit.
Positive diagonal weights are allowed arbitrary common scale. -/
theorem unitary_of_antipodal_zero_defect
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℝ) (c d xi : ℂ)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hJ : antipodalSwap * J = J * antipodalSwap)
    (hdiag : J.conjTranspose * G * J = diagonal (fun i => (w i : ℂ)))
    (hpos : 0 < w 0) (hR : R.conjTranspose * G * R = G)
    (hdefect : R * J - J * cycleMatrix c d = xi • E) (hzero : xi = 0) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 := by
  have htransport := intertwining_of_zero_defect R J _ E xi hdefect hzero
  have hmetric := pullback_metric_preserved G R J _ hR htransport
  rw [hdiag] at hmetric
  apply cycleMatrix_unitary_of_antipodal_metric c d (fun i => (w i : ℂ))
    (by change (w 0 : ℂ) ≠ 0; exact_mod_cast (ne_of_gt hpos))
    (diagonal_pullback_antipodal_weights G J _ hG hJ hdiag) hmetric

/-- The arithmetic symbol is an arbitrary supplied function: the theorem
requires, rather than establishes, its proposed defect factorization. -/
theorem critical_line_of_antipodal_zero_defect
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℝ) (Xi : ℂ → ℂ)
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hJ : antipodalSwap * J = J * antipodalSwap)
    (hdiag : J.conjTranspose * G * J = diagonal (fun i => (w i : ℂ)))
    (hpos : 0 < w 0) (hR : R.conjTranspose * G * R = G)
    (hdefect : R * J - J * casimirCycleMatrix s = Xi s • E) (hzero : Xi s = 0) :
    (casimirCycleMatrix s).conjTranspose * casimirCycleMatrix s = 1 ∧ s.re = 1/2 := by
  have hu := unitary_of_antipodal_zero_defect G R J E w
    (casimirChannel s) (casimirReciprocalChannel s) (Xi s)
    hG hJ hdiag hpos hR hdefect hzero
  exact ⟨hu, (casimirCycleMatrix_unitary_iff_critical_line s hs0 hs1).mp hu⟩

/-- If the same swap is the exact square of the return, injective intertwining
forces the coefficient return to have exactly that square as well. -/
theorem square_eq_swap_of_exact_half_return
    (R J M : Matrix (Fin 4) (Fin 4) ℂ) (hhalf : R ^ 2 = antipodalSwap)
    (hJ : antipodalSwap * J = J * antipodalSwap)
    (hinj : Function.Injective J.mulVec) (htransport : R * J = J * M) :
    M ^ 2 = antipodalSwap := by
  apply (Matrix.mul_right_injective_iff_mulVec_injective).mpr hinj
  calc
    J * M ^ 2 = (J * M) * M := by simp only [pow_two, Matrix.mul_assoc]
    _ = (R * J) * M := by rw [htransport]
    _ = R * (J * M) := Matrix.mul_assoc _ _ _
    _ = R * (R * J) := by rw [htransport]
    _ = R ^ 2 * J := by simp only [pow_two, Matrix.mul_assoc]
    _ = J * antipodalSwap := by rw [hhalf, hJ]

theorem cycle_square_eq_swap_iff (c d : ℂ) :
    cycleMatrix c d ^ 2 = antipodalSwap ↔ c = 1 ∧ d = 1 := by
  constructor
  · intro h
    rw [cycleMatrix_square] at h
    exact ⟨congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 2) h,
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 2 0) h⟩
  · rintro ⟨rfl, rfl⟩
    exact standard_cycle_square

/-- Exact native half-return compatibility is stronger than unitarity: it
selects the single complex parameter 1/2, not the whole critical line. -/
theorem casimir_eq_half_of_exact_half_return
    (R J : Matrix (Fin 4) (Fin 4) ℂ) (s : ℂ) (hs1 : s ≠ 1)
    (hhalf : R ^ 2 = antipodalSwap) (hJ : antipodalSwap * J = J * antipodalSwap)
    (hinj : Function.Injective J.mulVec)
    (htransport : R * J = J * casimirCycleMatrix s) : s = 1/2 := by
  have hsquare := square_eq_swap_of_exact_half_return R J _ hhalf hJ hinj htransport
  have hc := ((cycle_square_eq_swap_iff _ _).mp hsquare).1
  change s / (1-s) = 1 at hc
  have he := (div_eq_iff (sub_ne_zero.mpr hs1.symm)).mp hc
  linear_combination (1/2 : ℂ) * he

/-- The proposed positive, diagonal, commuting frame and zero-defect premises
already imply injectivity. If their swap is the exact native half-return, they
therefore force the single parameter 1/2, with no extra injectivity premise. -/
theorem casimir_eq_half_of_native_zero_defect
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℝ) (Xi : ℂ → ℂ)
    (s : ℂ) (hs1 : s ≠ 1)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hJ : antipodalSwap * J = J * antipodalSwap)
    (hdiag : J.conjTranspose * G * J = diagonal (fun i => (w i : ℂ)))
    (hpos : 0 < w 0) (hR : R.conjTranspose * G * R = G)
    (hhalf : R ^ 2 = antipodalSwap)
    (hdefect : R * J - J * casimirCycleMatrix s = Xi s • E) (hzero : Xi s = 0) :
    s = 1/2 := by
  have htransport := intertwining_of_zero_defect R J _ E (Xi s) hdefect hzero
  have hmetric := pullback_metric_preserved G R J _ hR htransport
  rw [hdiag] at hmetric
  have hbalance := diagonal_pullback_antipodal_weights G J _ hG hJ hdiag
  have heq := invariant_antipodal_weights_constant
    (casimirChannel s) (casimirReciprocalChannel s) _ hbalance hmetric
  have hinj : Function.Injective J.mulVec := by
    intro v u hJu
    have hvu : (diagonal (fun i => (w i : ℂ))).mulVec v =
        (diagonal (fun i => (w i : ℂ))).mulVec u := by
      rw [← hdiag]
      simp only [← Matrix.mulVec_mulVec]
      rw [hJu]
    funext i
    have hi := congrFun hvu i
    simp only [Matrix.mulVec_diagonal] at hi
    apply mul_left_cancel₀ (show (w i : ℂ) ≠ 0 from ?_) hi
    rw [heq i]
    exact_mod_cast (ne_of_gt hpos)
  exact casimir_eq_half_of_exact_half_return R J s hs1 hhalf hJ hinj htransport

end HilbertPolya.AntipodalMetricTransfer
