import HilbertPolya.AntipodalMetricTransfer

/-!
Conjugate-antipodal symmetry transfer on the four-channel carrier.

In `AntipodalMetricTransfer`, requiring the frame `J` to commute complex-linearly
with `antipodalSwap` (`S * J = J * S`) while `R^2 = S` forced `M^2 = S`, which
collapsed `c = d = 1` and restricted `casimirCycleMatrix s` to the single threshold
point `s = 1/2`.

This module resolves that collapse by replacing linear swap commutation with the
conjugate-antipodal relation `S * J.map star = J * S`:
1. On `cycleMatrix c d`, conjugation by `S` combined with complex conjugation sends
   `cycleMatrix c d` to `cycleMatrix (star d) (star c)`. Thus `cycleMatrix c d` is
   conjugate-antipodal invariant (`S * (cycleMatrix c d).map star * S = cycleMatrix c d`)
   if and only if `d = star c`, which for `casimirCycleMatrix s` holds on the
   ENTIRE critical line `s.re = 1/2` (not just at `s = 1/2`).
2. Because `NativePersistentGram.gram compact` is both `S`-invariant and entrywise
   real (`(gram compact).map star = gram compact`), any frame `J` satisfying
   `S * J.map star = J * S` has equal channel norms `K 2 2 = K 0 0` for its
   pullback metric `K = Jᴴ * G * J` whenever `G` is real-symmetric and `S`-invariant.
3. Consequently, `Mᴴ * K * M = K` and `K 0 0 ≠ 0` still force `Mᴴ * M = 1` and
   `s.re = 1/2`, while permitting every nonzero frequency `s = 1/2 + i*τ` on the
   critical line.
-/

noncomputable section
namespace HilbertPolya.ConjugateAntipodalTransfer

open Matrix HilbertPolya.FourChannelReturn HilbertPolya.FourChannelMetric
  HilbertPolya.CasimirChannelMetric HilbertPolya.NativePersistentGram
  HilbertPolya.AntipodalMetricTransfer

/-- Entrywise complex conjugation of a matrix. -/
abbrev conjMatrix {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A.map star

theorem antipodalSwap_real : conjMatrix antipodalSwap = antipodalSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjMatrix, antipodalSwap]

/-- Linear conjugation of `cycleMatrix c d` by `antipodalSwap` swaps `c` and `d`. -/
theorem antipodal_cycleMatrix_linear (c d : ℂ) :
    antipodalSwap * cycleMatrix c d * antipodalSwap = cycleMatrix d c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antipodalSwap, cycleMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Linear commutation with `antipodalSwap` forces `c = d`. -/
theorem cycleMatrix_commutes_linear_iff (c d : ℂ) :
    antipodalSwap * cycleMatrix c d * antipodalSwap = cycleMatrix c d ↔ c = d := by
  rw [antipodal_cycleMatrix_linear]
  constructor
  · intro h
    exact (congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 2) h).symm
  · rintro rfl
    rfl

/-- Conjugate-antipodal conjugation of `cycleMatrix c d` sends `(c, d)` to
`(star d, star c)`. -/
theorem antipodal_cycleMatrix_conjugate (c d : ℂ) :
    antipodalSwap * conjMatrix (cycleMatrix c d) * antipodalSwap =
      cycleMatrix (star d) (star c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antipodalSwap, conjMatrix, cycleMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Fin.sum_univ_four]

/-- `cycleMatrix c d` is invariant under the conjugate-antipodal involution
if and only if `d = star c`. Unlike linear commutation (`c = d`), this admits
every unit-modulus phase `c = exp(i θ)`. -/
theorem cycleMatrix_conjugate_invariant_iff (c d : ℂ) :
    antipodalSwap * conjMatrix (cycleMatrix c d) * antipodalSwap =
      cycleMatrix c d ↔ d = star c := by
  rw [antipodal_cycleMatrix_conjugate]
  constructor
  · intro h
    have h30 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 3 0) h
    simpa [cycleMatrix] using h30.symm
  · intro hd
    have hc : star d = c := by rw [hd, star_star]
    rw [hc, hd]

/-- On the Casimir four-channel matrix, conjugate-antipodal invariance holds
on the ENTIRE critical line `s.re = 1/2` (not merely at `s = 1/2`). -/
theorem casimirCycleMatrix_conjugate_invariant_iff_critical_line
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    antipodalSwap * conjMatrix (casimirCycleMatrix s) * antipodalSwap =
      casimirCycleMatrix s ↔ s.re = 1 / 2 := by
  unfold casimirCycleMatrix
  rw [cycleMatrix_conjugate_invariant_iff,
    ← reciprocal_metric_iff_conjugate _ _ (casimirChannel_mul_reciprocal s hs0 hs1),
    ← casimirCycleMatrix, casimirCycleMatrix_unitary_iff_critical_line s hs0 hs1]

/-- Every point `s = 1/2 + i*τ` (`τ : ℝ`) on the critical line satisfies the
conjugate-antipodal symmetry, even for `τ ≠ 0` where `c(s) ≠ 1`. -/
theorem casimirCycleMatrix_critical_line_witness (τ : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    antipodalSwap * conjMatrix (casimirCycleMatrix s) * antipodalSwap =
      casimirCycleMatrix s := by
  intro s
  have hs0 : s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [s] at hre
  have hs1 : s ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num [s] at hre
  apply (casimirCycleMatrix_conjugate_invariant_iff_critical_line s hs0 hs1).mpr
  simp [s]

/-- The native four-marker Gram matrix is entrywise real on both compact signs. -/
theorem gram_real (compact : Bool) : conjMatrix (gram compact) = gram compact := by
  rw [gram_formula]
  ext i j
  cases compact <;> fin_cases i <;> fin_cases j <;>
    norm_num [conjMatrix, map_ofNat]

/-- The native four-marker Gram matrix is Hermitian (and symmetric). -/
theorem gram_transpose (compact : Bool) : (gram compact).transpose = gram compact := by
  rw [gram_formula]
  ext i j
  cases compact <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.transpose_apply]

/-- Conjugating a matrix entrywise and taking `antipodalSwap` conjugation relates
the `(2, 2)` and `(0, 0)` diagonal entries by complex conjugation. -/
theorem conjugate_antipodal_diag_relation (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hK : antipodalSwap.conjTranspose * conjMatrix K * antipodalSwap = K) :
    K 2 2 = star (K 0 0) := by
  have h22 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 2 2) hK
  dsimp only at h22
  rw [antipodal_conjugation] at h22
  simpa [conjMatrix] using h22.symm

/-- If `G` is `S`-invariant and entrywise real (`conjMatrix G = G`), and `J`
satisfies the conjugate-antipodal relation `antipodalSwap * conjMatrix J = J * antipodalSwap`,
then the pullback metric `K = Jᴴ * G * J` satisfies
`antipodalSwapᴴ * conjMatrix K * antipodalSwap = K`. -/
theorem pullback_conjugate_antipodal_invariant (G J : Matrix (Fin 4) (Fin 4) ℂ)
    (hG_swap : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hG_real : conjMatrix G = G)
    (hJ : antipodalSwap * conjMatrix J = J * antipodalSwap) :
    antipodalSwap.conjTranspose * conjMatrix (J.conjTranspose * G * J) * antipodalSwap =
      J.conjTranspose * G * J := by
  have hconj_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
      conjMatrix (A * B) = conjMatrix A * conjMatrix B :=
    Matrix.map_mul (f := starRingEnd ℂ)
  have hconj_ct (A : Matrix (Fin 4) (Fin 4) ℂ) :
      conjMatrix A.conjTranspose = (conjMatrix A).conjTranspose := by
    ext i j
    simp [conjMatrix, Matrix.conjTranspose_apply]
  rw [hconj_mul, hconj_mul, hconj_ct, hG_real]
  calc
    antipodalSwap.conjTranspose * ((conjMatrix J).conjTranspose * G * conjMatrix J) *
        antipodalSwap =
      (conjMatrix J * antipodalSwap).conjTranspose * G * (conjMatrix J * antipodalSwap) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (antipodalSwap * J).conjTranspose * G * (antipodalSwap * J) := by
      have hJ' : conjMatrix J * antipodalSwap = antipodalSwap * J := by
        calc
          conjMatrix J * antipodalSwap =
            antipodalSwap ^ 2 * conjMatrix J * antipodalSwap := by
              rw [antipodalSwap_square, Matrix.one_mul]
          _ = antipodalSwap * (antipodalSwap * conjMatrix J) * antipodalSwap := by
              simp only [pow_two, Matrix.mul_assoc]
          _ = antipodalSwap * (J * antipodalSwap) * antipodalSwap := by rw [hJ]
          _ = antipodalSwap * J * antipodalSwap ^ 2 := by
              simp only [pow_two, Matrix.mul_assoc]
          _ = antipodalSwap * J := by rw [antipodalSwap_square, Matrix.mul_one]
      rw [hJ']
    _ = J.conjTranspose * (antipodalSwap.conjTranspose * G * antipodalSwap) * J := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = J.conjTranspose * G * J := by rw [hG_swap]

/-- For any Hermitian metric `K` (`Kᴴ = K`) satisfying the conjugate-antipodal
symmetry `Sᴴ * conjMatrix K * S = K`, its diagonal entries are real, so
`K 2 2 = star (K 0 0) = K 0 0`. -/
theorem hermitian_conjugate_antipodal_diag_eq (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hHerm : K.IsHermitian)
    (hK : antipodalSwap.conjTranspose * conjMatrix K * antipodalSwap = K) :
    K 2 2 = K 0 0 := by
  have h20 := conjugate_antipodal_diag_relation K hK
  have h00 : star (K 0 0) = K 0 0 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0) hHerm
  exact h20.trans h00

/-- Consequently, `cycleMatrix c d` preserving a Hermitian, conjugate-antipodal
balanced metric `K` with `K 0 0 ≠ 0` is unitary (`Mᴴ * M = 1`), without any
linear `S * K * S = K` requirement! -/
theorem cycleMatrix_unitary_of_conjugate_balanced_metric
    (K : Matrix (Fin 4) (Fin 4) ℂ) (c d : ℂ)
    (hHerm : K.IsHermitian)
    (hK : antipodalSwap.conjTranspose * conjMatrix K * antipodalSwap = K)
    (hmetric : (cycleMatrix c d).conjTranspose * K * cycleMatrix c d = K)
    (hK0 : K 0 0 ≠ 0) : (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 := by
  have h02 : K 2 2 = K 0 0 := hermitian_conjugate_antipodal_diag_eq K hHerm hK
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



/-- Native marker Gram Hermiticity is calculated on both geometric signs. -/
theorem gram_isHermitian (compact : Bool) : (gram compact).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have hr := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A j i) (gram_real compact)
  have ht := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A i j) (gram_transpose compact)
  exact hr.trans ht

/-- Functional reflection exchanges the two channel ratios. -/
theorem casimirCycleMatrix_reflection (s : ℂ) :
    antipodalSwap * casimirCycleMatrix s * antipodalSwap = casimirCycleMatrix (1-s) := by
  rw [casimirCycleMatrix, antipodal_cycleMatrix_linear]
  simp [casimirCycleMatrix, casimirChannel, casimirReciprocalChannel]

/-- Complex conjugation acts on the parameter itself. -/
theorem casimirCycleMatrix_conjugation (s : ℂ) :
    conjMatrix (casimirCycleMatrix s) = casimirCycleMatrix (star s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjMatrix, casimirCycleMatrix, casimirChannel, casimirReciprocalChannel,
      cycleMatrix, Matrix.map_apply]

/-- Conjugate balance of a frame supplies the equal norms used by metric transfer.
No arithmetic factorization or existence of such a frame is asserted here. -/
theorem unitary_of_conjugate_balanced_zero_defect
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ) (c d xi : ℂ)
    (hHerm : G.IsHermitian)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hreal : conjMatrix G = G)
    (hJ : antipodalSwap * conjMatrix J = J * antipodalSwap)
    (hweight : (J.conjTranspose * G * J) 0 0 ≠ 0)
    (hR : R.conjTranspose * G * R = G)
    (hdefect : R * J - J * cycleMatrix c d = xi • E) (hzero : xi = 0) :
    (cycleMatrix c d).conjTranspose * cycleMatrix c d = 1 := by
  apply cycleMatrix_unitary_of_conjugate_balanced_metric (J.conjTranspose * G * J) c d
    (Matrix.isHermitian_conjTranspose_mul_mul J hHerm)
    (pullback_conjugate_antipodal_invariant G J hG hreal hJ) ?_ hweight
  exact pullback_metric_preserved G R J _ hR
    (intertwining_of_zero_defect R J _ E xi hdefect hzero)

theorem critical_line_of_conjugate_balanced_zero_defect
    (G R J E : Matrix (Fin 4) (Fin 4) ℂ) (Xi : ℂ → ℂ)
    (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (hHerm : G.IsHermitian)
    (hG : antipodalSwap.conjTranspose * G * antipodalSwap = G)
    (hreal : conjMatrix G = G)
    (hJ : antipodalSwap * conjMatrix J = J * antipodalSwap)
    (hweight : (J.conjTranspose * G * J) 0 0 ≠ 0)
    (hR : R.conjTranspose * G * R = G)
    (hdefect : R * J - J * casimirCycleMatrix s = Xi s • E) (hzero : Xi s = 0) :
    s.re = 1/2 := by
  apply (casimirCycleMatrix_unitary_iff_critical_line s hs0 hs1).mp
  exact unitary_of_conjugate_balanced_zero_defect G R J E
    (casimirChannel s) (casimirReciprocalChannel s) (Xi s)
    hHerm hG hreal hJ hweight hR hdefect hzero

/-- A concrete parameter-dependent similarity frame, defined off the poles. -/
def parameterFrame (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal ![1-s, 1-s, s, s]

/-- The return intertwines for every parameter away from the two poles.
Thus this exact intertwining is not itself a zero or critical-line condition. -/
theorem parameterFrame_intertwines (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    cycleMatrix 1 1 * parameterFrame s = parameterFrame s * casimirCycleMatrix s := by
  have ht : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycleMatrix, parameterFrame, casimirCycleMatrix, casimirChannel,
      casimirReciprocalChannel, Matrix.mul_apply,
      Matrix.diagonal, hs0, ht, mul_div_cancel₀]

/-- Scalar reflection equals conjugation exactly on the critical line. -/
theorem star_eq_one_sub_iff (s : ℂ) : star s = 1-s ↔ s.re = 1/2 := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith
  · intro h
    apply Complex.ext <;> norm_num [h]

/-- The proposed conjugate frame symmetry has exactly the critical-line locus. -/
theorem parameterFrame_conjugate_iff (s : ℂ) :
    antipodalSwap * conjMatrix (parameterFrame s) = parameterFrame s * antipodalSwap ↔
      s.re = 1/2 := by
  constructor
  · intro h
    apply (star_eq_one_sub_iff s).mp
    have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 2) h
    simpa [antipodalSwap, conjMatrix, parameterFrame, Matrix.mul_apply,
      Matrix.map_apply, Matrix.diagonal, Fin.sum_univ_four] using he
  · intro h
    have he := (star_eq_one_sub_iff s).mpr h
    change (starRingEnd ℂ) s = 1-s at he
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [antipodalSwap, conjMatrix, parameterFrame, Matrix.mul_apply,
        Matrix.map_apply, Matrix.diagonal, Fin.sum_univ_four, he]

/-- The concrete frame is faithful whenever both channel ratios are defined. -/
theorem parameterFrame_injective (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    Function.Injective (parameterFrame s).mulVec := by
  intro v w h
  funext i
  have he := congrFun h i
  simp only [parameterFrame, Matrix.mulVec_diagonal] at he
  apply mul_left_cancel₀ (show ![1-s,1-s,s,s] i ≠ 0 from ?_) he
  fin_cases i <;> simp [hs0, sub_ne_zero.mpr hs1.symm]

/-- The standard marker cycle preserves the native kernel Gram matrix. -/
theorem gram_standard_cycle_invariant (compact : Bool) :
    (cycleMatrix 1 1).conjTranspose * gram compact * cycleMatrix 1 1 = gram compact := by
  rw [gram_formula]
  ext i j
  cases compact <;> fin_cases i <;> fin_cases j <;>
    simp [cycleMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]

/-- Native metric preservation transfers through the frame for every non-pole s. -/
theorem native_parameterFrame_metric (compact : Bool) (s : ℂ)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    (casimirCycleMatrix s).conjTranspose *
      ((parameterFrame s).conjTranspose * gram compact * parameterFrame s) *
        casimirCycleMatrix s =
      (parameterFrame s).conjTranspose * gram compact * parameterFrame s := by
  exact pullback_metric_preserved (gram compact) (cycleMatrix 1 1) (parameterFrame s) _
    (gram_standard_cycle_invariant compact) (parameterFrame_intertwines s hs0 hs1)

/-- No first-channel norm is lost in the native frame away from s=1. -/
theorem native_parameterFrame_weight_ne_zero (compact : Bool) (s : ℂ) (hs1 : s ≠ 1) :
    ((parameterFrame s).conjTranspose * gram compact * parameterFrame s) 0 0 ≠ 0 := by
  have ht : 1-s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hst : star (1-s) ≠ 0 := star_ne_zero.mpr ht
  have he : ((parameterFrame s).conjTranspose * gram compact * parameterFrame s) 0 0 =
      star (1-s) * gram compact 0 0 * (1-s) := by
    simp [parameterFrame, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal, Fin.sum_univ_four]
  rw [he]
  apply mul_ne_zero (mul_ne_zero hst ?_) ht
  rw [gram_formula]
  cases compact <;> norm_num

/-- Family reflection transports the frame between s and 1-s, for every s. -/
theorem parameterFrame_reflection (s : ℂ) :
    antipodalSwap * parameterFrame s = parameterFrame (1-s) * antipodalSwap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antipodalSwap, parameterFrame, Matrix.mul_apply, Matrix.diagonal]

/-- Family conjugation also holds without any critical-line condition. -/
theorem parameterFrame_conjugation (s : ℂ) :
    conjMatrix (parameterFrame s) = parameterFrame (star s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjMatrix, parameterFrame, Matrix.map_apply, Matrix.diagonal]

/-- The conjugate frame is compatible with the exact native half-return
at every point on the critical line, including nonzero frequencies. -/
theorem native_conjugate_frame_witness (compact : Bool) (τ : ℝ) :
    let s : ℂ := (1/2 : ℂ) + (τ : ℂ) * Complex.I
    (cycleMatrix 1 1)^2 = antipodalSwap ∧
    Function.Injective (parameterFrame s).mulVec ∧
    antipodalSwap * conjMatrix (parameterFrame s) = parameterFrame s * antipodalSwap ∧
    cycleMatrix 1 1 * parameterFrame s = parameterFrame s * casimirCycleMatrix s ∧
    ((parameterFrame s).conjTranspose * gram compact * parameterFrame s) 0 0 ≠ 0 := by
  intro s
  have hs0 : s ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [s] at hr
  have hs1 : s ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [s] at hr
  exact ⟨standard_cycle_square, parameterFrame_injective s hs0 hs1,
    (parameterFrame_conjugate_iff s).mpr (by simp [s]),
    parameterFrame_intertwines s hs0 hs1,
    native_parameterFrame_weight_ne_zero compact s hs1⟩

/-- At nonzero frequency the compatible frame really fails the previous
linear same-fiber commutation condition. -/
theorem parameterFrame_not_linear_at_nonzero_frequency (τ : ℝ) (hτ : τ ≠ 0) :
    let s : ℂ := (1/2 : ℂ) + (τ : ℂ) * Complex.I
    antipodalSwap * parameterFrame s ≠ parameterFrame s * antipodalSwap := by
  intro s hlinear
  have hw := native_conjugate_frame_witness true τ
  dsimp only at hw
  have hh := casimir_eq_half_of_exact_half_return (cycleMatrix 1 1) (parameterFrame s) s
    (by intro h; have hr := congrArg Complex.re h; norm_num [s] at hr)
    standard_cycle_square hlinear hw.2.1 hw.2.2.2.1
  have hi := congrArg Complex.im hh
  apply hτ
  simpa [s] using hi

end HilbertPolya.ConjugateAntipodalTransfer
