import Drk.Papers.NoFreeParameters.KernelBoundaryResponse

noncomputable section
namespace ReadOnlyIsotropicEulerDefect
open Matrix
open scoped InnerProductSpace
open Drk.FPL.KernelBoundaryResponse

def weights (m : ℕ) (j : Fin (m+2)) : ℂ :=
  if j=0 then Complex.I else -Complex.I / ((m+1 : ℕ) : ℂ)

def Q (m : ℕ) : Matrix (Fin (m+2)) (Fin (m+2)) ℂ :=
  Matrix.diagonal (weights m)

def action {m : ℕ} (d : Fin (m+1) → ℂ) (z : Chart m) : Chart m :=
  WithLp.toLp 2 (fun j => d j * z j)

def quarter (m : ℕ) (z : Chart (m+1)) : Chart (m+1) :=
  action (weights m) z

def probe (m : ℕ) : Chart (m+1) := PiLp.single 2 1 (1/2)

theorem action_of_Q (m : ℕ) (z : Chart (m+1)) :
    quarter m z = WithLp.toLp 2 ((Q m).mulVec (WithLp.ofLp z)) := by
  ext j
  simp [quarter, action, Q, Matrix.mulVec_diagonal]

theorem unit_weights_kernel {m : ℕ} (p : ℕ) (d : Fin (m+1) → ℂ)
    (hd : ∀ j, star (d j)*d j=1) (z w : Chart m) :
    kernel p (action d z) (action d w) = kernel p z w := by
  have hi : inner ℂ (action d w) (action d z) = inner ℂ w z := by
    simp only [action, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [RCLike.inner_apply, map_mul]
    have hu : (starRingEnd ℂ) (d j)*d j=1 := hd j
    calc
      _ = ((starRingEnd ℂ) (d j)*d j)*(z j*(starRingEnd ℂ) (w j)) := by ring
      _ = _ := by rw [hu, one_mul]
  unfold kernel
  rw [hi]

theorem CH2_exact (z w : Chart 1) :
    kernel 2 (quarter 0 z) (quarter 0 w) = kernel 2 z w := by
  apply unit_weights_kernel
  intro j
  fin_cases j <;> norm_num [weights]

theorem CH2_probe :
    kernel 2 (quarter 0 (probe 0)) (quarter 0 (probe 0)) = 64/27 := by
  rw [CH2_exact]
  norm_num [kernel, probe, EuclideanSpace.inner_single_left]

theorem CH3_before : kernel 3 (probe 1) (probe 1) = 256/81 := by
  norm_num [kernel, probe, EuclideanSpace.inner_single_left]

theorem CH3_after :
    kernel 3 (quarter 1 (probe 1)) (quarter 1 (probe 1)) = 65536/50625 := by
  have he : quarter 1 (probe 1) = PiLp.single 2 1 (-Complex.I/4) := by
    ext j
    fin_cases j <;> norm_num [quarter, action, weights, probe]
    ring
  rw [he]
  norm_num [kernel, EuclideanSpace.inner_single_left]

theorem CH3_ratio :
    kernel 3 (quarter 1 (probe 1)) (quarter 1 (probe 1)) =
      (256/625 : ℂ) * kernel 3 (probe 1) (probe 1) := by
  rw [CH3_before, CH3_after]
  norm_num

theorem CH3_defect :
    kernel 3 (quarter 1 (probe 1)) (quarter 1 (probe 1)) -
      kernel 3 (probe 1) (probe 1) = -10496/5625 := by
  rw [CH3_before, CH3_after]
  norm_num

theorem CH4_before : kernel 4 (probe 2) (probe 2) = 1024/243 := by
  norm_num [kernel, probe, EuclideanSpace.inner_single_left]

theorem CH4_after :
    kernel 4 (quarter 2 (probe 2)) (quarter 2 (probe 2)) = 60466176/52521875 := by
  have he : quarter 2 (probe 2) = PiLp.single 2 1 (-Complex.I/6) := by
    ext j
    fin_cases j <;> norm_num [quarter, action, weights, probe]
    ring
  rw [he]
  norm_num [kernel, EuclideanSpace.inner_single_left]

theorem CH4_ratio :
    kernel 4 (quarter 2 (probe 2)) (quarter 2 (probe 2)) =
      (14348907/52521875 : ℂ) * kernel 4 (probe 2) (probe 2) := by
  rw [CH4_before, CH4_after]
  norm_num

theorem CH4_defect :
    kernel 4 (quarter 2 (probe 2)) (quarter 2 (probe 2)) -
      kernel 4 (probe 2) (probe 2) = -39089119232/12762815625 := by
  rw [CH4_before, CH4_after]
  norm_num

theorem horizontal_gain_lt_one {a b h : ℝ}
    (hab : a^2+b^2=1) (hb : b≠0) (hh : 1<h) :
    a^2+(b/h)^2<1 := by
  have hh2 : 1<h^2 := by nlinarith
  have hb2 : 0<b^2 := sq_pos_of_ne_zero hb
  have hf : (b/h)^2<b^2 := by
    rw [div_pow]
    apply (div_lt_iff₀ (by nlinarith : 0<h^2)).2
    nlinarith
  linarith

theorem probe_in_ball (m : ℕ) : ‖probe m‖<1 := by
  norm_num [probe, PiLp.norm_single]

#print axioms action_of_Q
#print axioms CH2_exact
#print axioms CH3_ratio
#print axioms CH3_defect
#print axioms CH4_ratio
#print axioms CH4_defect
#print axioms horizontal_gain_lt_one
#print axioms probe_in_ball
end ReadOnlyIsotropicEulerDefect
