import Lean
import Drk.Papers.NoFreeParameters.ReturnSupplierBridge
import Drk.Papers.NoFreeParameters.CH2BalancedReturn
import Drk.Papers.NoFreeParameters.KernelBoundaryResponse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

set_option backward.isDefEq.respectTransparency false
local instance : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
namespace ReadOnlyIsotropicSelection
open Matrix
open scoped InnerProductSpace

def flip {n : ℕ} (k : Fin (n+2)) : Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  Matrix.diagonal (fun i => if i=k then -1 else 1)

def axisMatrix (n : ℕ) (α β : ℂ) : Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  Matrix.diagonal (fun i => if i=0 then α else β)

theorem off_diagonal_zero {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    {i j : Fin (n+2)} (hij : i ≠ j) : Q i j = 0 := by
  by_cases hj : j = 0
  · have hi : i ≠ 0 := by simpa [hj] using hij
    have he := congrArg (fun M : Matrix (Fin (n+2)) (Fin (n+2)) ℂ => M i j)
      (hflip i hi)
    simp only [flip, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    simp [Ne.symm hij] at he
    linear_combination -he / 2
  · have he := congrArg (fun M : Matrix (Fin (n+2)) (Fin (n+2)) ℂ => M i j)
      (hflip j hj)
    simp only [flip, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    simp [hij] at he
    linear_combination he / 2

theorem horizontal_diagonal_equal {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    {i j : Fin (n+2)} (hi : i ≠ 0) (hj : j ≠ 0) :
    Q i i = Q j j := by
  have he := hswap i j hi hj i i
  simpa using he.symm

theorem axis_form_of_covariance {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s) :
    Q = axisMatrix n (Q 0 0) (Q 1 1) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i=0
    · subst i
      simp [axisMatrix]
    · simpa [axisMatrix, hi] using horizontal_diagonal_equal Q hswap hi (by simp : (1 : Fin (n+2)) ≠ 0)
  · simp [axisMatrix, hij, off_diagonal_zero Q hflip hij]

theorem axis_trace (n : ℕ) (α β : ℂ) :
    (axisMatrix n α β).trace = α + (n+1 : ℕ)*β := by
  simp [axisMatrix, Matrix.trace, Fin.sum_univ_succ]

theorem axis_square_rates (n : ℕ) (α β : ℂ) (ω : ℝ)
    (hq : axisMatrix n α β * axisMatrix n α β =
      (-(ω^2 : ℝ) : ℂ) • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)) :
    α^2 = -((ω : ℂ)^2) ∧ β^2 = -((ω : ℂ)^2) := by
  constructor
  · have h := congrArg (fun M : Matrix (Fin (n+2)) (Fin (n+2)) ℂ => M 0 0) hq
    simpa [axisMatrix, Matrix.diagonal_mul_diagonal, pow_two] using h
  · have h := congrArg (fun M : Matrix (Fin (n+2)) (Fin (n+2)) ℂ => M 1 1) hq
    simpa [axisMatrix, Matrix.diagonal_mul_diagonal, pow_two] using h

theorem multiplicity_one_of_balance {m : ℕ} {α β : ℂ} (hβ : β ≠ 0)
    (hsquare : α^2 = β^2) (hbalance : α+(m:ℂ)*β=0) : m=1 := by
  have hα : α = -(m:ℂ)*β := by linear_combination hbalance
  have hprod : (((m:ℂ)^2)-1)*β^2=0 := by
    rw [hα] at hsquare
    linear_combination hsquare
  have hm2 : (m:ℂ)^2=1 := by
    have hz := (mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 hβ)
    exact sub_eq_zero.mp hz
  have hmreal : (m:ℝ)^2=1 := by exact_mod_cast hm2
  have hmreal1 : (m:ℝ)=1 := by nlinarith [sq_nonneg ((m:ℝ)-1), Nat.cast_nonneg (α:=ℝ) m]
  exact_mod_cast hmreal1

theorem dimension_two_of_covariance_trace_quadratic {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    {ω : ℝ} (hω : 0 < ω)
    (hq : Q*Q = (-(ω^2 : ℝ) : ℂ) • 1)
    (htrace : Q.trace = 0) : n+2=2 := by
  have hform := axis_form_of_covariance Q hflip hswap
  rw [hform] at hq htrace
  obtain ⟨hα, hβ⟩ := axis_square_rates n (Q 0 0) (Q 1 1) ω hq
  have hb : Q 1 1 ≠ 0 := by
    intro hz
    rw [hz] at hβ
    have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    exact (neg_ne_zero.mpr (pow_ne_zero 2 hw)) (by simpa using hβ.symm)
  have hm := multiplicity_one_of_balance (m := n+1) hb (hα.trans hβ.symm)
    (by simpa [axis_trace] using htrace)
  omega

#print axioms dimension_two_of_covariance_trace_quadratic

def trigEntry (c : ℂ) (t : ℝ) : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ)*c

def eulerMatrix {n : ℕ} (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (t : ℝ) :=
  (Real.cos t : ℂ) • (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) + (Real.sin t : ℂ) • Q

theorem axis_euler (n : ℕ) (α β : ℂ) (t : ℝ) :
    eulerMatrix (axisMatrix n α β) t =
      axisMatrix n (trigEntry α t) (trigEntry β t) := by
  ext i j
  change (Real.cos t : ℂ)*(1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) i j +
    (Real.sin t : ℂ)*(axisMatrix n α β) i j = _
  by_cases hij : i=j
  · subst j
    by_cases hi : i=0 <;> simp [axisMatrix, trigEntry, hi]
  · simp [axisMatrix, hij]

theorem axis_det (n : ℕ) (α β : ℂ) :
    (axisMatrix n α β).det = α*β^(n+1) := by
  simp [axisMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]

theorem trigEntry_deriv_zero (c : ℂ) :
    HasDerivAt (trigEntry c) c 0 := by
  convert (Real.hasDerivAt_cos 0).ofReal_comp.add
    ((Real.hasDerivAt_sin 0).ofReal_comp.mul_const c) using 1
  norm_num

theorem balance_of_det_euler (n : ℕ) (α β : ℂ)
    (hdet : ∀ t : ℝ, (eulerMatrix (axisMatrix n α β) t).det = 1) :
    α + (n+1 : ℕ)*β = 0 := by
  have hd : HasDerivAt (fun t : ℝ => trigEntry α t * trigEntry β t ^ (n+1))
      (α+(n+1 : ℕ)*β) 0 := by
    simpa [Pi.mul_def, trigEntry] using
      (trigEntry_deriv_zero α).mul ((trigEntry_deriv_zero β).fun_pow (n+1))
  have hc : HasDerivAt (fun t : ℝ => trigEntry α t * trigEntry β t ^ (n+1)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        simpa only [axis_euler, axis_det] using hdet t)
  exact hd.unique hc

theorem trace_zero_of_covariance_det_euler {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    (hdet : ∀ t : ℝ, (eulerMatrix Q t).det = 1) :
    Q.trace = 0 := by
  have hf := axis_form_of_covariance Q hflip hswap
  have hb := balance_of_det_euler n (Q 0 0) (Q 1 1) (by
    intro t
    simpa only [← hf] using hdet t)
  rw [hf, axis_trace]
  exact hb

theorem dimension_two_of_covariance_det_euler {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    (hquad : Q*Q = -1)
    (hdet : ∀ t : ℝ, (eulerMatrix Q t).det = 1) :
    n+2=2 := by
  exact dimension_two_of_covariance_trace_quadratic Q hflip hswap
    (ω := 1) (by norm_num) (by simpa using hquad)
    (trace_zero_of_covariance_det_euler Q hflip hswap hdet)

def balanced4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![Complex.I, -Complex.I, Complex.I, -Complex.I]

theorem balanced4_square : balanced4 * balanced4 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [balanced4, Matrix.diagonal_mul_diagonal]

theorem balanced4_trace : balanced4.trace = 0 := by
  norm_num [balanced4, Matrix.trace, Fin.sum_univ_succ]

theorem balanced4_euler_det (t : ℝ) : (eulerMatrix balanced4 t).det = 1 := by
  have hform : eulerMatrix balanced4 t = Matrix.diagonal
      ![trigEntry Complex.I t, trigEntry (-Complex.I) t,
        trigEntry Complex.I t, trigEntry (-Complex.I) t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [eulerMatrix, balanced4, trigEntry]
  have hp : trigEntry Complex.I t * trigEntry (-Complex.I) t = 1 := by
    have ht : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq t
    calc
      _ = (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 := by
        simp only [trigEntry]
        calc
          _ = (Real.cos t : ℂ)^2 - (Real.sin t : ℂ)^2 * Complex.I^2 := by ring
          _ = _ := by simp
      _ = 1 := ht
  rw [hform, Matrix.det_diagonal]
  simpa [Fin.prod_univ_succ, ← mul_assoc] using congrArg (fun z : ℂ => z * z) hp

theorem balanced4_not_horizontal_covariant :
    ¬ (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
      ∀ r s, balanced4 ((Equiv.swap i j) r) ((Equiv.swap i j) s) = balanced4 r s) := by
  intro h
  have he := h 1 2 (by decide) (by decide) 1 1
  have hi := congrArg Complex.im he
  change (1 : ℝ) = -1 at hi
  norm_num at hi

theorem source_common_phase_two_determinant :
    (axisMatrix 0 Complex.I Complex.I).det = -1 := by
  norm_num [axis_det]

#print axioms axis_form_of_covariance
#print axioms balance_of_det_euler
#print axioms dimension_two_of_covariance_det_euler
#print axioms balanced4_not_horizontal_covariant
#print axioms balanced4_square
#print axioms balanced4_trace
#print axioms balanced4_euler_det
#print axioms source_common_phase_two_determinant


theorem represented_euler_formula
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {n : ℕ}
    (J : A) (hJ : J*J = -1)
    (ρ : A →ₐ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (t : ℝ) :
    ρ (NormedSpace.exp (t • J)) = eulerMatrix (ρ J) t := by
  rw [Drk.FPL.ConjunctiveReturn.exponential_formula J (w := 1)
    (by norm_num) (by simpa using hJ)]
  simp only [map_add, map_smul, map_one, Drk.FPL.ConjunctiveReturn.normalized,
    inv_one, one_smul, mul_one]
  rfl

theorem dimension_two_from_existing_euler
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {n : ℕ}
    (Q : A) {ω : ℝ} (hω : 0 < ω)
    (hquad : Q*Q = (-(ω^2)) • (1 : A))
    (ρ : A →ₐ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 →
      flip k * ρ (Drk.FPL.ConjunctiveReturn.normalized Q ω) =
      ρ (Drk.FPL.ConjunctiveReturn.normalized Q ω) * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 → ∀ r s,
      ρ (Drk.FPL.ConjunctiveReturn.normalized Q ω) ((Equiv.swap i j) r) ((Equiv.swap i j) s) =
      ρ (Drk.FPL.ConjunctiveReturn.normalized Q ω) r s)
    (hdet : ∀ t : ℝ,
      (ρ (NormedSpace.exp (t • Drk.FPL.ConjunctiveReturn.normalized Q ω))).det = 1) :
    n+2=2 := by
  have hJ := Drk.FPL.ConjunctiveReturn.normalized_mul Q hω hquad
  apply dimension_two_of_covariance_det_euler
    (ρ (Drk.FPL.ConjunctiveReturn.normalized Q ω)) hflip hswap
  · simpa only [map_mul, map_neg, map_one] using congrArg ρ hJ
  · intro t
    rw [← represented_euler_formula _ hJ ρ t]
    exact hdet t

theorem complete_factorization_of_matrix_conditions {n : ℕ}
    (Q : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hflip : ∀ k, k ≠ 0 → flip k * Q = Q * flip k)
    (hswap : ∀ i j, i ≠ 0 → j ≠ 0 →
      ∀ r s, Q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = Q r s)
    (hquad : Q*Q = -1)
    (hdet : ∀ t : ℝ, (eulerMatrix Q t).det = 1)
    {r : ℝ} (hr : r ≠ 0) :
    ∀ v : Drk.FPL.KernelBoundaryResponse.Chart (n+1),
      v ∈ Drk.FPL.KernelBoundaryResponse.horizontal
        (Drk.FPL.KernelBoundaryResponse.center (n+1) r) →
      ∃ c : ℂ, c • Drk.FPL.KernelBoundaryResponse.seed n = v := by
  have hn := dimension_two_of_covariance_det_euler Q hflip hswap hquad hdet
  have hn0 : n=0 := by omega
  subst n
  intro v hv
  exact ⟨v 1, Drk.FPL.KernelBoundaryResponse.centered_two_factorization hr v hv⟩

#print axioms represented_euler_formula
#print axioms dimension_two_from_existing_euler
#print axioms complete_factorization_of_matrix_conditions


def horizontalRotation4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0; 0,0,1,0; 0,-1,0,0; 0,0,0,1]

theorem horizontalRotation4_gram :
    horizontalRotation4.conjTranspose * horizontalRotation4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [horizontalRotation4, Matrix.mul_apply, Fin.sum_univ_succ]

theorem horizontalRotation4_det : horizontalRotation4.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [horizontalRotation4, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Matrix.cons_val_two]

theorem horizontalRotation4_fixes_radial :
    ∀ i : Fin 4, horizontalRotation4 i 0 = (1 : Matrix (Fin 4) (Fin 4) ℂ) i 0 := by
  intro i
  fin_cases i <;> norm_num [horizontalRotation4, Matrix.one_apply]

theorem balanced4_not_commute_volume_preserving_horizontal_rotation :
    horizontalRotation4 * balanced4 ≠ balanced4 * horizontalRotation4 := by
  intro h
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 1 2) h
  simp only [balanced4, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  change (1 : ℂ)*Complex.I = (-Complex.I)*1 at he
  have hi := congrArg Complex.im he
  norm_num at hi

#print axioms horizontalRotation4_gram
#print axioms horizontalRotation4_det
#print axioms horizontalRotation4_fixes_radial
#print axioms balanced4_not_commute_volume_preserving_horizontal_rotation

end ReadOnlyIsotropicSelection

/-!
Checked after the unchanged IsotropicSelection companion by
scripts/check_contrapositive_matrix_bridge.py. Only its covariance, diagonal-rate
and scalar-balance lemmas are used; its forward dimension theorem is not called.
-/

namespace Drk.FPL.ContrapositiveMatrixBridge
open Drk.DRK Drk.DRK.ReturnInvariant Drk.FPL.ContrapositiveSelection
open ReadOnlyIsotropicSelection

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- Same represented generator, same covariance and trace balance, now with
an existential defect in the actual RKHS kernel as the conclusion. The two
coordinate modes do not have to be lifted to eigenvectors in the RKHS. -/
theorem kernel_defect_of_represented_dimension_ne_two
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0) {u : H} (hu : Q u ≠ 0) {n : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ) :
    let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
    (∀ k, k ≠ 0 → flip k * ρ q = ρ q * flip k) →
    (∀ i j, i ≠ 0 → j ≠ 0 → ∀ r s,
      ρ q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = ρ q r s) →
    (ρ q).trace = 0 → n+2 ≠ 2 →
    ∃ z w : X, kernelDefect (twoTerm Q a b) z w ≠ 0 := by
  dsimp only
  intro hflip hswap htrace hne
  by_contra! hzero
  have hreturn := (returns_iff_defect_zero _).mpr hzero
  obtain ⟨ω, hω, hquad, _⟩ := negative_quadratic_of_return Q hQ hb hreturn hu
  let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
  have hsub : q * q = (-(ω ^ 2)) • 1 := by
    apply Subtype.ext
    change Q * Q = Complex.ofReal (-(ω ^ 2)) • 1
    simpa only [Complex.ofReal_neg] using hquad
  have hmatrix : ρ q * ρ q = (-(ω ^ 2 : ℝ) : ℂ) • 1 := by
    have hh := congrArg ρ hsub
    simp only [map_mul, map_smul, map_one] at hh
    change ρ q * ρ q = Complex.ofReal (-(ω ^ 2)) • 1 at hh
    simpa only [Complex.ofReal_neg] using hh
  have hform := axis_form_of_covariance (ρ q) hflip hswap
  rw [hform] at hmatrix htrace
  obtain ⟨hr, hs⟩ := axis_square_rates n (ρ q 0 0) (ρ q 1 1) ω hmatrix
  have hs0 : ρ q 1 1 ≠ 0 := by
    intro hz
    rw [hz] at hs
    have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
    exact (neg_ne_zero.mpr (pow_ne_zero 2 hw)) (by simpa using hs.symm)
  have hm := multiplicity_one_of_balance (m := n+1) hs0 (hr.trans hs.symm)
    (by simpa only [axis_trace] using htrace)
  exact hne (by omega)

/-- Actual datum return discharges the zero-defect side. The existing
determinant-one Euler theorem supplies trace balance, rather than requesting
it again. The state is arbitrary; input and successor need not coincide. -/
theorem dimension_two_of_represented_transition
    {Kernel State : Type*} [Zero Kernel]
    (P : ClosureProposal Kernel State) (D : P.AdmittedDomain)
    (R : KernelRealization P H X)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q)
    {a b : ℝ} (hb : b ≠ 0) {u : H} (hu : Q u ≠ 0) {n : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    {state next : State} {k : Kernel}
    (hout : P.action state = some (k, next))
    (htransition : D.Transition state next)
    (hgram : ∀ z w, R.evaluate k z w =
      inner ℂ (twoTerm Q a b (RKHS.kerFun H z 1))
        (twoTerm Q a b (RKHS.kerFun H w 1))) :
    let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
    (∀ k, k ≠ 0 → flip k * ρ q = ρ q * flip k) →
    (∀ i j, i ≠ 0 → j ≠ 0 → ∀ r s,
      ρ q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = ρ q r s) →
    (∀ t : ℝ, (eulerMatrix (ρ q) t).det = 1) → n+2 = 2 := by
  dsimp only
  intro hflip hswap hdet
  have htrace := trace_zero_of_covariance_det_euler _ hflip hswap hdet
  by_contra hne
  obtain ⟨z, w, hdefect⟩ := kernel_defect_of_represented_dimension_ne_two
    Q hQ hb hu ρ hflip hswap htrace hne
  exact hdefect ((returns_iff_defect_zero _).mp
    (exact_return_of_transition P D R _ hout htransition hgram) z w)

#print axioms kernel_defect_of_represented_dimension_ne_two
#print axioms dimension_two_of_represented_transition
end Drk.FPL.ContrapositiveMatrixBridge

/-!
Checked after the unchanged original matrix companion and contrapositive
bridge. This endpoint consumes existing ScalarConclusions, not a new Gram
formula, skewness proof, frequency, response witness or mixed-return event.
-/

namespace Drk.FPL.ReturnSupplierMatrixBridge
set_option backward.isDefEq.respectTransparency false
open Drk.DRK Drk.DRK.ReturnInvariant Drk.FPL.ReturnSupplierBridge
open ReadOnlyIsotropicSelection
open Filter Topology

/-- Use the existing Euler formula to turn determinant preservation of the
represented algebra exponential into trace balance. The positive frequency is
only a time change; no kernel normalization is introduced. Horizontal
covariance is not an input to this trace identity. -/
theorem trace_zero_of_represented_flow
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {n : ℕ}
    (Q : A) {ω : ℝ} (hω : 0 < ω)
    (hquad : Q * Q = (-(ω ^ 2)) • (1 : A))
    (ρ : A →ₐ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hdet : ∀ t : ℝ, (ρ (NormedSpace.exp (t • Q))).det = 1) :
    (ρ Q).trace = 0 := by
  let J := ConjunctiveReturn.normalized Q ω
  have hJ : J * J = -1 := ConjunctiveReturn.normalized_mul Q hω hquad
  have heuler : ∀ t : ℝ, (eulerMatrix (ρ J) t).det = 1 := by
    intro t
    rw [← represented_euler_formula J hJ ρ t]
    simpa only [J, ConjunctiveReturn.normalized, smul_smul, div_eq_mul_inv]
      using hdet (t / ω)
  have hz := TraceReturn.trace_zero_of_euler_determinant (ρ J)
    (Eventually.of_forall heuler)
  have hsmul : ω⁻¹ • (ρ Q).trace = 0 := by
    simp only [J, ConjunctiveReturn.normalized, map_smul] at hz
    change (∑ i, ω⁻¹ • ρ Q i i) = 0 at hz
    change ω⁻¹ • (∑ i, ρ Q i i) = 0
    rw [Finset.smul_sum]
    exact hz
  exact (smul_eq_zero.mp hsmul).resolve_left (inv_ne_zero hω.ne')

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

local instance : NormedRing (H →L[ℂ] H) := ContinuousLinearMap.toNormedRing
local instance : NormedAlgebra ℝ (H →L[ℂ] H) := NormedAlgebra.complexToReal
local instance (Q : H →L[ℂ] H) : NormedRing (Algebra.adjoin ℝ {Q}) :=
  Subalgebra.normedRing _
local instance (Q : H →L[ℂ] H) : NormedAlgebra ℝ (Algebra.adjoin ℝ {Q}) :=
  Subalgebra.toNormedAlgebra _
local instance (Q : H →L[ℂ] H) : IsTopologicalRing (Algebra.adjoin ℝ {Q}) :=
  NonUnitalSeminormedRing.toIsTopologicalRing

include X in
/-- Connect the alternative directly to existing joint-return conclusions.
The SAME algebra generated by Q is used throughout. A frequency, skewness,
nonzero response, exact return, Gram formula and `b ≠ 0` are all supplied by
earlier theorems. Candidate representation, its horizontal covariance and its
complex determinant-one flow remain explicit construction inputs. -/
theorem dimension_two_of_existing_scalar_return
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) {n : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ) :
    let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
    (∀ k, k ≠ 0 → flip k * ρ q = ρ q * flip k) →
    (∀ i j, i ≠ 0 → j ≠ 0 → ∀ r s,
      ρ q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = ρ q r s) →
    (∀ t : ℝ, (ρ (NormedSpace.exp (t • q))).det = 1) → n+2 = 2 := by
  dsimp only
  intro hflip hswap hdet
  obtain ⟨ω, hω, hquad, hb, hreturn⟩ := quarter_return_of_scalar_conclusions (X := X) h
  let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
  have hsub : q * q = (-(ω ^ 2)) • 1 := by
    apply Subtype.ext
    change Q * Q = Complex.ofReal (-(ω ^ 2)) • 1
    simpa only [Complex.ofReal_neg] using hquad
  have htrace := trace_zero_of_represented_flow q hω hsub ρ hdet
  by_contra hne
  obtain ⟨z, w, hdefect⟩ :=
    ContrapositiveMatrixBridge.kernel_defect_of_represented_dimension_ne_two
      (X := X) Q h.1 hb h.2.1 ρ hflip hswap htrace hne (a := 0)
  exact hdefect ((returns_iff_defect_zero _).mp hreturn z w)

/-- End-to-end use of the existing joint-return theorem. Skewness, a nonzero
horizontal response, the quadratic and Euler flow are all obtained by CALLING
that theorem here. Its existing analytic inputs are retained visibly.
The representation/covariance/determinant connection is the remaining step. -/
theorem dimension_two_of_joint_return
    {Kernel : Type*} [AddCommGroup Kernel]
    (U : ℝ → H →L[ℂ] H) (Q : H →L[ℂ] H) (hzero : U 0 = 1)
    (hderiv : ∀ v : H, HasDerivAt (fun t => U t v) (Q v) 0)
    (hflow : ∀ᶠ t in 𝓝 (0 : ℝ), KernelTransport.ReturnsKernel (U t))
    {a b : ℝ} (hb : b ≠ 0)
    (hreturn : KernelTransport.ReturnsKernel (twoTerm Q a b))
    (u : H) (horizontalContribution : H →+ Kernel) (phaseContribution : Kernel)
    (hphase : phaseContribution ≠ 0)
    (hbalance : horizontalContribution (Q u) + phaseContribution = 0) {n : ℕ}
    (ρ : Algebra.adjoin ℝ {Q} →ₐ[ℝ] Matrix (Fin (n+2)) (Fin (n+2)) ℂ) :
    let q : Algebra.adjoin ℝ {Q} := ⟨Q, Algebra.subset_adjoin (by simp)⟩
    (∀ k, k ≠ 0 → flip k * ρ q = ρ q * flip k) →
    (∀ i j, i ≠ 0 → j ≠ 0 → ∀ r s,
      ρ q ((Equiv.swap i j) r) ((Equiv.swap i j) s) = ρ q r s) →
    (∀ t : ℝ, (ρ (NormedSpace.exp (t • q))).det = 1) → n+2 = 2 :=
  dimension_two_of_existing_scalar_return (X := X)
    (ConjunctiveReturn.scalar_consequences_of_joint_return U Q hzero hderiv hflow
      hb hreturn u horizontalContribution phaseContribution hphase hbalance) ρ

-- Supplier diagnostic, not a full DRK candidate: real cyclic determinant one
-- cannot be substituted for the complex determinant of the common phase.
example : (returnMatrix 1 0 1).det = 1 ∧
    (eulerMatrix (axisMatrix 0 Complex.I Complex.I) (Real.pi / 2)).det = -1 := by
  constructor
  · norm_num [det_returnMatrix]
  · simpa [eulerMatrix] using source_common_phase_two_determinant

-- The opposite phases required by the balanced CH2 matrix have determinant
-- one at the same mixed point; this is a different matrix from the one above.
example : (eulerMatrix (axisMatrix 0 Complex.I (-Complex.I)) (Real.pi / 2)).det = 1 := by
  norm_num [eulerMatrix, axis_det]

/-- The existing CH2 commutator difference supplies the SAME tangent matrix
and every matrix condition used by the balanced selection test. No covariance,
quadratic, trace or determinant assertion is an input for this CH2 candidate.
This constructs that candidate; it does not assume its dimension for others. -/
-- Review role: BRIDGE | ReturnSupplierMatrixBridge.balanced_conditions_from_commutators
theorem balanced_conditions_from_commutators :
    (CH2LieCommutators.H1 - CH2LieCommutators.H2 = (-1 / 2 : ℝ) •
      (⁅CH2LieCommutators.X1, CH2LieCommutators.Y1⁆ -
        ⁅CH2LieCommutators.X2, CH2LieCommutators.Y2⁆)) ∧
    (∀ u : CH2LieCommutators.Tangent,
      ⁅CH2LieCommutators.H1 - CH2LieCommutators.H2, CH2LieCommutators.X u⁆ =
        CH2LieCommutators.X (CH2BalancedReturn.balancedGenerator.mulVec u)) ∧
    (∀ k : Fin 2, k ≠ 0 → flip k * CH2BalancedReturn.balancedGenerator =
      CH2BalancedReturn.balancedGenerator * flip k) ∧
    (∀ i j : Fin 2, i ≠ 0 → j ≠ 0 → ∀ r s,
      CH2BalancedReturn.balancedGenerator ((Equiv.swap i j) r) ((Equiv.swap i j) s) =
        CH2BalancedReturn.balancedGenerator r s) ∧
    CH2BalancedReturn.balancedGenerator * CH2BalancedReturn.balancedGenerator = -1 ∧
    CH2BalancedReturn.balancedGenerator.trace = 0 ∧
    (∀ t : ℝ, (eulerMatrix CH2BalancedReturn.balancedGenerator t).det = 1) := by
  refine ⟨CH2BalancedReturn.balanced_from_tangent_commutators,
    CH2BalancedReturn.balanced_tangent_action, ?_, ?_,
    CH2BalancedReturn.balanced_square, CH2BalancedReturn.balanced_trace, ?_⟩
  · intro k _
    exact CH2BalancedReturn.balanced_commutes_diagonal _
  · intro i j hi hj r s
    have hij : i = j := by fin_cases i <;> fin_cases j <;> simp_all
    subst j
    simp
  · intro t
    unfold eulerMatrix
    rw [← CH2BalancedReturn.balanced_exp_formula]
    exact CH2BalancedReturn.balanced_exp_det t

#print axioms trace_zero_of_represented_flow
#print axioms dimension_two_of_existing_scalar_return
#print axioms dimension_two_of_joint_return
#print axioms balanced_conditions_from_commutators
end Drk.FPL.ReturnSupplierMatrixBridge

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let relevant (n : Name) := n.toString.startsWith "Drk." || n.toString.startsWith "ReadOnlyIsotropicSelection."
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    unless relevant name do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun n =>
      if relevant n then some n.toString else none
    let bodyDeps := match info.value? (allowOpaque := true) with
      | some v => deps v
      | none => #[]
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString),
      ("type_references", toJson (deps info.type)),
      ("body_references", toJson bodyDeps)])
  IO.FS.writeFile "tmp/return-suppliers/dependencies.json" (Json.pretty (toJson rows))
