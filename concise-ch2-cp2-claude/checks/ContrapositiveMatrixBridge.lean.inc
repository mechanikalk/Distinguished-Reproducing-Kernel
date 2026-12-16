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
