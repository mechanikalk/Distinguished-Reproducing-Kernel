import Drk.Papers.NoFreeParameters.ReturnRealization

/-!
Conjunctive closure on one history.

A `ClosedHistory` bundles what the DRK datum says about one actual history:
the return transport `T` returns the kernel exactly (C2), the seed's admitted
response is renewed by `T` (C1, renewed admission), and that admitted
response is the line through the seed (C7 on the produced line). Nothing
about the FORM of `T` is assumed: no skew generator, no two-term shape, no
`b ≠ 0`.

From these, `T u = λ u` with `|λ| = 1` is a theorem. That is the author's
invariant `a² + ω²b² = 1` with `ω = 1`, `a = Re λ`, `b = Im λ`. Recursion
gives `Tⁿ u = λⁿ u`; closure of the history after `N` steps gives
`λᴺ = 1`; two-step closure with a nontrivial first step gives `λ = −1`,
which is `e^{iπ} = −1`. The Euler identity is therefore a statement about a
history that closes in two returns, not about a continuous flow the datum
never supplies.

`ofGramAction` connects the structure to an actual `ClosureProposal` whose
action is the Gram action of `T`, and `orbit_gramAction` identifies the
produced states of that proposal with `Tⁿ u`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL

open Drk.DRK
open scoped InnerProductSpace Drk.RealScalars

structure ClosedHistory (X H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] where
  /-- The actual return transport (the response of the action). -/
  T : H →L[ℂ] H
  /-- C2: exact return of the maintained kernel. -/
  returns : KernelTransport.ReturnsKernel T
  /-- The seed state. -/
  u : H
  u_ne : u ≠ 0
  /-- The admitted response at the seed. -/
  admitted : Submodule ℂ H
  u_mem : u ∈ admitted
  /-- C1: renewed admission of the response. -/
  renewed : ∀ v ∈ admitted, T v ∈ admitted
  /-- C7 on the produced line: the admitted response is the line through the seed. -/
  exhausted : admitted = Submodule.span ℂ {u}

namespace ClosedHistory

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]
variable (C : ClosedHistory X H)

theorem gram : C.T.adjoint * C.T = 1 :=
  (ReturnInvariant.returns_iff_gram C.T).mp C.returns

theorem Tu_mem_line : C.T C.u ∈ Submodule.span ℂ {C.u} :=
  C.exhausted ▸ C.renewed C.u C.u_mem

/-- The eigenvalue of the return on the seed, computed from the kernel pairing. -/
def lam : ℂ := ⟪C.u, C.T C.u⟫_ℂ / ⟪C.u, C.u⟫_ℂ

/-- The return acts on the seed as a scalar. No form of `T` was assumed. -/
theorem eigen : C.T C.u = C.lam • C.u := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp C.Tu_mem_line
  have hu : ⟪C.u, C.u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr C.u_ne
  have hl : C.lam = c := by
    unfold lam
    rw [← hc, inner_smul_right, mul_div_assoc, div_self hu, mul_one]
  rw [hl, hc]

/-- Exact return makes that scalar a unit phase. -/
theorem norm_lam : ‖C.lam‖ = 1 := by
  have h := KernelTransport.norm_preserved C.T C.returns C.u
  rw [C.eigen, norm_smul] at h
  have hu : ‖C.u‖ ≠ 0 := norm_ne_zero_iff.mpr C.u_ne
  exact mul_right_cancel₀ hu (h.trans (one_mul _).symm)

/-- The author's invariant, with `a = Re λ`, `b = Im λ`, `ω = 1`. -/
theorem phase_invariant : C.lam.re ^ 2 + 1 ^ 2 * C.lam.im ^ 2 = 1 := by
  have h2 : ‖C.lam‖ ^ 2 = 1 := by rw [C.norm_lam]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  nlinarith [h2]

omit [CompleteSpace H] in
/-- `Q = i` on the line squares to `−1`; there is nothing to derive. -/
theorem phase_generator_square :
    (Complex.I • (1 : H →L[ℂ] H)) * (Complex.I • 1) = (-(1 ^ 2 : ℝ) : ℂ) • 1 := by
  simp [smul_smul, Complex.I_mul_I]

theorem lam_ne_one_of_strict (h : C.T C.u ≠ C.u) : C.lam ≠ 1 := by
  intro h1
  apply h
  rw [C.eigen, h1, one_smul]

/-- Recursion: the `n`-th return of the seed. -/
theorem orbit_eq (n : ℕ) : (C.T ^ n) C.u = C.lam ^ n • C.u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, C.eigen, smul_smul, pow_succ]

/-- Closure of the history after `N` returns forces a root of unity. -/
theorem closure_pow (N : ℕ) (h : (C.T ^ N) C.u = C.u) : C.lam ^ N = 1 := by
  rw [orbit_eq] at h
  exact smul_left_injective ℂ C.u_ne (h.trans (one_smul ℂ C.u).symm)

/-- Two-step closure with a nontrivial first return: `λ = −1`. -/
theorem euler_of_two_step (hclose : C.T (C.T C.u) = C.u) (hstrict : C.T C.u ≠ C.u) :
    C.lam = -1 := by
  have h2 : C.lam * C.lam = 1 := by
    rw [← pow_two]
    apply C.closure_pow 2
    simpa [pow_two, ContinuousLinearMap.mul_apply] using hclose
  rcases mul_self_eq_one_iff.mp h2 with h | h
  · exact absurd h (C.lam_ne_one_of_strict hstrict)
  · exact h

/-- The Euler identity as the two-step closure of the history. -/
theorem exp_pi_I_eq_lam (hclose : C.T (C.T C.u) = C.u) (hstrict : C.T C.u ≠ C.u) :
    Complex.exp (Real.pi * Complex.I) = C.lam := by
  rw [C.euler_of_two_step hclose hstrict, Complex.exp_pi_mul_I]

theorem T_u_eq_neg (hclose : C.T (C.T C.u) = C.u) (hstrict : C.T C.u ≠ C.u) :
    C.T C.u = -C.u := by
  rw [C.eigen, C.euler_of_two_step hclose hstrict, neg_one_smul]

/-- The admitted response is one complex line. -/
theorem admitted_finrank : Module.finrank ℂ C.admitted = 1 := by
  rw [C.exhausted]
  exact finrank_span_singleton C.u_ne

/-- FPL "Dimension Two" on the closed history: only the count remains an input. -/
theorem dimension_two {n : ℕ} (hcount : Module.finrank ℂ C.admitted = n - 1) : n = 2 := by
  rw [C.admitted_finrank] at hcount
  omega

section GramAction

/-- Build the closed history from an actual proposal whose action is the
Gram action of `T`, with one actual reproductive transition at the seed. -/
def ofGramAction (P : ClosureProposal (X → X → ℂ) H) (D : P.AdmittedDomain)
    (hmaintained : P.kernel = fun z w => RKHS.kernel H z w 1)
    (T : H →L[ℂ] H) {u t : H} (hu : u ≠ 0)
    (hact : P.action u = some (WholeStateResponse.gramReturn T, T u))
    (htransition : D.Transition u t)
    (admitted : Submodule ℂ H) (u_mem : u ∈ admitted)
    (renewed : ∀ v ∈ admitted, T v ∈ admitted)
    (exhausted : admitted = Submodule.span ℂ {u}) : ClosedHistory X H :=
  ⟨T, WholeStateResponse.gram_return_of_transition P D hmaintained T hact htransition,
    u, hu, admitted, u_mem, renewed, exhausted⟩

/-- The produced states of the Gram action are the iterates of `T`. -/
theorem orbit_gramAction (P : ClosureProposal (X → X → ℂ) H) (T : H →L[ℂ] H)
    (hact : ∀ x, P.action x = some (WholeStateResponse.gramReturn T, T x))
    (s : H) (n : ℕ) : RecursiveResponse.orbit P n s = (T ^ n) s := by
  induction n with
  | zero => simp [RecursiveResponse.orbit]
  | succ n ih =>
    rw [RecursiveResponse.orbit, Function.iterate_succ_apply']
    change WholeStateResponse.producedState P (RecursiveResponse.orbit P n s) = _
    rw [WholeStateResponse.producedState_of_output P (hact _), ih, pow_succ',
      ContinuousLinearMap.mul_apply]

end GramAction

end ClosedHistory
end Drk.FPL
