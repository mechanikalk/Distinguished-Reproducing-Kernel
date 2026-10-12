import Drk.Papers.NoFreeParameters.OctonionicLeftReturnConstruction
import Drk.Papers.NoFreeParameters.ConstructedKernelReturnConnections

/-!
Exact return of the literal octonion-valued endpoint kernel pins more than
the metric. It determines every ordered product. If a return Q sends its
own image of the real unit to minus that unit, these products force Q to
be left multiplication by a purely imaginary octonion.

The identification is calculated, not a left-multiplication premise. Q is
an arbitrary function: linearity, differentiability, a primitive line and
a complex scalar structure are not assumed. The global coefficient-kernel
identity is the one extracted by CarriedKernelReturn; this does not assert
that every Cayley geometry uses this kernel or this square relation.
-/

noncomputable section
namespace Drk.FPL.OctonionicQuadraticReturnRigidity

open OctonionicBoundaryObstruction
open OctonionicCubicEndpoint (kernel ordered_pair_eq_of_kernel_eq)

private theorem conj_neg_one : octConj (-OctonionicCubicEndpoint.one) = -OctonionicCubicEndpoint.one := by
  simp [OctonionicCubicEndpoint.one, octConj]

private theorem neg_one_mul (x : Horizontal) : octMul (-OctonionicCubicEndpoint.one) x = -x := by
  apply Prod.ext
  · simp [OctonionicCubicEndpoint.one, octMul, gram]
  · funext i
    fin_cases i <;> simp [OctonionicCubicEndpoint.one, octMul, cross, Matrix.vecHead, Matrix.vecTail]

private theorem neg_pure_mul (z : Vertical) (x : Horizontal) :
    -octMul (0, -z) x = octMul (0, z) x := by
  apply Prod.ext
  · simp [octMul, gram]
  · funext i
    fin_cases i <;> dsimp [octMul, cross] <;> ring

/-- Exact return and the negative square at the real unit force its image
to be purely imaginary. No square relation elsewhere is used. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.unit_image_pure
theorem unit_image_pure (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y)
    (hsquare : Q (Q OctonionicCubicEndpoint.one) = -OctonionicCubicEndpoint.one) : (Q OctonionicCubicEndpoint.one).1 = 0 := by
  have h := ordered_pair_eq_of_kernel_eq (hreturn OctonionicCubicEndpoint.one (Q OctonionicCubicEndpoint.one))
  rw [hsquare, conj_neg_one, neg_one_mul, OctonionicCubicEndpoint.mul_one] at h
  have hr := congrArg Prod.fst h
  change -(Q OctonionicCubicEndpoint.one).1 = (Q OctonionicCubicEndpoint.one).1 at hr
  linarith

/-- The actual function is reconstructed from its exact kernel values.
This removes the left-generator identification from the subsequent test. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.return_eq_left_of_square_at_one
theorem return_eq_left_of_square_at_one (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y)
    (hsquare : Q (Q OctonionicCubicEndpoint.one) = -OctonionicCubicEndpoint.one) (x : Horizontal) :
    Q x = octMul (0, (Q OctonionicCubicEndpoint.one).2) x := by
  have h := ordered_pair_eq_of_kernel_eq (hreturn x (Q OctonionicCubicEndpoint.one))
  rw [hsquare, conj_neg_one, neg_one_mul] at h
  have hr := unit_image_pure Q hreturn hsquare
  have hc : octConj (Q OctonionicCubicEndpoint.one) = (0, -(Q OctonionicCubicEndpoint.one).2) := by
    simp [octConj, hr]
  rw [hc] at h
  have hn := congrArg Neg.neg h
  simpa only [neg_neg, neg_pure_mul] using hn

/-- Every return of this kernel fails the negative square already at the
real unit. The operator formula is recovered inside the proof. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.no_exact_return_square_at_one
theorem no_exact_return_square_at_one (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y) :
    Q (Q OctonionicCubicEndpoint.one) ≠ -OctonionicCubicEndpoint.one := by
  intro hsquare
  apply OctonionicLeftReturnConstruction.no_exact_left_generator_return
    (Q OctonionicCubicEndpoint.one).2
  intro x y
  have hx := return_eq_left_of_square_at_one Q hreturn hsquare x
  have hy := return_eq_left_of_square_at_one Q hreturn hsquare y
  simpa only [hx, hy, OctonionicRelativePrimitive.leftGenerator,
    LinearMap.coe_mk, AddHom.coe_mk] using hreturn x y

/-- In particular no arbitrary function with square minus identity can
return this same full-valued kernel. No left/right ansatz remains. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.no_exact_quadratic_return
theorem no_exact_quadratic_return (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y)
    (hsquare : ∀ x, Q (Q x) = -x) : False :=
  no_exact_return_square_at_one Q hreturn (hsquare _)

/-- For a real-linear geometric return, strictly interior source probes
suffice. Scaling recovers the ordered products globally before applying the
same contradiction; no boundary evaluation is assumed. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.no_local_kernel_return_square_at_one
theorem no_local_kernel_return_square_at_one (Q : Horizontal →ₗ[ℝ] Horizontal)
    (hreturn : ∀ x y, OctonionicCubicEndpoint.normSq x < 1 →
      OctonionicCubicEndpoint.normSq y < 1 → kernel (Q x) (Q y) = kernel x y) :
    Q (Q OctonionicCubicEndpoint.one) ≠ -OctonionicCubicEndpoint.one := by
  apply no_exact_return_square_at_one Q
  intro x y
  have hprod := OctonionicLeftReturnConstruction.ordered_pair_of_local_kernel_return
    Q hreturn x y
  unfold OctonionicCubicEndpoint.kernel
  rw [hprod]

open Drk.DRK

/-- An arbitrary state-dependent return of the same carried endpoint kernel.
The returned kernel is calculated; it is not set equal to the target. -/
-- Review role: BRIDGE | OctonionicQuadraticReturnRigidity.proposal
def proposal {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (Q : State → Horizontal → Horizontal)
    (next : State → State) :=
  CarriedKernelReturn.proposal kernel
    ConstructedKernelReturnConnections.octonionic_kernel_nonzero
    kernelIn extra Q next

/-- Apply the same CHn transition-to-kernel calculation. A genuine event
cannot have the quarter-return square, regardless of its internal formula. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.transition_excludes_quarter_at_one
theorem transition_excludes_quarter_at_one {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (Q : State → Horizontal → Horizontal)
    (next : State → State)
    (D : (proposal kernelIn extra Q next).AdmittedDomain)
    {s t : State} (h : D.Transition s t) :
    Q s (Q s OctonionicCubicEndpoint.one) ≠ -OctonionicCubicEndpoint.one := by
  apply no_exact_return_square_at_one (Q s)
  exact CarriedKernelReturn.exact_return_of_transition _ _ kernelIn extra Q next D h

/-- A branch with the same quarter-square at every admitted input is
impossible for this kernel. The square remains explicit, not an axiom
ascribed to the opaque ClosureProposal interface. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.no_branch_of_quarter_at_one
theorem no_branch_of_quarter_at_one {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (Q : State → Horizontal → Horizontal)
    (next : State → State)
    (D : (proposal kernelIn extra Q next).AdmittedDomain)
    (hsquare : ∀ s, D.admitted s →
      Q s (Q s OctonionicCubicEndpoint.one) = -OctonionicCubicEndpoint.one) :
    ¬ D.ReproductiveBranch := by
  intro B
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨t, ht⟩ := B.continues hs
  exact transition_excludes_quarter_at_one kernelIn extra Q next D ht (hsquare s hs)

end Drk.FPL.OctonionicQuadraticReturnRigidity
