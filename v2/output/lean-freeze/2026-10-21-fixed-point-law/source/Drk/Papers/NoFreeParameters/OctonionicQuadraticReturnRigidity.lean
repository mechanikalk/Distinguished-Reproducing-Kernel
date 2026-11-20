import Drk.Papers.NoFreeParameters.OctonionicLeftReturnConstruction
import Drk.Papers.NoFreeParameters.ConstructedKernelReturnConnections

/-!
Exact return of the literal octonion-valued endpoint kernel pins more than
the metric. It determines every ordered product and exhausts arbitrary
returns: only the identity and its negative preserve this kernel. The unit
image reconstructs the whole map as a real scalar plus a left imaginary
generator; preservation of the full boundary bracket then kills that
imaginary coefficient. Both remaining signs really preserve the kernel.

Intersecting this discrete classification with first variation is already
enough: every differentiable label orbit has zero response.
No quadratic, Euler frequency or continuity of the entire operator family is
required. The last connection derives eventual exactness from actual
transitions of the same state-dependent carried-kernel action.

The identification is calculated, not a left-multiplication premise. Q is
an arbitrary function: linearity, differentiability, a primitive line and
a complex scalar structure are not assumed. No square relation is needed
for the classification. The global coefficient-kernel identity is the one
extracted by CarriedKernelReturn; this does not assert that every Cayley
geometry uses this kernel or excludes both remaining signs.
-/

noncomputable section
namespace Drk.FPL.OctonionicQuadraticReturnRigidity

open OctonionicBoundaryObstruction
open OctonionicCubicEndpoint (kernel ordered_pair_eq_of_kernel_eq)
open OctonionicRelativePrimitive (leftGenerator leftGenerator_sq)
open Filter Topology

private theorem unit_image_norm (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y) :
    (Q OctonionicCubicEndpoint.one).1 ^ 2 +
      gram (Q OctonionicCubicEndpoint.one).2 (Q OctonionicCubicEndpoint.one).2 = 1 := by
  have h := ordered_pair_eq_of_kernel_eq
    (hreturn OctonionicCubicEndpoint.one OctonionicCubicEndpoint.one)
  rw [OctonionicCubicEndpoint.conj_mul_self, OctonionicCubicEndpoint.conj_mul_self] at h
  have hr := congrArg Prod.fst h
  simpa [OctonionicCubicEndpoint.normSq, OctonionicCubicEndpoint.one, gram] using hr

private theorem conjugate_left_decomposition (a x : Horizontal) :
    octMul (octConj a) x = a.1 • x - leftGenerator a.2 x := by
  apply Prod.ext
  · dsimp [octMul, octConj, leftGenerator, gram]
    simp only [Fin.sum_univ_succ]
    ring
  · funext i
    fin_cases i <;> dsimp [octMul, octConj, leftGenerator, cross] <;> ring

private theorem left_inverse_formula (r : ℝ) (z : Vertical) (x : Horizontal) :
    r • (r • x - leftGenerator z x) +
      leftGenerator z (r • x - leftGenerator z x) =
        (r ^ 2 + gram z z) • x := by
  simp only [map_sub, map_smul, leftGenerator_sq]
  module

/-- Exact kernel values reconstruct an arbitrary function from its unit
image. Real linearity is a consequence of this formula, not a hypothesis. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.return_eq_real_add_left
theorem return_eq_real_add_left (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y) (x : Horizontal) :
    Q x = (Q OctonionicCubicEndpoint.one).1 • x +
      leftGenerator (Q OctonionicCubicEndpoint.one).2 x := by
  have h := ordered_pair_eq_of_kernel_eq (hreturn x OctonionicCubicEndpoint.one)
  have hc : octConj OctonionicCubicEndpoint.one = OctonionicCubicEndpoint.one := by
    simp [octConj, OctonionicCubicEndpoint.one]
  rw [conjugate_left_decomposition, hc, OctonionicCubicEndpoint.one_mul] at h
  have hh := congrArg (fun y => (Q OctonionicCubicEndpoint.one).1 • y +
    leftGenerator (Q OctonionicCubicEndpoint.one).2 y) h
  dsimp only at hh
  rw [left_inverse_formula, unit_image_norm Q hreturn, one_smul] at hh
  exact hh

/-- Full ordered-bracket preservation eliminates the reconstructed imaginary
coefficient. No quarter-square or chosen left-generator formula is supplied. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.unit_image_imaginary_zero
theorem unit_image_imaginary_zero (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y) :
    (Q OctonionicCubicEndpoint.one).2 = 0 := by
  let r := (Q OctonionicCubicEndpoint.one).1
  let z := (Q OctonionicCubicEndpoint.one).2
  have hQ (x : Horizontal) : Q x = r • x + leftGenerator z x :=
    return_eq_real_add_left Q hreturn x
  have hinv (y : Horizontal) : Q (r • y - leftGenerator z y) = y := by
    rw [hQ, left_inverse_formula]
    change ((Q OctonionicCubicEndpoint.one).1 ^ 2 +
      gram (Q OctonionicCubicEndpoint.one).2 (Q OctonionicCubicEndpoint.one).2) • y = y
    rw [unit_image_norm Q hreturn, one_smul]
  apply OctonionicLeftBoundaryDefect.coefficient_zero_of_defect_zero z
  intro x y
  have hb : beta (Q x) (Q (r • y - leftGenerator z y)) =
      beta x (r • y - leftGenerator z y) :=
    congrArg Prod.snd (ordered_pair_eq_of_kernel_eq
      (hreturn (r • y - leftGenerator z y) x))
  rw [hinv, hQ] at hb
  have hsub : beta x (r • y - leftGenerator z y) =
      r • beta x y - beta x (leftGenerator z y) := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (leftGenerator z y),
      beta_add_right, beta_smul_right, beta_smul_right, neg_one_smul]
    rfl
  rw [beta_add_left, beta_smul_left, hsub] at hb
  have hdef : beta (leftGenerator z x) y = -beta x (leftGenerator z y) := by
    apply add_left_cancel (a := r • beta x y)
    simpa only [sub_eq_add_neg] using hb
  change beta (leftGenerator z x) y + beta x (leftGenerator z y) = 0
  rw [hdef, neg_add_cancel]

/-- These are all exact returns of the literal full-valued kernel, even
among arbitrary functions. The two signs are global, not chosen per point. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.return_eq_id_or_neg_id
theorem return_eq_id_or_neg_id (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y) :
    Q = id ∨ Q = fun x => -x := by
  have hz := unit_image_imaginary_zero Q hreturn
  have hr : (Q OctonionicCubicEndpoint.one).1 ^ 2 = 1 := by
    simpa [hz, gram] using unit_image_norm Q hreturn
  rcases sq_eq_one_iff.mp hr with hr | hr
  · left
    funext x
    rw [return_eq_real_add_left Q hreturn x, hr, hz]
    simp [leftGenerator, octMul, gram, cross]
  · right
    funext x
    rw [return_eq_real_add_left Q hreturn x, hr, hz]
    simp [leftGenerator, octMul, gram, cross]

private theorem kernel_neg_neg (x y : Horizontal) : kernel (-x) (-y) = kernel x y := by
  have h : octMul (octConj (-y)) (-x) = octMul (octConj y) x := by
    apply Prod.ext
    · dsimp [octMul, octConj, gram]
      simp only [Fin.sum_univ_succ]
      ring
    · funext i
      fin_cases i <;> dsimp [octMul, octConj, cross] <;> ring
  simp only [kernel, h]

/-- Exact preservation is equivalent to one of the two calculated sign
returns. In particular exactness alone does not exclude those operators. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.exact_return_iff_id_or_neg_id
theorem exact_return_iff_id_or_neg_id (Q : Horizontal → Horizontal) :
    (∀ x y, kernel (Q x) (Q y) = kernel x y) ↔
      Q = id ∨ Q = fun x => -x := by
  refine ⟨return_eq_id_or_neg_id Q, ?_⟩
  rintro (rfl | rfl) x y
  · rfl
  · exact kernel_neg_neg x y

/-- Fixing the same real unit resolves the remaining global sign. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.return_eq_id_of_fixed_one
theorem return_eq_id_of_fixed_one (Q : Horizontal → Horizontal)
    (hreturn : ∀ x y, kernel (Q x) (Q y) = kernel x y)
    (hfixed : Q OctonionicCubicEndpoint.one = OctonionicCubicEndpoint.one) : Q = id := by
  rcases return_eq_id_or_neg_id Q hreturn with h | h
  · exact h
  · have hr := congrArg Prod.fst hfixed
    simp only [h] at hr
    norm_num [OctonionicCubicEndpoint.one] at hr

/-- Near the identity, continuity of a single real coordinate selects the
positive sign for the whole return. No linearity or joint continuity of the
family is used. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.eventually_identity_of_kernel_return
theorem eventually_identity_of_kernel_return (R : ℝ → Horizontal → Horizontal)
    (hzero : R 0 = id)
    (hcontinuous : ContinuousAt (fun t => (R t OctonionicCubicEndpoint.one).1) 0)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y,
      kernel (R t x) (R t y) = kernel x y) :
    ∀ᶠ t in 𝓝 (0 : ℝ), R t = id := by
  have hpos : (0 : ℝ) < (R 0 OctonionicCubicEndpoint.one).1 := by
    simp [hzero, OctonionicCubicEndpoint.one]
  have hp := hcontinuous.eventually (lt_mem_nhds hpos)
  filter_upwards [hreturn, hp] with t ht hpt
  rcases return_eq_id_or_neg_id (R t) ht with h | h
  · exact h
  · norm_num [h, OctonionicCubicEndpoint.one] at hpt

/-- A single differentiable response supplies its own continuity. Its
intersection with exact return forces that same response to vanish, at either
surviving sign. No identity initial value, separate continuity, square,
skew-adjointness or operator-form premise is required. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.response_zero_of_eventual_kernel_return
theorem response_zero_of_eventual_kernel_return (R : ℝ → Horizontal → Horizontal)
    (hreturn : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y,
      kernel (R t x) (R t y) = kernel x y)
    (x v : Horizontal) (hderiv : HasDerivAt (fun t => R t x) v 0) : v = 0 := by
  have hbase := return_eq_id_or_neg_id (R 0) hreturn.self_of_nhds
  have he : (fun t => R t x) =ᶠ[𝓝 (0 : ℝ)] (fun _ => R 0 x) := by
    by_cases hx : x = 0
    · filter_upwards [hreturn] with t ht
      rcases hbase with hzero | hzero <;>
        rcases return_eq_id_or_neg_id (R t) ht with h | h <;> simp [h, hzero, hx]
    · have hne : x ≠ -x := by
        intro h
        have hs : (2 : ℝ) • x = 0 := by
          calc
            _ = x + x := two_smul ℝ x
            _ = x + -x := congrArg (fun y => x + y) h
            _ = 0 := add_neg_cancel x
        exact hx ((smul_eq_zero.mp hs).resolve_left (by norm_num))
      rcases hbase with hzero | hzero
      · have hn := hderiv.continuousAt.eventually_ne (by simpa [hzero] using hne)
        filter_upwards [hreturn, hn] with t ht hnt
        rcases return_eq_id_or_neg_id (R t) ht with h | h
        · simp [h, hzero]
        · exact False.elim (hnt (congrFun h x))
      · have hn := hderiv.continuousAt.eventually_ne (by simpa [hzero] using hne.symm)
        filter_upwards [hreturn, hn] with t ht hnt
        rcases return_eq_id_or_neg_id (R t) ht with h | h
        · exact False.elim (hnt (congrFun h x))
        · simp [h, hzero]
  exact hderiv.unique ((hasDerivAt_const (0 : ℝ) (R 0 x)).congr_of_eventuallyEq he)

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

/-- The actual first output supplies exactness, which exhausts this event's
entire label map as one global sign. No operator-form premise is added. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.transition_return_eq_id_or_neg_id
theorem transition_return_eq_id_or_neg_id {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (Q : State → Horizontal → Horizontal)
    (next : State → State)
    (D : (proposal kernelIn extra Q next).AdmittedDomain)
    {s t : State} (h : D.Transition s t) :
    Q s = id ∨ Q s = fun x => -x :=
  return_eq_id_or_neg_id (Q s)
    (CarriedKernelReturn.exact_return_of_transition _ _ kernelIn extra Q next D h)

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

/-- The exactness premise comes from the actual first outputs of these same
admitted transitions. Thus a nonzero first variation already excludes such
a family, without requiring a quarter period or a quadratic on its carrier.
The literal kernel and calculated carried-return action remain explicit. -/
-- Review role: MAIN | OctonionicQuadraticReturnRigidity.response_zero_of_transition_family
theorem response_zero_of_transition_family {State : Type*}
    (kernelIn : State → Horizontal → Horizontal → Horizontal)
    (extra : State → Prop) (Q : State → Horizontal → Horizontal)
    (next : State → State)
    (D : (proposal kernelIn extra Q next).AdmittedDomain)
    (source : ℝ → State)
    (htransition : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ target, D.Transition (source t) target)
    (x v : Horizontal) (hderiv : HasDerivAt (fun t => Q (source t) x) v 0) : v = 0 := by
  apply response_zero_of_eventual_kernel_return (fun t => Q (source t)) _ x v hderiv
  filter_upwards [htransition] with t ht
  obtain ⟨target, htarget⟩ := ht
  exact CarriedKernelReturn.exact_return_of_transition _ _ kernelIn extra Q next D htarget

end Drk.FPL.OctonionicQuadraticReturnRigidity
