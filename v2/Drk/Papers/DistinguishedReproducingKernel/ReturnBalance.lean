-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.DistinguishedReproducingKernel.WholeStateResponse
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
Stationarity of the actual returned kernel and the resulting coupled balance.

The zero derivative follows from local exact return. A differentiable joint
formula for that SAME return gives cancellation of its two contributions.
The two inputs can have different types; only their images in the kernel
space are added. Their identification as intrinsic horizontal/phase responses
and their exhaustiveness (C5–C7) are not supplied by this chain-rule theorem.

Conversely, stationarity everywhere on a connected open chart and one exact
return value imply exact return throughout. Output admission is still needed
to obtain a reproductive branch. No full-datum sufficiency is asserted.
-/

noncomputable section
namespace Drk.DRK.ReturnBalance

open Filter Topology WholeStateResponse

variable {Kernel E : Type*}
    [NormedAddCommGroup Kernel] [NormedSpace ℝ Kernel]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kernel component of the actual partial action, totalized only for calculus. -/
-- Review role: SUPPORT | ReturnBalance.kernelReturn
def kernelReturn (P : ClosureProposal Kernel E) (s : E) : Kernel :=
  (realizedPair P s).1

omit [NormedSpace ℝ Kernel] [NormedSpace ℝ E] in
-- Review role: SUPPORT | ReturnBalance.kernelReturn_of_output
theorem kernelReturn_of_output (P : ClosureProposal Kernel E) {s t : E} {k : Kernel}
    (hout : P.action s = some (k, t)) : kernelReturn P s = k := by
  simp [kernelReturn, realizedPair, hout]

/-- Exact local return has zero derivative without requiring differentiability
of the produced-state component. This is variation in state at fixed K. -/
-- Review role: SUPPORT | ReturnBalance.return_hasFDerivAt_zero
theorem return_hasFDerivAt_zero (P : ClosureProposal Kernel E) {s : E}
    (hreturn : ∀ᶠ x in 𝓝 s, ∃ t, P.action x = some (P.kernel, t)) :
    HasFDerivAt (kernelReturn P) (0 : E →L[ℝ] Kernel) s := by
  apply (hasFDerivAt_const P.kernel s).congr_of_eventuallyEq
  filter_upwards [hreturn] with x hx
  obtain ⟨t, ht⟩ := hx
  exact kernelReturn_of_output P ht

/-- C1/C2 on an open reproductive chart supply stationarity; it is not a new axiom. -/
-- Review role: MAIN | ReturnBalance.return_hasFDerivAt_zero_of_branch
theorem return_hasFDerivAt_zero_of_branch (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch) {s : E}
    (hopen : ∀ᶠ x in 𝓝 s, D.admitted x) :
    HasFDerivAt (kernelReturn P) (0 : E →L[ℝ] Kernel) s := by
  apply return_hasFDerivAt_zero
  filter_upwards [hopen] with x hx
  obtain ⟨t, ht⟩ := B.continues hx
  exact ⟨t, ht.2.1⟩

section ScalarReadout

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- For a real scalar readout on a Hilbert state chart, this is literally a zero
gradient. It is not a claim that the spatial gradient of K(z,w) vanishes. -/
-- Review role: MAIN | ReturnBalance.return_hasGradientAt_zero
theorem return_hasGradientAt_zero (P : ClosureProposal Kernel F)
    (readout : Kernel →L[ℝ] ℝ) {s : F}
    (hreturn : ∀ᶠ x in 𝓝 s, ∃ t, P.action x = some (P.kernel, t)) :
    HasGradientAt (fun x => readout (kernelReturn P x)) 0 s := by
  apply (hasGradientAt_const s (readout P.kernel)).congr_of_eventuallyEq
  filter_upwards [hreturn] with x hx
  obtain ⟨t, ht⟩ := hx
  rw [kernelReturn_of_output P ht]

end ScalarReadout

section Coupled

variable {H V : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiate a verified two-input formula for the actual return. The local
formula is a construction obligation; an arbitrary split is not declared intrinsic. -/
-- Review role: MAIN | ReturnBalance.stationary_balance
theorem stationary_balance (P : ClosureProposal Kernel E) {s : E}
    {horizontal : E → H} {phase : E → V} {joint : H × V → Kernel}
    {dH : E →L[ℝ] H} {dV : E →L[ℝ] V} {dJoint : H × V →L[ℝ] Kernel}
    (hzero : HasFDerivAt (kernelReturn P) (0 : E →L[ℝ] Kernel) s)
    (hformula : ∀ᶠ x in 𝓝 s, kernelReturn P x = joint (horizontal x, phase x))
    (hH : HasFDerivAt horizontal dH s) (hV : HasFDerivAt phase dV s)
    (hJoint : HasFDerivAt joint dJoint (horizontal s, phase s)) (v : E) :
    dJoint (dH v, 0) + dJoint (0, dV v) = 0 := by
  have hcomp : HasFDerivAt (kernelReturn P) (dJoint.comp (dH.prod dV)) s :=
    (hJoint.comp s (hH.prodMk hV)).congr_of_eventuallyEq hformula
  have heq := hcomp.unique hzero
  have hv := congrArg (fun T : E →L[ℝ] Kernel => T v) heq
  simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply] using hv

/-- Balance from an actual reproductive branch, with no separately assumed
stationarity or scalar defect. All contributions concern the same return. -/
-- Review role: MAIN | ReturnBalance.branch_balance
theorem branch_balance (P : ClosureProposal Kernel E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) {s : E} (hopen : ∀ᶠ x in 𝓝 s, D.admitted x)
    {horizontal : E → H} {phase : E → V} {joint : H × V → Kernel}
    {dH : E →L[ℝ] H} {dV : E →L[ℝ] V} {dJoint : H × V →L[ℝ] Kernel}
    (hformula : ∀ᶠ x in 𝓝 s, kernelReturn P x = joint (horizontal x, phase x))
    (hH : HasFDerivAt horizontal dH s) (hV : HasFDerivAt phase dV s)
    (hJoint : HasFDerivAt joint dJoint (horizontal s, phase s)) (v : E) :
    dJoint (dH v, 0) + dJoint (0, dV v) = 0 :=
  stationary_balance P (return_hasFDerivAt_zero_of_branch P D B hopen)
    hformula hH hV hJoint v

omit [NormedSpace ℝ Kernel] in
/-- Nonzero phase CONTRIBUTION to the return forces a nonzero horizontal
contribution. A nonzero phase tangent alone need not have a nonzero image. -/
-- Review role: SUPPORT | ReturnBalance.horizontal_nonzero_of_balance
theorem horizontal_nonzero_of_balance {a b : Kernel} (hbalance : a + b = 0)
    (hphase : b ≠ 0) : a ≠ 0 := by
  intro ha
  exact hphase (by simpa [ha] using hbalance)

end Coupled

/-- A converse at the kernel-component level: stationarity everywhere plus an
exact anchor gives exact return throughout a connected open state chart. -/
-- Review role: ALTERNATIVE | ReturnBalance.exact_return_of_stationary
theorem exact_return_of_stationary (P : ClosureProposal Kernel E) {U : Set E}
    (hopen : IsOpen U) (hconnected : IsPreconnected U)
    (hzero : ∀ x ∈ U, HasFDerivAt (kernelReturn P) (0 : E →L[ℝ] Kernel) x)
    {a : E} (ha : a ∈ U) (hanchor : kernelReturn P a = P.kernel)
    {s : E} (hs : s ∈ U) : kernelReturn P s = P.kernel := by
  have heq := hopen.is_const_of_fderiv_eq_zero hconnected
    (fun x hx => (hzero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hzero x hx).fderiv) hs ha
  exact heq.trans hanchor

/-- At the structural interface, renewed output admission upgrades the preceding
kernel result to a reproductive branch. Intrinsic generation is still separate. -/
-- Review role: ALTERNATIVE | ReturnBalance.branch_of_stationary_return
theorem branch_of_stationary_return (P : ClosureProposal Kernel E)
    (D : P.AdmittedDomain)
    (hopen : IsOpen {x | D.admitted x})
    (hconnected : IsPreconnected {x | D.admitted x})
    (hzero : ∀ x, D.admitted x →
      HasFDerivAt (kernelReturn P) (0 : E →L[ℝ] Kernel) x)
    {a : E} (ha : D.admitted a) (hanchor : kernelReturn P a = P.kernel)
    (hrenew : ∀ x, D.admitted x → D.admitted (P.successor x)) :
    D.ReproductiveBranch := by
  refine ⟨⟨a, ha⟩, ?_⟩
  intro s hs
  obtain ⟨⟨k, t⟩, hout⟩ := D.wellDefined hs
  have hk : k = P.kernel := (kernelReturn_of_output P hout).symm.trans
    (exact_return_of_stationary P hopen hconnected hzero ha hanchor hs)
  refine ⟨t, hs, ?_, ?_⟩
  · simpa only [hk] using hout
  · simpa only [P.successor_of_output hout] using hrenew s hs

end Drk.DRK.ReturnBalance
