import Drk.Papers.DistinguishedReproducingKernel.ReturnInvariant
import Drk.Papers.DistinguishedReproducingKernel.RecursiveResponse
import Drk.Papers.NoFreeParameters.EulerAlgebra

/-!
One structure for the data every downstream theorem consumes.

A `ReturnRealization` is a skew generator `Q`, a nontrivial two-term
transport `aI + bQ` that returns the kernel exactly, and a state `u` with
nonzero response `Q u`. Everything the earlier `ScalarConclusions`,
`Conclusions` and `joint_recursive_consequences` bundles asserted is now a
theorem ABOUT this structure: the frequency `ω`, the relation `Q² = −ω²`,
the invariant `a² + ω²b² = 1`, zero kernel defect, `ℝ[Q] ≅ ℂ`, the Euler
half-return and the positive full return.

The structure's fields are exactly the inputs the DRK datum has not yet
been shown to supply. In particular, no theorem here derives the two-term
form, skewness, or the nonzero response from `ClosureProposal`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL

open Drk.DRK Filter Topology
open scoped Drk.RealScalars

structure ReturnRealization (X H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ] where
  /-- The generator of the return. -/
  Q : H →L[ℂ] H
  /-- Skew-adjointness; supplied by `ofFlow` from a kernel-preserving flow. -/
  skew : Q.adjoint = -Q
  a : ℝ
  b : ℝ
  /-- The return must genuinely involve `Q`. -/
  hb : b ≠ 0
  /-- Exact return of the maintained kernel by `aI + bQ` (C2). -/
  returns : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b)
  /-- A state with nonzero response. -/
  u : H
  response_ne : Q u ≠ 0

namespace ReturnRealization

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

variable (R : ReturnRealization X H)

/-- The actual return transport. -/
def T : H →L[ℂ] H := ReturnInvariant.twoTerm R.Q R.a R.b

theorem gram : R.T.adjoint * R.T = 1 :=
  (ReturnInvariant.returns_iff_gram R.T).mp R.returns

theorem defect_zero (z w : X) : ReturnInvariant.kernelDefect R.T z w = 0 :=
  (ReturnInvariant.returns_iff_defect_zero R.T).mp R.returns z w

theorem inverse_identity (x : H) :
    ((2 * R.a : ℝ) : ℂ) • R.T x - R.T (R.T x) = x :=
  ReturnInvariant.twoTerm_inverse_identity R.Q R.skew R.a R.b R.returns x

theorem u_ne_zero : R.u ≠ 0 := by
  intro h
  exact R.response_ne (by simp [h])

theorem nontrivial (R : ReturnRealization X H) : Nontrivial H :=
  ⟨⟨R.Q R.u, 0, R.response_ne⟩⟩

theorem sq_lt_one : R.a ^ 2 < 1 :=
  ReturnInvariant.sq_lt_one_of_return R.Q R.skew R.hb R.returns R.response_ne

/-- The frequency, explicit rather than existential. -/
def ω : ℝ := Real.sqrt ((1 - R.a ^ 2) / R.b ^ 2)

theorem ω_sq_arg_pos : 0 < (1 - R.a ^ 2) / R.b ^ 2 :=
  div_pos (sub_pos.mpr R.sq_lt_one) (sq_pos_of_ne_zero R.hb)

theorem ω_pos : 0 < R.ω := Real.sqrt_pos.mpr R.ω_sq_arg_pos

theorem ω_sq : R.ω ^ 2 = (1 - R.a ^ 2) / R.b ^ 2 := Real.sq_sqrt R.ω_sq_arg_pos.le

/-- The negative quadratic relation, derived from exact return and nonzero response. -/
theorem quad : R.Q * R.Q = (-(R.ω ^ 2 : ℝ) : ℂ) • 1 := by
  rw [ReturnInvariant.quadratic_of_return R.Q R.skew R.hb R.returns]
  have h : ((R.a ^ 2 - 1) / R.b ^ 2 : ℝ) = -(R.ω ^ 2) := by
    rw [R.ω_sq]
    ring
  rw [h, Complex.ofReal_neg]

/-- The same relation with real scalars, as the Euler algebra consumes it. -/
theorem quad_real : R.Q * R.Q = (-(R.ω ^ 2)) • (1 : H →L[ℂ] H) := by
  change R.Q * R.Q = (Complex.ofReal (-(R.ω ^ 2))) • 1
  simpa only [Complex.ofReal_neg] using R.quad

/-- The coefficient invariant of exact return. -/
theorem ellipse : R.a ^ 2 + R.ω ^ 2 * R.b ^ 2 = 1 := by
  rw [R.ω_sq, div_mul_cancel₀ _ (pow_ne_zero 2 R.hb)]
  ring

theorem algebra_finrank : Module.finrank ℝ (Algebra.adjoin ℝ {R.Q}) = 2 := by
  haveI := R.nontrivial
  exact EulerAlgebra.generated_algebra_dimension R.Q R.ω_pos R.quad_real

theorem normalized_square :
    EulerAlgebra.normalized R.Q R.ω * EulerAlgebra.normalized R.Q R.ω = -1 :=
  EulerAlgebra.normalized_mul R.Q R.ω_pos R.quad_real

theorem exp_formula (t : ℝ) :
    NormedSpace.exp (t • R.Q) =
      Real.cos (t * R.ω) • (1 : H →L[ℂ] H) +
        Real.sin (t * R.ω) • EulerAlgebra.normalized R.Q R.ω :=
  EulerAlgebra.exponential_formula R.Q R.ω_pos R.quad_real t

theorem euler_half_return : NormedSpace.exp ((Real.pi / R.ω) • R.Q) + 1 = 0 :=
  EulerAlgebra.euler_half_return R.Q R.ω_pos R.quad_real

theorem positive_full_return :
    0 < 2 * Real.pi / R.ω ∧ NormedSpace.exp ((2 * Real.pi / R.ω) • R.Q) = 1 :=
  EulerAlgebra.positive_full_return R.Q R.ω_pos R.quad_real

section Constructors

/-- Skewness is supplied by a differentiable family of kernel-preserving
transports through the identity. -/
def ofFlow (U : ℝ → H →L[ℂ] H) (Q : H →L[ℂ] H) (hzero : U 0 = 1)
    (hderiv : ∀ v : H, HasDerivAt (fun t => U t v) (Q v) 0)
    (hflow : ∀ᶠ t in 𝓝 (0 : ℝ), KernelTransport.ReturnsKernel (U t))
    (a b : ℝ) (hb : b ≠ 0)
    (hreturn : KernelTransport.ReturnsKernel (ReturnInvariant.twoTerm Q a b))
    (u : H) (hu : Q u ≠ 0) : ReturnRealization X H :=
  ⟨Q, ReturnInvariant.skew_of_kernel_flow U Q hzero hderiv hflow, a, b, hb, hreturn, u, hu⟩

omit [CompleteSpace H] in
/-- A nonzero phase contribution balanced against the horizontal response
forces a nonzero response. -/
theorem response_ne_of_balance {K : Type*} [AddCommGroup K]
    (Q : H →L[ℂ] H) (u : H) (horizontal : H →+ K) (phase : K)
    (hphase : phase ≠ 0) (hbalance : horizontal (Q u) + phase = 0) : Q u ≠ 0 := by
  intro hz
  apply hphase
  simpa [hz] using hbalance

end Constructors

section Orbit

variable {K F : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ K] [NormedSpace ℝ F] in
/-- Along an actual reproductive history, identifying the returned kernel
with the Gram kernel of a transport at every admitted state gives exact
return of that transport at every produced state. -/
theorem returns_along_orbit (P : ClosureProposal K F) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (kernelValue : K → X → X → ℂ)
    (hmaintained : ∀ z w, kernelValue P.kernel z w = RKHS.kernel H z w 1)
    (T : F → H →L[ℂ] H)
    (hgram : ∀ x, D.admitted x → ∀ z w,
      kernelValue (ReturnBalance.kernelReturn P x) z w =
        WholeStateResponse.gramReturn (T x) z w)
    {s : F} (hs : D.admitted s) (n : ℕ) :
    KernelTransport.ReturnsKernel (T (RecursiveResponse.orbit P n s)) := by
  intro z w
  have hx := RecursiveResponse.orbit_admitted P D B hs n
  have hout := RecursiveResponse.orbit_output P D B hs n
  change WholeStateResponse.gramReturn (T (RecursiveResponse.orbit P n s)) z w = _
  rw [← hgram _ hx z w, ReturnBalance.kernelReturn_of_output P hout, hmaintained]

omit [NormedSpace ℝ K] [NormedSpace ℝ F] in
/-- The realization at every produced state of one history. Its inputs are
the data supplied at every admitted state; nothing is inferred from one
event to the next. This replaces the former `joint_recursive_consequences`. -/
def alongOrbit (P : ClosureProposal K F) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) (kernelValue : K → X → X → ℂ)
    (hmaintained : ∀ z w, kernelValue P.kernel z w = RKHS.kernel H z w 1)
    (Q : F → H →L[ℂ] H) (hskew : ∀ x, D.admitted x → (Q x).adjoint = -(Q x))
    (a b : F → ℝ) (hb : ∀ x, D.admitted x → b x ≠ 0)
    (hgram : ∀ x, D.admitted x → ∀ z w,
      kernelValue (ReturnBalance.kernelReturn P x) z w =
        WholeStateResponse.gramReturn (ReturnInvariant.twoTerm (Q x) (a x) (b x)) z w)
    (u : F → H) (hu : ∀ x, D.admitted x → Q x (u x) ≠ 0)
    {s : F} (hs : D.admitted s) (n : ℕ) : ReturnRealization X H :=
  ⟨Q (RecursiveResponse.orbit P n s),
    hskew _ (RecursiveResponse.orbit_admitted P D B hs n),
    a (RecursiveResponse.orbit P n s), b (RecursiveResponse.orbit P n s),
    hb _ (RecursiveResponse.orbit_admitted P D B hs n),
    returns_along_orbit P D B kernelValue hmaintained
      (fun y => ReturnInvariant.twoTerm (Q y) (a y) (b y)) hgram hs n,
    u (RecursiveResponse.orbit P n s),
    hu _ (RecursiveResponse.orbit_admitted P D B hs n)⟩

omit [CompleteSpace H] in
/-- The nonzero-response input at an orbit point, obtained from the coupled
horizontal/phase balance of `RecursiveResponse.recursive_balance` when the
horizontal derivative along the transported variation is identified with
`Q u` and the phase contribution is nonzero. -/
theorem response_ne_of_recursive_balance (P : ClosureProposal K F)
    (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hdiff : ∀ s, D.admitted s →
      DifferentiableAt ℝ (WholeStateResponse.producedState P) s)
    {horizontal : F → H} {phase : F → ℝ} {joint : H × ℝ → K}
    (dH : F → F →L[ℝ] H) (dV : F → F →L[ℝ] ℝ) (dJoint : F → H × ℝ →L[ℝ] K)
    (hformula : ∀ x, D.admitted x →
      ReturnBalance.kernelReturn P x = joint (horizontal x, phase x))
    (hH : ∀ x, D.admitted x → HasFDerivAt horizontal (dH x) x)
    (hV : ∀ x, D.admitted x → HasFDerivAt phase (dV x) x)
    (hJoint : ∀ x, D.admitted x →
      HasFDerivAt joint (dJoint x) (horizontal x, phase x))
    {s v : F} (hv : RecursiveResponse.AdmittedVariation P D s v)
    (Q : F → H →L[ℂ] H) (u : F → H) (n : ℕ)
    (hidentify : dH (RecursiveResponse.orbit P n s) (RecursiveResponse.transport P n s v) =
      Q (RecursiveResponse.orbit P n s) (u (RecursiveResponse.orbit P n s)))
    (hphase : dJoint (RecursiveResponse.orbit P n s)
      (0, dV (RecursiveResponse.orbit P n s) (RecursiveResponse.transport P n s v)) ≠ 0) :
    Q (RecursiveResponse.orbit P n s) (u (RecursiveResponse.orbit P n s)) ≠ 0 := by
  have hbalance : dJoint (RecursiveResponse.orbit P n s)
      (dH (RecursiveResponse.orbit P n s) (RecursiveResponse.transport P n s v), 0) +
      dJoint (RecursiveResponse.orbit P n s)
      (0, dV (RecursiveResponse.orbit P n s) (RecursiveResponse.transport P n s v)) = 0 :=
    RecursiveResponse.recursive_balance P D B hdiff dH dV dJoint hformula hH hV hJoint hv n
  rw [hidentify] at hbalance
  intro hz
  rw [hz] at hbalance
  have h0 : dJoint (RecursiveResponse.orbit P n s) (0, 0) = 0 := (dJoint _).map_zero
  rw [h0, zero_add] at hbalance
  exact hphase hbalance

end Orbit

end ReturnRealization
end Drk.FPL
