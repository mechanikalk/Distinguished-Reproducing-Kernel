-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.BoundaryTest
import Drk.Papers.NoFreeParameters.Exhaustion
import Drk.Papers.NoFreeParameters.ScalarResponse
import Drk.Papers.DistinguishedReproducingKernel.KernelTransport
import Drk.Papers.DistinguishedReproducingKernel.ReturnInvariant

/-!
Joint C5–C7 proof target, with C1–C4 and previously proved results available.

The logical target is specified below; it is NOT asserted as a theorem of the
incomplete `ClosureProposal` interface. The concrete theorems establish that
a norm-preserving linear response cannot discard admitted directions, and
derive response exhaustion when the SAME response lands in a finite-dimensional
generated channel, fixes that channel, or has the established skew two-term
form. The last route needs neither finiteness nor fixation. Their hypotheses
are inputs of these optional sufficient lemmas, not requirements imposed on
every DRK solution. Applying them to C7 would require a justified identification
of the geometric boundary response. In particular channel containment is not
renamed C1–C4, nor imposed on all produced-state content.

No scalar-defect construction, C7 hypothesis, or dimension bound is used in
the exhaustion proof. The later dimension corollary retains its complex-line
and geometric response-count inputs.
-/

namespace Drk.FPL.JointResponse

/-- A specification for the intended predicates on one common realization type.
No proof of any clause, implication, or realization is stored in this structure. -/
-- Review role: OPTIONAL TARGET | JointResponse.Requirements
structure Requirements (R : Type*) where
  c1 : R → Prop
  c2 : R → Prop
  c3 : R → Prop
  c4 : R → Prop
  c5 : R → Prop
  c6 : R → Prop
  c7 : R → Prop

namespace Requirements

variable {R : Type*}

-- Review role: OPTIONAL TARGET | JointResponse.Prior
def Prior (Q : Requirements R) (r : R) : Prop :=
  Q.c1 r ∧ Q.c2 r ∧ Q.c3 r ∧ Q.c4 r

-- Review role: OPTIONAL TARGET | JointResponse.Response
def Response (Q : Requirements R) (r : R) : Prop :=
  Q.c5 r ∧ Q.c6 r ∧ Q.c7 r

/-- Open proof obligation: full datum AND C1–C4 may be used simultaneously.
Keeping the full datum is essential: C1–C4 alone are not asserted sufficient. -/
-- Review role: OPTIONAL TARGET | JointResponse.NecessityTarget
def NecessityTarget (Q : Requirements R) (datum : R → Prop) : Prop :=
  ∀ r, datum r → Q.Prior r → Q.Response r

/-- Logical bookkeeping only: joint necessity and necessity of each clause agree.
This asserts no independence between the three clauses. -/
-- Review role: SUPPORT | JointResponse.necessity_iff_each
theorem necessity_iff_each (Q : Requirements R) (datum : R → Prop) :
    Q.NecessityTarget datum ↔
      (∀ r, datum r → Q.Prior r → Q.c5 r) ∧
      (∀ r, datum r → Q.Prior r → Q.c6 r) ∧
      (∀ r, datum r → Q.Prior r → Q.c7 r) := by
  constructor
  · intro h
    exact ⟨fun r hd hp => (h r hd hp).1,
      fun r hd hp => (h r hd hp).2.1, fun r hd hp => (h r hd hp).2.2⟩
  · rintro ⟨h5, h6, h7⟩ r hd hp
    exact ⟨h5 r hd hp, h6 r hd hp, h7 r hd hp⟩

/-- Previously derived C1–C4 are available in the full-datum implication. -/
-- Review role: SUPPORT | JointResponse.from_datum
theorem from_datum (Q : Requirements R) (datum : R → Prop)
    (hprior : ∀ r, datum r → Q.Prior r)
    (hresponse : Q.NecessityTarget datum) :
    ∀ r, datum r → Q.Response r :=
  fun r hd => hresponse r hd (hprior r hd)

/-- Failure of any necessary clause excludes the same realization. -/
-- Review role: SUPPORT | JointResponse.failure_excludes_datum
theorem failure_excludes_datum (Q : Requirements R) (datum : R → Prop)
    (hprior : ∀ r, datum r → Q.Prior r)
    (hresponse : Q.NecessityTarget datum) {r : R}
    (hfailure : ¬ Q.c5 r ∨ ¬ Q.c6 r ∨ ¬ Q.c7 r) : ¬ datum r := by
  intro hd
  obtain ⟨h5, h6, h7⟩ := Q.from_datum datum hprior hresponse r hd
  rcases hfailure with h | h | h
  · exact h h5
  · exact h h6
  · exact h h7

end Requirements

section Response

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- At first order, preservation of a positive response metric prevents loss of
any admitted direction. Identifying this norm with the datum metric is separate. -/
-- Review role: SUPPORT | JointResponse.norm_preserving_response_injective
theorem norm_preserving_response_injective (A : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (hmetric : ∀ x ∈ A, ‖T x‖ = ‖x‖) : Set.InjOn T A := by
  intro x hx y hy hxy
  have hm := hmetric (x - y) (A.sub_mem hx hy)
  rw [map_sub, hxy, sub_self, norm_zero] at hm
  exact sub_eq_zero.mp (norm_eq_zero.mp hm.symm)

/-- A nonzero admitted response cannot be removed while its norm is maintained. -/
-- Review role: SUPPORT | JointResponse.norm_preserving_response_nonzero
theorem norm_preserving_response_nonzero (A : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (hmetric : ∀ x ∈ A, ‖T x‖ = ‖x‖) {x : H} (hx : x ∈ A) (hne : x ≠ 0) :
    T x ≠ 0 := by
  intro hzero
  exact hne ((norm_preserving_response_injective A T hmetric) hx A.zero_mem
    (hzero.trans T.map_zero.symm))

/-- Faithful response handling into a channel it already fixes forces exhaustion.
The channel and response are supplied by a candidate construction; their intrinsic
origin is NOT proved by this algebraic theorem. -/
-- Review role: ALTERNATIVE | JointResponse.exhaustion_of_faithful_channel
theorem exhaustion_of_faithful_channel (R : Exhaustion.ResponseData H)
    (T : H →ₗ[ℂ] H) (hfaithful : Set.InjOn T R.admitted)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber)
    (hfixed : ∀ x ∈ R.absorber, T x = x) : R.C7 := by
  apply le_antisymm
  · intro x hx
    have hTx := hchannel x hx
    have heq : x = T x := hfaithful hx (R.absorber_le hTx) (hfixed (T x) hTx).symm
    exact heq ▸ hTx
  · exact R.absorber_le

/-- C7 follows here from metric preservation plus channel containment/fixity;
it is not a hypothesis of this theorem. -/
-- Review role: ALTERNATIVE | JointResponse.exhaustion_of_metric_preserving_channel
theorem exhaustion_of_metric_preserving_channel (R : Exhaustion.ResponseData H)
    (T : H →ₗ[ℂ] H) (hmetric : ∀ x ∈ R.admitted, ‖T x‖ = ‖x‖)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber)
    (hfixed : ∀ x ∈ R.absorber, T x = x) : R.C7 :=
  exhaustion_of_faithful_channel R T
    (norm_preserving_response_injective R.admitted T hmetric) hchannel hfixed

/-- For a finite-dimensional channel, no fixation/retraction assumption is needed:
an injective linear map into the channel bounds the admitted response dimension,
and the channel is already a subspace of that admitted response. -/
-- Review role: ALTERNATIVE | JointResponse.exhaustion_of_finite_metric_channel
theorem exhaustion_of_finite_metric_channel (R : Exhaustion.ResponseData H)
    [FiniteDimensional ℂ R.absorber] (T : H →ₗ[ℂ] H)
    (hmetric : ∀ x ∈ R.admitted, ‖T x‖ = ‖x‖)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber) : R.C7 := by
  let f : R.admitted →ₗ[ℂ] R.absorber :=
    (T.domRestrict R.admitted).codRestrict R.absorber (fun x => hchannel x x.property)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    exact (norm_preserving_response_injective R.admitted T hmetric)
      x.property y.property (congrArg Subtype.val hxy)
  letI : FiniteDimensional ℂ R.admitted := FiniteDimensional.of_injective f hf
  exact (Submodule.eq_of_le_of_finrank_le R.absorber_le
    (LinearMap.finrank_le_finrank_of_injective hf)).symm

/-- Retains the separate complex-line and CR-count bridges of the existing theorem. -/
-- Review role: ALTERNATIVE | JointResponse.dimension_two_of_metric_preserving_channel
theorem dimension_two_of_metric_preserving_channel (R : Exhaustion.ResponseData H)
    (T : H →ₗ[ℂ] H) (hmetric : ∀ x ∈ R.admitted, ‖T x‖ = ‖x‖)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber) {n : ℕ}
    (hline : Module.finrank ℂ R.absorber = 1)
    (hcount : Module.finrank ℂ R.admitted = n - 1) : n = 2 := by
  letI : FiniteDimensional ℂ R.absorber := FiniteDimensional.of_finrank_eq_succ hline
  exact R.dimension_two (exhaustion_of_finite_metric_channel R T hmetric hchannel)
    hline hcount

/-- Nonzero complex horizontal response has a nonzero real contact response
in the existing Heisenberg candidate. This does not select the horizontal dimension. -/
-- Review role: DIAGNOSTIC | JointResponse.horizontal_phase_response_positive
theorem horizontal_phase_response_positive {x : H} (hx : x ≠ 0) :
    0 < BoundaryTest.omega x (Complex.I • x) := by
  rw [BoundaryTest.omega_mul_I_self]
  positivity

/-- A nonzero real response balanced by this contact pairing requires nonzero
horizontal response. The coupling is the stated candidate's bracket, not a
claimed formula for every DRK action. -/
-- Review role: DIAGNOSTIC | JointResponse.phase_balance_requires_horizontal
theorem phase_balance_requires_horizontal {x : H} {a : ℝ} (ha : a ≠ 0)
    (hbalance : BoundaryTest.omega x (Complex.I • x) + a = 0) : x ≠ 0 := by
  intro hx
  apply ha
  simpa [hx, BoundaryTest.omega] using hbalance

end Response

section Kernel

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H X ℂ]

/-- C2's exact Gram-kernel return supplies the metric preservation used above.
The same transport must land in the stated finite-dimensional channel; these
are explicit construction obligations, not assumed consequences of kernel return. -/
-- Review role: ALTERNATIVE | JointResponse.exhaustion_of_kernel_return
theorem exhaustion_of_kernel_return (R : Exhaustion.ResponseData H)
    [FiniteDimensional ℂ R.absorber]
    (T : H →L[ℂ] H) (hK : DRK.KernelTransport.ReturnsKernel T)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber) : R.C7 :=
  exhaustion_of_finite_metric_channel R T.toLinearMap
    (fun x _ => DRK.KernelTransport.norm_preserved T hK x) hchannel

/-- The direct non-C7-to-kernel-defect implication for the existing finite-channel
response model. No exact-return hypothesis, scalar formula, or detection of every
extra direction is needed. The same transport's channel containment remains an
explicit construction hypothesis; this theorem does not derive it from DRK or
impose it on the entire produced-state response. -/
-- Review role: ALTERNATIVE | JointResponse.kernel_defect_of_not_c7
theorem kernel_defect_of_not_c7 (R : Exhaustion.ResponseData H)
    [FiniteDimensional ℂ R.absorber] (T : H →L[ℂ] H)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber) (hnot : ¬ R.C7) :
    ∃ z w : X, DRK.ReturnInvariant.kernelDefect T z w ≠ 0 := by
  apply DRK.ReturnInvariant.nonzero_gram_has_defect T
  intro hgram
  exact hnot (exhaustion_of_kernel_return R T
    ((DRK.ReturnInvariant.returns_iff_gram T).mpr hgram) hchannel)

/-- For the established skew two-term return, its adjoint is a linear
polynomial in the same transport. Each vector is `2a • T x - T (T x)`.
The existing C7 proof and the Euler-generated response use this same identity. -/
-- Review role: MAIN | JointResponse.twoTerm_return_identity
theorem twoTerm_return_identity (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hK : DRK.KernelTransport.ReturnsKernel (DRK.ReturnInvariant.twoTerm Q a b))
    (x : H) :
    ((2 * a : ℝ) : ℂ) • DRK.ReturnInvariant.twoTerm Q a b x -
      DRK.ReturnInvariant.twoTerm Q a b (DRK.ReturnInvariant.twoTerm Q a b x) = x := by
  let T := DRK.ReturnInvariant.twoTerm Q a b
  have hadj : T.adjoint = ((2 * a : ℝ) : ℂ) • 1 - T := by
    change star (DRK.ReturnInvariant.twoTerm Q a b) = _
    have hs : star Q = -Q := hQ
    simp only [T, DRK.ReturnInvariant.twoTerm, star_add, star_smul,
      star_one, Complex.star_def, Complex.conj_ofReal, hs]
    push_cast
    module
  have hleft := DRK.KernelTransport.adjoint_comp_eq_id T hK
  rw [hadj] at hleft
  simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] using
    congrArg (fun S : H →L[ℂ] H => S x) hleft

/-- The established C7 theorem, now sharing its algebraic core with the
Euler-generated response construction. Its hypotheses are unchanged. -/
-- Review role: MAIN | JointResponse.exhaustion_of_twoTerm_kernel_return
theorem exhaustion_of_twoTerm_kernel_return (R : Exhaustion.ResponseData H)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hK : DRK.KernelTransport.ReturnsKernel (DRK.ReturnInvariant.twoTerm Q a b))
    (hchannel : ∀ x ∈ R.admitted,
      DRK.ReturnInvariant.twoTerm Q a b x ∈ R.absorber) : R.C7 :=
  R.c7_of_return_identity (DRK.ReturnInvariant.twoTerm Q a b) ((2 * a : ℝ) : ℂ)
    (twoTerm_return_identity Q hQ a b hK) hchannel

/-- Non-C7 produces a defect for the same skew two-term transport, with no
finite-dimensional, line, cyclicity or exact-return premise. -/
-- Review role: MAIN | JointResponse.kernel_defect_of_not_c7_twoTerm
theorem kernel_defect_of_not_c7_twoTerm (R : Exhaustion.ResponseData H)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hchannel : ∀ x ∈ R.admitted,
      DRK.ReturnInvariant.twoTerm Q a b x ∈ R.absorber) (hnot : ¬ R.C7) :
    ∃ z w : X, DRK.ReturnInvariant.kernelDefect
      (DRK.ReturnInvariant.twoTerm Q a b) z w ≠ 0 := by
  apply DRK.ReturnInvariant.nonzero_gram_has_defect
  intro hgram
  exact hnot (exhaustion_of_twoTerm_kernel_return R Q hQ a b
    ((DRK.ReturnInvariant.returns_iff_gram _).mpr hgram) hchannel)

omit [CompleteSpace H] in
/-- Symmetry preservation by the generator preserves the admitted response
under every real two-term combination. No angular component is set to zero. -/
-- Review role: SUPPORT | JointResponse.twoTerm_preserves
theorem twoTerm_preserves (A : Submodule ℂ H) (Q : H →L[ℂ] H)
    (hstable : ∀ x ∈ A, Q x ∈ A) (a b : ℝ) :
    ∀ x ∈ A, DRK.ReturnInvariant.twoTerm Q a b x ∈ A := by
  intro x hx
  exact A.add_mem (A.smul_mem (a : ℂ) hx) (A.smul_mem (b : ℂ) (hstable x hx))

/-- For a boundary response preserved by evaluation, construct its absorber
as the actual evaluated image. Exact return and the skew two-term identity
prove exhaustion by the existing contradiction theorem. Channel containment
is now a proved property of that construction, not an additional input.

This is a theorem about the evaluated image, not a proof that the image has
complex dimension one or equals a separately specified primitive absorber. -/
-- Review role: BRIDGE | JointResponse.evaluated_response_c7
theorem evaluated_response_c7 (A : Submodule ℂ H)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hstable : ∀ x ∈ A, DRK.ReturnInvariant.twoTerm Q a b x ∈ A)
    (hK : DRK.KernelTransport.ReturnsKernel (DRK.ReturnInvariant.twoTerm Q a b)) :
    (Exhaustion.ResponseData.evaluated A
      (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap hstable).C7 := by
  by_contra hnot
  obtain ⟨z, w, hdefect⟩ := kernel_defect_of_not_c7_twoTerm _ Q hQ a b
    (fun _ hx => Exhaustion.ResponseData.evaluated_mem A _ hstable hx) hnot
  exact hdefect ((DRK.ReturnInvariant.returns_iff_defect_zero _).mp hK z w)

/-- If exact evaluation fails to identify its image with the stated nonzero
primitive absorber, two actual evaluated boundary responses are independent.
Exact return supplies inclusion of the primitive absorber in the image; no
channel-containment or identification premise is used. This witness violates
`SingleChannel` if that condition is established for this same evaluation.
It is not asserted to be a kernel defect merely for being outside the line. -/
-- Review role: DIAGNOSTIC | JointResponse.absorber_mismatch_has_independent_evaluations
theorem absorber_mismatch_has_independent_evaluations (R : Exhaustion.ResponseData H)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hstable : ∀ v ∈ R.admitted, DRK.ReturnInvariant.twoTerm Q a b v ∈ R.admitted)
    (hK : DRK.KernelTransport.ReturnsKernel (DRK.ReturnInvariant.twoTerm Q a b))
    (hne : ∃ u ∈ R.absorber, u ≠ 0)
    (hmismatch : R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap ≠
      R.absorber) :
    ∃ x ∈ R.admitted, ∃ y ∈ R.admitted,
      LinearIndependent ℂ ![DRK.ReturnInvariant.twoTerm Q a b x,
        DRK.ReturnInvariant.twoTerm Q a b y] := by
  have himage : R.admitted =
      R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap :=
    evaluated_response_c7 R.admitted Q hQ a b hstable hK
  have hLB : R.absorber ≤
      R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap := by
    rw [← himage]
    exact R.absorber_le
  obtain ⟨u, hu, v, hv, _, hindependent⟩ :=
    Exhaustion.independent_pair_of_absorber_mismatch _ _ hLB hne hmismatch
  obtain ⟨x, hx, hxu⟩ := Submodule.mem_map.mp (hLB hu)
  obtain ⟨y, hy, hyv⟩ := Submodule.mem_map.mp hv
  change DRK.ReturnInvariant.twoTerm Q a b x = u at hxu
  change DRK.ReturnInvariant.twoTerm Q a b y = v at hyv
  refine ⟨x, hx, y, hy, ?_⟩
  rw [hxu, hyv]
  exact hindependent

/-- Conditional identification and C7 from a nonzero primitive absorber and
single-channel evaluation of the same return. This is NOT a datum-to-C7
bridge: for a primitive line, the `SingleChannel` input is equivalent to C7
under these return hypotheses (see `single_channel_evaluation_iff_c7`). -/
-- Review role: ALTERNATIVE | JointResponse.identify_evaluated_absorber
theorem identify_evaluated_absorber (R : Exhaustion.ResponseData H)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hstable : ∀ v ∈ R.admitted, DRK.ReturnInvariant.twoTerm Q a b v ∈ R.admitted)
    (hK : DRK.KernelTransport.ReturnsKernel (DRK.ReturnInvariant.twoTerm Q a b))
    (hne : ∃ u ∈ R.absorber, u ≠ 0)
    (hsingle : Exhaustion.SingleChannel
      (R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap)) :
    R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap = R.absorber ∧
      R.C7 := by
  have hid : R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap =
      R.absorber := by
    by_contra hmismatch
    obtain ⟨x, hx, y, hy, hindependent⟩ :=
      absorber_mismatch_has_independent_evaluations R Q hQ a b hstable hK hne hmismatch
    exact hsingle _ (Submodule.mem_map_of_mem hx) _ (Submodule.mem_map_of_mem hy) hindependent
  exact ⟨hid, (show R.admitted =
      R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap from
    evaluated_response_c7 R.admitted Q hQ a b hstable hK).trans hid⟩

/-- Under the established exact skew return, single-channel evaluation of
the full response is equivalent to C7 when the primitive absorber is a
nonzero line. It cannot be used as an independent premise to close the
datum-to-C7 identification gap. Canonicity is not asserted here. -/
-- Review role: DIAGNOSTIC | JointResponse.single_channel_evaluation_iff_c7
theorem single_channel_evaluation_iff_c7 (R : Exhaustion.ResponseData H)
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = -Q) (a b : ℝ)
    (hstable : ∀ v ∈ R.admitted, DRK.ReturnInvariant.twoTerm Q a b v ∈ R.admitted)
    (hK : DRK.KernelTransport.ReturnsKernel (DRK.ReturnInvariant.twoTerm Q a b))
    (hne : ∃ u ∈ R.absorber, u ≠ 0)
    (hline : Exhaustion.SingleChannel R.absorber) :
    Exhaustion.SingleChannel
        (R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap) ↔ R.C7 := by
  have himage : R.admitted =
      R.admitted.map (DRK.ReturnInvariant.twoTerm Q a b).toLinearMap :=
    evaluated_response_c7 R.admitted Q hQ a b hstable hK
  rw [← himage]
  exact Exhaustion.singleChannel_iff_eq R.absorber R.admitted R.absorber_le hne hline

/-- Apply the defect implication to the complex-hyperbolic response count.
Every n≥3 is excluded within this SAME finite-channel return model. The
complex-line/count identifications and actual return containment are explicit;
this does not establish that every DRK realization of CH^n has those data. -/
-- Review role: ALTERNATIVE | JointResponse.higher_complex_dimension_kernel_defect
theorem higher_complex_dimension_kernel_defect (R : Exhaustion.ResponseData H)
    (T : H →L[ℂ] H) (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber)
    {n : ℕ} (hn : 3 ≤ n) (hline : Module.finrank ℂ R.absorber = 1)
    (hcount : Module.finrank ℂ R.admitted = n - 1) :
    ∃ z w : X, DRK.ReturnInvariant.kernelDefect T z w ≠ 0 := by
  letI : FiniteDimensional ℂ R.absorber := FiniteDimensional.of_finrank_eq_succ hline
  exact kernel_defect_of_not_c7 R T hchannel (R.higher_dimensions_excluded hn hline hcount)

end Kernel
end Drk.FPL.JointResponse
