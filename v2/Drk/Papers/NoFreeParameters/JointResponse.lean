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
generated channel (or, without finiteness, fixes that channel). Their hypotheses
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

def Prior (Q : Requirements R) (r : R) : Prop :=
  Q.c1 r ∧ Q.c2 r ∧ Q.c3 r ∧ Q.c4 r

def Response (Q : Requirements R) (r : R) : Prop :=
  Q.c5 r ∧ Q.c6 r ∧ Q.c7 r

/-- Open proof obligation: full datum AND C1–C4 may be used simultaneously.
Keeping the full datum is essential: C1–C4 alone are not asserted sufficient. -/
def NecessityTarget (Q : Requirements R) (datum : R → Prop) : Prop :=
  ∀ r, datum r → Q.Prior r → Q.Response r

/-- Logical bookkeeping only: joint necessity and necessity of each clause agree.
This asserts no independence between the three clauses. -/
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
theorem from_datum (Q : Requirements R) (datum : R → Prop)
    (hprior : ∀ r, datum r → Q.Prior r)
    (hresponse : Q.NecessityTarget datum) :
    ∀ r, datum r → Q.Response r :=
  fun r hd => hresponse r hd (hprior r hd)

/-- Failure of any necessary clause excludes the same realization. -/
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
theorem norm_preserving_response_injective (A : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (hmetric : ∀ x ∈ A, ‖T x‖ = ‖x‖) : Set.InjOn T A := by
  intro x hx y hy hxy
  have hm := hmetric (x - y) (A.sub_mem hx hy)
  rw [map_sub, hxy, sub_self, norm_zero] at hm
  exact sub_eq_zero.mp (norm_eq_zero.mp hm.symm)

/-- A nonzero admitted response cannot be removed while its norm is maintained. -/
theorem norm_preserving_response_nonzero (A : Submodule ℂ H) (T : H →ₗ[ℂ] H)
    (hmetric : ∀ x ∈ A, ‖T x‖ = ‖x‖) {x : H} (hx : x ∈ A) (hne : x ≠ 0) :
    T x ≠ 0 := by
  intro hzero
  exact hne ((norm_preserving_response_injective A T hmetric) hx A.zero_mem
    (hzero.trans T.map_zero.symm))

/-- Faithful response handling into a channel it already fixes forces exhaustion.
The channel and response are supplied by a candidate construction; their intrinsic
origin is NOT proved by this algebraic theorem. -/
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
theorem exhaustion_of_metric_preserving_channel (R : Exhaustion.ResponseData H)
    (T : H →ₗ[ℂ] H) (hmetric : ∀ x ∈ R.admitted, ‖T x‖ = ‖x‖)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber)
    (hfixed : ∀ x ∈ R.absorber, T x = x) : R.C7 :=
  exhaustion_of_faithful_channel R T
    (norm_preserving_response_injective R.admitted T hmetric) hchannel hfixed

/-- For a finite-dimensional channel, no fixation/retraction assumption is needed:
an injective linear map into the channel bounds the admitted response dimension,
and the channel is already a subspace of that admitted response. -/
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
theorem horizontal_phase_response_positive {x : H} (hx : x ≠ 0) :
    0 < BoundaryTest.omega x (Complex.I • x) := by
  rw [BoundaryTest.omega_mul_I_self]
  positivity

/-- A nonzero real response balanced by this contact pairing requires nonzero
horizontal response. The coupling is the stated candidate's bracket, not a
claimed formula for every DRK action. -/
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
theorem kernel_defect_of_not_c7 (R : Exhaustion.ResponseData H)
    [FiniteDimensional ℂ R.absorber] (T : H →L[ℂ] H)
    (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber) (hnot : ¬ R.C7) :
    ∃ z w : X, DRK.ReturnInvariant.kernelDefect T z w ≠ 0 := by
  apply DRK.ReturnInvariant.nonzero_gram_has_defect T
  intro hgram
  exact hnot (exhaustion_of_kernel_return R T
    ((DRK.ReturnInvariant.returns_iff_gram T).mpr hgram) hchannel)

/-- Apply the defect implication to the complex-hyperbolic response count.
Every n≥3 is excluded within this SAME finite-channel return model. The
complex-line/count identifications and actual return containment are explicit;
this does not establish that every DRK realization of CH^n has those data. -/
theorem higher_complex_dimension_kernel_defect (R : Exhaustion.ResponseData H)
    (T : H →L[ℂ] H) (hchannel : ∀ x ∈ R.admitted, T x ∈ R.absorber)
    {n : ℕ} (hn : 3 ≤ n) (hline : Module.finrank ℂ R.absorber = 1)
    (hcount : Module.finrank ℂ R.admitted = n - 1) :
    ∃ z w : X, DRK.ReturnInvariant.kernelDefect T z w ≠ 0 := by
  letI : FiniteDimensional ℂ R.absorber := FiniteDimensional.of_finrank_eq_succ hline
  exact kernel_defect_of_not_c7 R T hchannel (R.higher_dimensions_excluded hn hline hcount)

end Kernel
end Drk.FPL.JointResponse
