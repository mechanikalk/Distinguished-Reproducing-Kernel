-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.KernelGeometryCover
import Drk.Papers.DistinguishedReproducingKernel.KernelCarriage

/-!
Connect the existing quadratic return to the canonical point geometry.

The return's linear isometry equivalence is constructed from the existing
Gram identity and the reverse polynomial. Its restriction to the unit ball
then supplies its own inverse and local charts. The canonical kernel, its
first derivative, every fixed kernel-distance readout, and kernel sections
are transported by this SAME map. None of those compatibilities is a field.

This constructs a self-cover of the given canonical ball. It does not identify
an arbitrary admitted whole state's point space with that ball, or derive
geodesic completeness from Hilbert-space completeness.
-/

noncomputable section
namespace Drk.FPL.KernelGeometryBridge

open Drk.DRK KernelBoundaryResponse KernelGeometryCover
open Filter Topology

section Quadratic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator part of the established scalar conclusions already fixes
the entire Gram operator. No RKHS/point identification is used here. -/
-- Review role: SUPPORT | KernelGeometryBridge.gram_of_scalar_conclusions
theorem gram_of_scalar_conclusions {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    (ReturnInvariant.twoTerm Q a b).adjoint * ReturnInvariant.twoTerm Q a b = 1 := by
  obtain ⟨hQ, _, ω, _, hquad, hellipse, _⟩ := h
  rw [ReturnInvariant.gram_of_quadratic Q hQ hquad, hellipse]
  simp

/-- Construct the linear equivalence, retaining the explicit reverse
`a I - b Q`. Surjectivity and inner-product preservation are proved. -/
-- Review role: BRIDGE | KernelGeometryBridge.linearReturn
def linearReturn {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) : H ≃ₗᵢ[ℂ] H := by
  let T := ReturnInvariant.twoTerm Q a b
  let S := ReturnInvariant.twoTerm Q a (-b)
  have hST : S * T = 1 := by
    have hg := gram_of_scalar_conclusions h
    rwa [GeometricReturn.adjoint_twoTerm Q h.1 a b] at hg
  have hTS : T * S = 1 := (GeometricReturn.reverse_products Q a b).trans hST
  let e : H ≃ₗ[ℂ] H :=
    { T.toLinearMap with
      invFun := S
      left_inv := fun x => by
        change (S * T) x = x
        rw [hST]
        rfl
      right_inv := fun x => by
        change (T * S) x = x
        rw [hTS]
        rfl }
  exact e.isometryOfInner (T.inner_map_map_iff_adjoint_comp_self.mpr
    (gram_of_scalar_conclusions h))

-- Review role: SUPPORT | KernelGeometryBridge.linearReturn_apply
@[simp] theorem linearReturn_apply {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (x : H) :
    linearReturn h x = ReturnInvariant.twoTerm Q a b x := rfl

-- Review role: SUPPORT | KernelGeometryBridge.linearReturn_symm_apply
@[simp] theorem linearReturn_symm_apply {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (x : H) :
    (linearReturn h).symm x = ReturnInvariant.twoTerm Q a (-b) x := rfl

end Quadratic

section ActualAction

variable {K H : Type*} [Zero K] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance : IsScalarTower ℝ ℂ H where
  smul_assoc r c v := by
    change ((r : ℂ) * c) • v = (r : ℂ) • (c • v)
    exact mul_smul (r : ℂ) c v

omit [CompleteSpace H] in
/-- The verified local two-term output formula supplies the derivative of
the SAME actual successor. Differentiability is a conclusion, not another
input. This neither constructs the formula from abstract recursive closure
nor introduces a different whole-state action. -/
-- Review role: SUPPORT | KernelGeometryBridge.actual_hasFDerivAt_of_twoTerm_action
theorem actual_hasFDerivAt_of_twoTerm_action
    (P : ClosureProposal K H) {s : H}
    {Q : H →L[ℂ] H} {a b : ℝ}
    (hact : ∀ᶠ x in 𝓝 s,
      P.action x = some (P.kernel, ReturnInvariant.twoTerm Q a b x)) :
    HasFDerivAt (P.successor)
      ((ReturnInvariant.twoTerm Q a b).restrictScalars ℝ) s :=
  WholeStateResponse.hasResponse_of_local_action P hact
    ((ReturnInvariant.twoTerm Q a b).restrictScalars ℝ).hasFDerivAt

omit [CompleteSpace H] in
/-- Connect the calculated regularity directly to recursive admitted
transport. The existing local formula supplies every derivative needed by
`AdmittedVariation.iterate`; no `hdiff`, scalar conclusions, metric premise,
new admission domain or separately chosen response is supplied. -/
-- Review role: SUPPORT | KernelGeometryBridge.admitted_variation_iterate_of_twoTerm_action
theorem admitted_variation_iterate_of_twoTerm_action
    (P : ClosureProposal K H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {Q : H →L[ℂ] H} {a b : ℝ}
    (hact : ∀ s, D.admitted s → ∀ᶠ x in 𝓝 s,
      P.action x = some (P.kernel, ReturnInvariant.twoTerm Q a b x))
    {s v : H} (hv : RecursiveResponse.AdmittedVariation P D s v) (n : ℕ) :
    RecursiveResponse.AdmittedVariation P D
      (RecursiveResponse.orbit P n s) (RecursiveResponse.transport P n s v) :=
  hv.iterate B (fun x hx =>
    (actual_hasFDerivAt_of_twoTerm_action P (hact x hx)).differentiableAt) n

/-- Discharge the differentiability and local norm-preservation inputs used
in `ConjunctiveReturn.joint_recursive_consequences` from one verified local
output formula. The scalar conclusions can first be obtained by the
standalone `scalar_consequences_of_joint_return`, which uses neither input. -/
-- Review role: BRIDGE | KernelGeometryBridge.actual_local_geometry_of_scalar_action
theorem actual_local_geometry_of_scalar_action
    (P : ClosureProposal K H) {s : H}
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hact : ∀ᶠ x in 𝓝 s,
      P.action x = some (P.kernel, ReturnInvariant.twoTerm Q a b x)) :
    HasFDerivAt (P.successor)
      ((ReturnInvariant.twoTerm Q a b).restrictScalars ℝ) s ∧
      ∀ᶠ x in 𝓝 s, ‖P.successor x -
        P.successor s‖ = ‖x - s‖ := by
  refine ⟨actual_hasFDerivAt_of_twoTerm_action P hact, ?_⟩
  have hs := P.successor_of_output hact.self_of_nhds
  filter_upwards [hact] with x hx
  rw [P.successor_of_output hx, hs]
  exact (dist_eq_norm _ _).symm.trans
    ((linearReturn h).dist_map x s |>.trans (dist_eq_norm _ _))

/-- Connect a verified action formula to the already defined admitted return.
`hact` is the output formula used throughout `SectionRecursion`, restricted
to admitted states. Metric compatibility and a separate section formula are
not needed for this action on H. -/
-- Review role: BRIDGE | KernelGeometryBridge.admitted_isometry_of_scalar_action
theorem admitted_isometry_of_scalar_action
    (P : ClosureProposal K H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hact : ∀ s, D.admitted s →
      P.action s = some (P.kernel, ReturnInvariant.twoTerm Q a b s)) :
    Isometry (admittedReturn P D B) := by
  apply Isometry.of_dist_eq
  intro s t
  change dist (P.successor s.val)
    (P.successor t.val) = dist s.val t.val
  rw [P.successor_of_output (hact s.val s.property),
    P.successor_of_output (hact t.val t.property)]
  exact (linearReturn h).dist_map s.val t.val

/-- Forward reproduction and predecessors now yield the covering for the
ACTUAL admitted action, with no extra openness or surjectivity hypothesis. -/
-- Review role: BRIDGE | KernelGeometryBridge.admitted_covering_of_scalar_action
theorem admitted_covering_of_scalar_action
    (P : ClosureProposal K H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hact : ∀ s, D.admitted s →
      P.action s = some (P.kernel, ReturnInvariant.twoTerm Q a b s)) :
    IsLocalHomeomorph (admittedReturn P D B) ∧
      IsCoveringMap (admittedReturn P D B) ∧ Function.Surjective (admittedReturn P D B) := by
  have hi := admitted_isometry_of_scalar_action P D B h hact
  have hs := admittedReturn_surjective P D B
  exact ⟨(hi.isEmbedding.toHomeomorphOfSurjective hs).isLocalHomeomorph,
    covering_of_surjective_isometry hi hs, hs⟩

/-- This is the existing recursive whole-state action, not a new orbit
chosen for the geometry. -/
-- Review role: BRIDGE | KernelGeometryBridge.admitted_recursive_covering_of_scalar_action
theorem admitted_recursive_covering_of_scalar_action
    (P : ClosureProposal K H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hact : ∀ s, D.admitted s →
      P.action s = some (P.kernel, ReturnInvariant.twoTerm Q a b s))
    (n : ℕ) : IsCoveringMap ((admittedReturn P D B)^[n]) :=
  covering_iterates_of_surjective_isometry
    (admitted_isometry_of_scalar_action P D B h hact) (admittedReturn_surjective P D B) n

/-- C4's existing stable-presentation interface discharges the action
formula once its technical presentations have been evaluated. -/
-- Review role: BRIDGE | KernelGeometryBridge.admitted_covering_of_stable_presentations
theorem admitted_covering_of_stable_presentations
    {I : Type*} [TopologicalSpace (K × H)]
    (P : ClosureProposal K H) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (A : Analytic.Presentations H (K × H) I) (l : Filter I)
    (hreal : Analytic.Realizes A l P)
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (hstable : ∀ s, D.admitted s →
      A.StableAt l s (P.kernel, ReturnInvariant.twoTerm Q a b s)) :
    IsLocalHomeomorph (admittedReturn P D B) ∧
      IsCoveringMap (admittedReturn P D B) ∧ Function.Surjective (admittedReturn P D B) :=
  admitted_covering_of_scalar_action P D B h (fun s hs =>
    (hreal s (P.kernel, ReturnInvariant.twoTerm Q a b s)).mpr (hstable s hs))

end ActualAction

section CarriedGeometry

variable {Kernel State X : Type*} [Zero Kernel] [MetricSpace X]

/-- Connect the internal kernel of an admitted state to the EXISTING metric
theorem. The only geometric input is its fixed metric readout; invariance of
that metric is a conclusion, not a carriage field. -/
-- Review role: BRIDGE | KernelGeometryBridge.carried_isometry_of_kernel_symmetry
theorem carried_isometry_of_kernel_symmetry
    (P : ClosureProposal Kernel State) (C : KernelCarriage P) (D : P.AdmittedDomain)
    (evaluate : Kernel → X → X → ℂ) {state : State} (hs : D.admitted state)
    (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hmetric : MetricFromKernel (C.value evaluate state) readout)
    (f : X → X) (hf : KernelCarriage.Symmetry (evaluate P.kernel) f) : Isometry f :=
  isometry_of_exact_kernel _ _ readout hmetric hmetric f
    ((C.symmetry_iff evaluate D hs f).mpr hf)

end CarriedGeometry

section Ball

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

-- Review role: SUPPORT | KernelGeometryBridge.UnitBall
abbrev UnitBall (H : Type*) [NormedAddCommGroup H] := Metric.ball (0 : H) 1

/-- Restrict the actual linear return to the canonical ball. Both forward
and backward admission follow from its proved norm preservation. -/
-- Review role: BRIDGE | KernelGeometryBridge.ballReturn
def ballReturn (U : H ≃ₗᵢ[ℂ] H) : UnitBall H ≃ᵢ UnitBall H where
  toFun z := ⟨U z.val, by simpa only [Metric.mem_ball, dist_zero_right, U.norm_map] using z.property⟩
  invFun z := ⟨U.symm z.val, by
    simpa only [Metric.mem_ball, dist_zero_right, U.symm.norm_map] using z.property⟩
  left_inv z := Subtype.ext (U.symm_apply_apply z.val)
  right_inv z := Subtype.ext (U.apply_symm_apply z.val)
  isometry_toFun := by
    apply Isometry.of_dist_eq
    intro z w
    exact U.dist_map z.val w.val

-- Review role: SUPPORT | KernelGeometryBridge.ballReturn_val
@[simp] theorem ballReturn_val (U : H ≃ₗᵢ[ℂ] H) (z : UnitBall H) :
    (ballReturn U z).val = U z.val := rfl

/-- This discharges `IsLocalHomeomorph` for the constructed canonical
return; no local-chart, connectedness or ball-completeness premise remains. -/
-- Review role: BRIDGE | KernelGeometryBridge.ballReturn_localHomeomorph
theorem ballReturn_localHomeomorph (U : H ≃ₗᵢ[ℂ] H) : IsLocalHomeomorph (ballReturn U) :=
  (ballReturn U).toHomeomorph.isLocalHomeomorph

-- Review role: BRIDGE | KernelGeometryBridge.ballReturn_covering
theorem ballReturn_covering (U : H ≃ₗᵢ[ℂ] H) : IsCoveringMap (ballReturn U) :=
  covering_of_surjective_isometry (ballReturn U).isometry (ballReturn U).surjective

/-- The same point map returns the actual canonical kernel at every pair. -/
-- Review role: BRIDGE | KernelGeometryBridge.ballReturn_kernel
theorem ballReturn_kernel (U : H ≃ₗᵢ[ℂ] H) (m : ℕ) (z w : UnitBall H) :
    kernel m (ballReturn U z).val (ballReturn U w).val = kernel m z.val w.val :=
  kernel_isometry m U z.val w.val

/-- Exact return also transports the calculated first derivative. -/
-- Review role: BRIDGE | KernelGeometryBridge.ballReturn_kernelJet
theorem ballReturn_kernelJet (U : H ≃ₗᵢ[ℂ] H) (m : ℕ) (z w : UnitBall H) (v : H) :
    kernelJet m (ballReturn U z).val (ballReturn U w).val (U v) =
      kernelJet m z.val w.val v := by
  simp only [kernelJet, ballReturn_val, U.inner_map_map]

/-- Every FIXED readout of the four kernel values is preserved. In
particular this gives metric compatibility without choosing an unrelated
metric first or assuming that the return preserves that metric. -/
-- Review role: BRIDGE | KernelGeometryBridge.ballReturn_readout
theorem ballReturn_readout {V : Type*} (U : H ≃ₗᵢ[ℂ] H) (m : ℕ)
    (readout : ℂ → ℂ → ℂ → ℂ → V) (z w : UnitBall H) :
    readout (kernel m (ballReturn U z).val (ballReturn U z).val)
      (kernel m (ballReturn U z).val (ballReturn U w).val)
      (kernel m (ballReturn U w).val (ballReturn U z).val)
      (kernel m (ballReturn U w).val (ballReturn U w).val) =
    readout (kernel m z.val z.val) (kernel m z.val w.val)
      (kernel m w.val z.val) (kernel m w.val w.val) := by
  simp only [ballReturn_kernel]

/-- Section transport is computed from the same point map: pulling back
along the inverse moves the kernel section's center forward. This is a
function identity, not a supplied `hpoint` realization equation. -/
-- Review role: BRIDGE | KernelGeometryBridge.ballReturn_kernelSection
theorem ballReturn_kernelSection (U : H ≃ₗᵢ[ℂ] H) (m : ℕ) (z : UnitBall H) :
    (fun w : UnitBall H => kernel m w.val (ballReturn U z).val) =
      (fun w : UnitBall H => kernel m ((ballReturn U).symm w).val z.val) := by
  funext w
  have h := ballReturn_kernel U m ((ballReturn U).symm w) z
  simpa only [(ballReturn U).apply_symm_apply] using h

/-- Successive returns may change their operator. Their actual composition
is still an explicit invertible map on the SAME ball. -/
-- Review role: SUPPORT | KernelGeometryBridge.ballEvolution
def ballEvolution (U : ℕ → H ≃ₗᵢ[ℂ] H) : ℕ → UnitBall H ≃ᵢ UnitBall H
  | 0 => IsometryEquiv.refl _
  | n + 1 => (ballEvolution U n).trans (ballReturn (U n))

-- Review role: SUPPORT | KernelGeometryBridge.ballEvolution_succ
@[simp] theorem ballEvolution_succ (U : ℕ → H ≃ₗᵢ[ℂ] H) (n : ℕ) (z : UnitBall H) :
    ballEvolution U (n + 1) z = ballReturn (U n) (ballEvolution U n z) := rfl

-- Review role: BRIDGE | KernelGeometryBridge.ballEvolution_covering
theorem ballEvolution_covering (U : ℕ → H ≃ₗᵢ[ℂ] H) (n : ℕ) :
    IsCoveringMap (ballEvolution U n) :=
  covering_of_surjective_isometry (ballEvolution U n).isometry (ballEvolution U n).surjective

-- Review role: BRIDGE | KernelGeometryBridge.ballEvolution_kernel
theorem ballEvolution_kernel (U : ℕ → H ≃ₗᵢ[ℂ] H) (m n : ℕ) (z w : UnitBall H) :
    kernel m (ballEvolution U n z).val (ballEvolution U n w).val = kernel m z.val w.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ballEvolution_succ, ballEvolution_succ, ballReturn_kernel]
    exact ih

end Ball

section CH2

/-- The CH2 specialization consumes the existing scalar RESULTS on its
coordinate space, and constructs the point map rather than postulating it. -/
-- Review role: BRIDGE | KernelGeometryBridge.CH2Return
def CH2Return {Q : Chart 1 →L[ℂ] Chart 1} {u : Chart 1} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) : CH2Ball ≃ᵢ CH2Ball :=
  ballReturn (linearReturn h)

-- Review role: BRIDGE | KernelGeometryBridge.CH2Return_kernel
theorem CH2Return_kernel {Q : Chart 1 →L[ℂ] Chart 1} {u : Chart 1} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (z w : CH2Ball) :
    CH2Kernel (CH2Return h z) (CH2Return h w) = CH2Kernel z w :=
  ballReturn_kernel (linearReturn h) 2 z w

/-- Preserve the fixed CH2 distance formula without a `MetricFromKernel`
input. This equality does not postulate a complete metric-space instance. -/
-- Review role: BRIDGE | KernelGeometryBridge.CH2Return_distance
theorem CH2Return_distance {Q : Chart 1 →L[ℂ] Chart 1} {u : Chart 1} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (z w : CH2Ball) :
    CH2Distance (CH2Return h z) (CH2Return h w) = CH2Distance z w :=
  ballReturn_readout (linearReturn h) 2 CH2MetricReadout z w

/-- The canonical symmetry acts on the kernel read from the WHOLE state.
The kernel identification is supplied by a realization; its symmetry is proved
by `CH2Return_kernel`, not stored in that realization or in proper carriage. -/
-- Review role: BRIDGE | KernelGeometryBridge.carried_CH2_symmetry
theorem carried_CH2_symmetry {State : Type*}
    (P : ClosureProposal (CH2Ball → CH2Ball → ℂ) State)
    (C : KernelCarriage P) (D : P.AdmittedDomain) (hkernel : P.kernel = CH2Kernel)
    {state : State} (hs : D.admitted state)
    {Q : Chart 1 →L[ℂ] Chart 1} {u : Chart 1} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    KernelCarriage.Symmetry (C.value (fun k => k) state) (CH2Return h) := by
  apply (C.symmetry_iff (fun k => k) D hs _).mpr
  intro z w
  simpa only [hkernel] using CH2Return_kernel h z w

/-- The same symmetry persists in the internal kernel at every actual return,
even when the whole state changes. No independent state sequence is supplied. -/
-- Review role: BRIDGE | KernelGeometryBridge.carried_CH2_recursive_symmetry
theorem carried_CH2_recursive_symmetry {State : Type*} [Zero State]
    (P : ClosureProposal (CH2Ball → CH2Ball → ℂ) State)
    (C : KernelCarriage P) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (hkernel : P.kernel = CH2Kernel) {state : State} (hs : D.admitted state)
    {Q : Chart 1 →L[ℂ] Chart 1} {u : Chart 1} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) (n : ℕ) :
    KernelCarriage.Symmetry (C.value (fun k => k) ((P.successor^[n]) state))
      (CH2Return h) :=
  carried_CH2_symmetry P C D hkernel (DRK.RecursiveResponse.orbit_admitted P D B hs n) h

/-- Covering, local charts and surjectivity are all derived. -/
-- Review role: BRIDGE | KernelGeometryBridge.CH2Return_covering
theorem CH2Return_covering {Q : Chart 1 →L[ℂ] Chart 1} {u : Chart 1} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b) :
    IsLocalHomeomorph (CH2Return h) ∧ IsCoveringMap (CH2Return h) ∧
      Function.Surjective (CH2Return h) :=
  ⟨ballReturn_localHomeomorph (linearReturn h), ballReturn_covering (linearReturn h),
    (CH2Return h).surjective⟩

/-- Feed the already available per-stage scalar conclusions directly into
recursive canonical point returns. No new per-stage geometry fields occur. -/
-- Review role: BRIDGE | KernelGeometryBridge.CH2_recursive_covering
theorem CH2_recursive_covering
    (Q : ℕ → Chart 1 →L[ℂ] Chart 1) (u : ℕ → Chart 1) (a b : ℕ → ℝ)
    (h : ∀ n, ConjunctiveReturn.ScalarConclusions (Q n) (u n) (a n) (b n)) (n : ℕ) :
    IsCoveringMap (ballEvolution (fun k => linearReturn (h k)) n) ∧
      ∀ z w : CH2Ball,
        CH2Kernel (ballEvolution (fun k => linearReturn (h k)) n z)
          (ballEvolution (fun k => linearReturn (h k)) n w) = CH2Kernel z w :=
  ⟨ballEvolution_covering _ n, ballEvolution_kernel _ 2 n⟩

end CH2
end Drk.FPL.KernelGeometryBridge
