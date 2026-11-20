-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.GeometricReturn
import Drk.Papers.NoFreeParameters.KernelBoundaryResponse
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Covering from a complete, open, kernel-preserving geometric copy

This module proves an actual `IsCoveringMap` conclusion, and constructs the
global inverse, on the spaces of POINTS. The source metric is complete;
exact comparison of the same point kernel determines the metric isometry;
full-dimensional local charts make its image open. Completeness makes the
image closed, and connectedness of the target proves surjectivity.

There is no covering, surjectivity, or global inverse among the inputs.
These are conclusions. No DRK definition or axiom is changed.

Scope: this is the complete-copy argument, not the more general theorem
that extends ONE local Riemannian isometry to a map on a whole manifold.
The kernel comparison here holds on the entire given complete copy.
Its local-chart and point-metric realization inputs are explicit; the
abstract `ClosureProposal` alone does not instantiate them.

The ball below supplies CH2's underlying topology and its existing kernel
formula. We do not equip the Euclidean open ball with a false completeness
instance. A complete geometric metric, when used, is on the realization M.
-/

noncomputable section
namespace Drk.FPL.KernelGeometryCover

open Set Topology

section SurjectiveIsometry

variable {M N : Type*} [MetricSpace M] [MetricSpace N] {f : M → N}

/-- An onto isometry is a covering without any completeness or local-chart
premise. This version is used when DRK predecessors already give onto-ness. -/
-- Review role: SUPPORT | KernelGeometryCover.covering_of_surjective_isometry
theorem covering_of_surjective_isometry (hi : Isometry f) (hs : Function.Surjective f) :
    IsCoveringMap f := by
  let e := hi.isEmbedding.toHomeomorphOfSurjective hs
  change IsCoveringMap e
  intro y
  apply e.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
  · exact (Set.finite_singleton y).preimage e.injective.injOn
  · intro x _
    obtain ⟨φ, hx, he⟩ := e.isLocalHomeomorph x
    exact ⟨φ, hx, he.symm⟩

/-- The same conclusion holds at every recursive iterate. -/
-- Review role: SUPPORT | KernelGeometryCover.covering_iterates_of_surjective_isometry
theorem covering_iterates_of_surjective_isometry {f : M → M} (hi : Isometry f)
    (hs : Function.Surjective f) (n : ℕ) : IsCoveringMap (f^[n]) := by
  have hn : ∀ k : ℕ, Isometry (f^[k]) := by
    intro k
    induction k with
    | zero => exact isometry_id
    | succ k ih =>
      simpa only [Function.iterate_succ'] using hi.comp ih
  exact covering_of_surjective_isometry (hn n) (hs.iterate n)

end SurjectiveIsometry

section CompleteCopy

variable {M N : Type*} [MetricSpace M] [MetricSpace N] [CompleteSpace M]
    {f : M → N}

/-- A complete isometric copy with full-dimensional local charts is an
actual covering. The evenly covered neighborhoods are supplied by the
closed-map theorem, with finite fibers DERIVED from the isometry. -/
-- Review role: ALTERNATIVE | KernelGeometryCover.covering_of_complete_isometry
theorem covering_of_complete_isometry
    (hmetric : Isometry f) (hcharts : IsLocalHomeomorph f) : IsCoveringMap f := by
  intro y
  apply hmetric.isClosedEmbedding.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
  · exact (Set.finite_singleton y).preimage hmetric.injective.injOn
  · intro x _
    obtain ⟨e, hx, he⟩ := hcharts x
    exact ⟨e, hx, he.symm⟩

/-- The complete copy has no boundary in a connected realization: its image
is both open and closed, and is nonempty. -/
-- Review role: ALTERNATIVE | KernelGeometryCover.surjective_of_complete_isometry
theorem surjective_of_complete_isometry [Nonempty M] [ConnectedSpace N]
    (hmetric : Isometry f) (hcharts : IsLocalHomeomorph f) : Function.Surjective f := by
  have hopen : IsOpen (Set.range f) := by
    simpa only [Set.image_univ] using hcharts.isOpenMap Set.univ isOpen_univ
  have hclosed : IsClosed (Set.range f) := hmetric.isClosedEmbedding.isClosed_range
  have hall : Set.range f = Set.univ :=
    (show IsClopen (Set.range f) from ⟨hclosed, hopen⟩).eq_univ (Set.range_nonempty f)
  exact Set.range_eq_univ.mp hall

/-- Explicitly construct the global homeomorphism after proving surjectivity.
This is the one-sheeted covering forced by a globally isometric inclusion. -/
-- Review role: ALTERNATIVE | KernelGeometryCover.completeCopyHomeomorph
def completeCopyHomeomorph [Nonempty M] [ConnectedSpace N]
    (hmetric : Isometry f) (hcharts : IsLocalHomeomorph f) : M ≃ₜ N :=
  hmetric.isEmbedding.toHomeomorphOfSurjective
    (surjective_of_complete_isometry hmetric hcharts)

-- Review role: SUPPORT | KernelGeometryCover.completeCopyHomeomorph_apply
@[simp] theorem completeCopyHomeomorph_apply [Nonempty M] [ConnectedSpace N]
    (hmetric : Isometry f) (hcharts : IsLocalHomeomorph f) (x : M) :
    completeCopyHomeomorph hmetric hcharts x = f x := rfl

end CompleteCopy

section KernelMetric

variable {M N V : Type*} [MetricSpace M] [MetricSpace N]

/-- A common metric readout of the SAME kernel values. The readout can use
the diagonal and both orders of the two-point comparison. This is a metric
realization formula, not a completeness or covering assertion. -/
-- Review role: BRIDGE | KernelGeometryCover.MetricFromKernel
def MetricFromKernel (K : M → M → V) (readout : V → V → V → V → ℝ) : Prop :=
  ∀ x y, dist x y = readout (K x x) (K x y) (K y x) (K y y)

/-- On a nontrivial point carrier, the same kernel values that determine
the metric cannot all equal the origin value. No kernel profile, scalar
field, derivative or primitive-response premise is needed. -/
-- Review role: BRIDGE | KernelGeometryCover.kernel_nonconstant_of_metric
theorem kernel_nonconstant_of_metric
    {X V : Type*} [MetricSpace X] [Zero X] [Nontrivial X]
    (K : X → X → V) (readout : V → V → V → V → ℝ)
    (hmetric : MetricFromKernel K readout) :
    ∃ x y, K x y ≠ K 0 0 := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  apply hx
  apply dist_eq_zero.mp
  calc
    dist x 0 = readout (K 0 0) (K 0 0) (K 0 0) (K 0 0) := by
      rw [hmetric x 0, h x x, h x 0, h 0 x]
    _ = dist (0 : X) 0 := (hmetric 0 0).symm
    _ = 0 := dist_self _

/-- Exact kernel comparison gives the metric isometry, with no rescaling
of the kernel, readout, or metric. -/
-- Review role: SUPPORT | KernelGeometryCover.isometry_of_exact_kernel
theorem isometry_of_exact_kernel
    (KM : M → M → V) (KN : N → N → V) (readout : V → V → V → V → ℝ)
    (hM : MetricFromKernel KM readout) (hN : MetricFromKernel KN readout)
    (f : M → N) (hK : ∀ x y, KN (f x) (f y) = KM x y) : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  rw [hM x y, hN (f x) (f y), hK x x, hK x y, hK y x, hK y y]

/-- The complete-copy covering theorem applied to an exact point kernel.
In particular, no `IsCoveringMap` premise is passed to this theorem. -/
-- Review role: BRIDGE | KernelGeometryCover.covering_of_exact_kernel
theorem covering_of_exact_kernel [CompleteSpace M]
    (KM : M → M → V) (KN : N → N → V) (readout : V → V → V → V → ℝ)
    (hM : MetricFromKernel KM readout) (hN : MetricFromKernel KN readout)
    (f : M → N) (hK : ∀ x y, KN (f x) (f y) = KM x y)
    (hcharts : IsLocalHomeomorph f) : IsCoveringMap f :=
  covering_of_complete_isometry (isometry_of_exact_kernel KM KN readout hM hN f hK) hcharts

/-- Connectedness makes the same kernel covering surjective. -/
-- Review role: BRIDGE | KernelGeometryCover.surjective_covering_of_exact_kernel
theorem surjective_covering_of_exact_kernel [CompleteSpace M] [Nonempty M] [ConnectedSpace N]
    (KM : M → M → V) (KN : N → N → V) (readout : V → V → V → V → ℝ)
    (hM : MetricFromKernel KM readout) (hN : MetricFromKernel KN readout)
    (f : M → N) (hK : ∀ x y, KN (f x) (f y) = KM x y)
    (hcharts : IsLocalHomeomorph f) : IsCoveringMap f ∧ Function.Surjective f := by
  have hi := isometry_of_exact_kernel KM KN readout hM hN f hK
  exact ⟨covering_of_complete_isometry hi hcharts,
    surjective_of_complete_isometry hi hcharts⟩

end KernelMetric

section ExistingReturn

open Drk.DRK

variable {X H : Type*} [MetricSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H X ℂ]

omit [MetricSpace X] in
/-- Connect the existing scalar-return theorem to the actual evaluation
points. The realization formula says which point has the returned kernel
section. Kernel preservation is then derived, not supplied again. -/
-- Review role: BRIDGE | KernelGeometryCover.point_kernel_return_of_scalar_conclusions
theorem point_kernel_return_of_scalar_conclusions
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (f : X → X)
    (hpoint : ∀ x, RKHS.kerFun H (f x) 1 =
      ReturnInvariant.twoTerm Q a b (RKHS.kerFun H x 1)) :
    ∀ x y, RKHS.kernel H (f x) (f y) 1 = RKHS.kernel H x y 1 := by
  intro x y
  have hr := GeometricReturn.returns_of_scalar_conclusions (X := X) h x y
  rw [← hpoint x, ← hpoint y, RKHS.kerFun_inner, RKHS.kerFun_apply] at hr
  simpa using hr

/-- Covering on the space of evaluation POINTS, connected to the established
joint return. Completeness here belongs to X with the specified kernel
metric. It is not inferred from the already complete Hilbert space H. -/
-- Review role: BRIDGE | KernelGeometryCover.point_covering_of_scalar_conclusions
theorem point_covering_of_scalar_conclusions [CompleteSpace X] [Nonempty X] [ConnectedSpace X]
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hmetric : MetricFromKernel (fun x y : X => RKHS.kernel H x y 1) readout)
    (f : X → X)
    (hpoint : ∀ x, RKHS.kerFun H (f x) 1 =
      ReturnInvariant.twoTerm Q a b (RKHS.kerFun H x 1))
    (hcharts : IsLocalHomeomorph f) : IsCoveringMap f ∧ Function.Surjective f :=
  surjective_covering_of_exact_kernel _ _ readout hmetric hmetric f
    (point_kernel_return_of_scalar_conclusions h f hpoint) hcharts

end ExistingReturn

section AdmittedReturn

open Drk.DRK

variable {K E : Type*} [Zero K] [NormedAddCommGroup E]

/-- Restrict the SAME produced whole-state action to its renewed admitted
domain. The definition uses the existing forward-reproduction theorem. -/
-- Review role: BRIDGE | KernelGeometryCover.admittedReturn
def admittedReturn (P : ClosureProposal K E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) : {s : E // D.admitted s} → {s : E // D.admitted s} :=
  fun s => ⟨P.successor s,
    (RecursiveResponse.produced_transition P D B s.property).2.2⟩

/-- Onto-ness is a consequence of DRK's predecessor clause, not a new
geometric requirement. Proper carriage and renewed admission are retained. -/
-- Review role: BRIDGE | KernelGeometryCover.admittedReturn_surjective
theorem admittedReturn_surjective (P : ClosureProposal K E) (D : P.AdmittedDomain)
    (B : D.ReproductiveBranch) : Function.Surjective (admittedReturn P D B) := by
  intro s
  obtain ⟨p, hp, hout⟩ := D.prior s.property
  refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
  exact P.successor_of_output hout

/-- Exact comparison of the admitted-state kernel and its maintained metric,
together with the EXISTING predecessor clause, gives an actual covering.
The admitted set need not be open in its ambient state space. -/
-- Review role: BRIDGE | KernelGeometryCover.admitted_covering_of_exact_kernel
theorem admitted_covering_of_exact_kernel {V : Type*}
    (P : ClosureProposal K E) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    (kernel : {s : E // D.admitted s} → {s : E // D.admitted s} → V)
    (readout : V → V → V → V → ℝ) (hmetric : MetricFromKernel kernel readout)
    (hK : ∀ x y, kernel (admittedReturn P D B x) (admittedReturn P D B y) = kernel x y) :
    IsCoveringMap (admittedReturn P D B) ∧ Function.Surjective (admittedReturn P D B) := by
  have hi := isometry_of_exact_kernel kernel kernel readout hmetric hmetric
    (admittedReturn P D B) hK
  have hs := admittedReturn_surjective P D B
  exact ⟨covering_of_surjective_isometry hi hs, hs⟩

/-- Connect the covering conclusion to the existing datum and scalar-return
theorem on the SAME admitted-state domain. No covering, onto-ness, openness,
connectedness or completeness of that domain is supplied here. The metric
readout and represented-point formula identify the geometric realization. -/
-- Review role: BRIDGE | KernelGeometryCover.admitted_covering_of_scalar_conclusions
theorem admitted_covering_of_scalar_conclusions
    (P : ClosureProposal K E) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H {s : E // D.admitted s} ℂ]
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hmetric : MetricFromKernel
      (fun x y : {s : E // D.admitted s} => RKHS.kernel H x y 1) readout)
    (hpoint : ∀ x, RKHS.kerFun H (admittedReturn P D B x) 1 =
      ReturnInvariant.twoTerm Q a b (RKHS.kerFun H x 1)) :
    IsCoveringMap (admittedReturn P D B) ∧
      Function.Surjective (admittedReturn P D B) :=
  admitted_covering_of_exact_kernel P D B _ readout hmetric
    (point_kernel_return_of_scalar_conclusions h _ hpoint)

/-- Tie the metric and RKHS to the maintained `P.kernel`, using the same
kind of realization equality already used by `joint_recursive_consequences`.
The maintained kernel is not replaced with an unrelated kernel argument. -/
-- Review role: BRIDGE | KernelGeometryCover.admitted_covering_of_maintained_kernel
theorem admitted_covering_of_maintained_kernel
    (P : ClosureProposal K E) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H {s : E // D.admitted s} ℂ]
    (realization : KernelRealization P H {s : E // D.admitted s})
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hmetric : MetricFromKernel realization.value readout)
    (hpoint : ∀ x, realization.sectionAt (admittedReturn P D B x) =
      ReturnInvariant.twoTerm Q a b (realization.sectionAt x)) :
    IsCoveringMap (admittedReturn P D B) ∧ Function.Surjective (admittedReturn P D B) := by
  apply admitted_covering_of_scalar_conclusions P D B h readout _ hpoint
  intro x y
  simpa only [KernelRealization.value, realization.maintained] using hmetric x y

/-- The actual recursive whole-state action remains a covering at every
iterate. The predecessor clause supplies every inverse branch. -/
-- Review role: BRIDGE | KernelGeometryCover.admitted_recursive_covering_of_scalar_conclusions
theorem admitted_recursive_covering_of_scalar_conclusions
    (P : ClosureProposal K E) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H {s : E // D.admitted s} ℂ]
    {Q : H →L[ℂ] H} {u : H} {a b : ℝ}
    (h : ConjunctiveReturn.ScalarConclusions Q u a b)
    (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hmetric : MetricFromKernel
      (fun x y : {s : E // D.admitted s} => RKHS.kernel H x y 1) readout)
    (hpoint : ∀ x, RKHS.kerFun H (admittedReturn P D B x) 1 =
      ReturnInvariant.twoTerm Q a b (RKHS.kerFun H x 1)) (n : ℕ) :
    IsCoveringMap ((admittedReturn P D B)^[n]) := by
  have hi := isometry_of_exact_kernel _ _ _ hmetric hmetric
    (admittedReturn P D B) (point_kernel_return_of_scalar_conclusions h _ hpoint)
  exact covering_iterates_of_surjective_isometry hi (admittedReturn_surjective P D B) n

end AdmittedReturn

section CH2

/-- The underlying two-complex-dimensional ball, with its usual topology.
No claim that its Euclidean subspace metric is complete is made. -/
-- Review role: SUPPORT | KernelGeometryCover.CH2Ball
abbrev CH2Ball := Metric.ball (0 : KernelBoundaryResponse.Chart 1) 1

instance : Nonempty CH2Ball := ⟨⟨0, by simp⟩⟩

local instance : NormedSpace ℝ (KernelBoundaryResponse.Chart 1) :=
  NormedSpace.restrictScalars ℝ ℂ (KernelBoundaryResponse.Chart 1)

instance : ContractibleSpace CH2Ball :=
  (convex_ball (0 : KernelBoundaryResponse.Chart 1) 1).contractibleSpace
    (by exact ⟨0, by simp⟩)

-- Review role: SUPPORT | KernelGeometryCover.CH2Ball_simplyConnected
theorem CH2Ball_simplyConnected : SimplyConnectedSpace CH2Ball := inferInstance

/-- The SAME canonical weight-three kernel already used in the response calculation. -/
-- Review role: SUPPORT | KernelGeometryCover.CH2Kernel
def CH2Kernel (z w : CH2Ball) : ℂ := KernelBoundaryResponse.kernel 2 z.val w.val

/-- Fixed metric convention: holomorphic sectional curvature -1. For the
weight-three kernel, the positive sixth root of
`|Kzz| |Kww| / (|Kzw| |Kwz|)` is `cosh(distance / 2)`.
This reads the maintained kernel; it does not renormalize that kernel.
The convention is the distance formula in J. Parker, Notes on Complex
Hyperbolic Geometry, section 2 (NCHG.pdf). No metric-space instance or
completeness proof is postulated by this definition. -/
-- Review role: SUPPORT | KernelGeometryCover.CH2MetricReadout
def CH2MetricReadout (kzz kzw kwz kww : ℂ) : ℝ :=
  2 * Real.arcosh ((‖kzz‖ * ‖kww‖ / (‖kzw‖ * ‖kwz‖)) ^ (1 / 6 : ℝ))

-- Review role: SUPPORT | KernelGeometryCover.CH2Distance
def CH2Distance (z w : CH2Ball) : ℝ :=
  CH2MetricReadout (CH2Kernel z z) (CH2Kernel z w) (CH2Kernel w z) (CH2Kernel w w)

variable {M N : Type*} [MetricSpace M] [MetricSpace N] [CompleteSpace M]
    [ConnectedSpace N]

/-- A complete geometric realization of the whole CH2 ball, carried as an
open kernel-preserving copy, covers the connected target. Its ball-coordinate
covering map is CONSTRUCTED as `f ∘ χ.symm`; the theorem also proves that the
source is simply connected. Here χ is a chart for the whole given copy, not
merely a chart on one small open subset of an unrelated larger manifold. -/
-- Review role: BRIDGE | KernelGeometryCover.CH2_surjective_covering_with_readout
theorem CH2_surjective_covering_with_readout
    (χ : M ≃ₜ CH2Ball) (KN : N → N → ℂ) (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hM : MetricFromKernel (fun x y => CH2Kernel (χ x) (χ y)) readout)
    (hN : MetricFromKernel KN readout)
    (f : M → N) (hK : ∀ x y, KN (f x) (f y) = CH2Kernel (χ x) (χ y))
    (hcharts : IsLocalHomeomorph f) :
    SimplyConnectedSpace CH2Ball ∧ IsCoveringMap (f ∘ χ.symm) ∧
      Function.Surjective (f ∘ χ.symm) := by
  letI : Nonempty M := ⟨χ.symm ⟨0, by simp⟩⟩
  obtain ⟨hc, hs⟩ := surjective_covering_of_exact_kernel
    (fun x y => CH2Kernel (χ x) (χ y)) KN readout hM hN f hK hcharts
  exact ⟨CH2Ball_simplyConnected, hc.comp_homeomorph χ.symm, hs.comp χ.symm.surjective⟩

/-- Covering with the fixed CH2 kernel-distance formula, not an arbitrary
topological ball metric. The conclusion includes equality of all point
distances in that convention as well as the actual covering predicate. -/
-- Review role: BRIDGE | KernelGeometryCover.CH2_surjective_covering
theorem CH2_surjective_covering
    (χ : M ≃ₜ CH2Ball) (KN : N → N → ℂ)
    (hM : MetricFromKernel (fun x y => CH2Kernel (χ x) (χ y)) CH2MetricReadout)
    (hN : MetricFromKernel KN CH2MetricReadout)
    (f : M → N) (hK : ∀ x y, KN (f x) (f y) = CH2Kernel (χ x) (χ y))
    (hcharts : IsLocalHomeomorph f) :
    SimplyConnectedSpace CH2Ball ∧ IsCoveringMap (f ∘ χ.symm) ∧
      Function.Surjective (f ∘ χ.symm) ∧
      ∀ z w, dist ((f ∘ χ.symm) z) ((f ∘ χ.symm) w) = CH2Distance z w := by
  obtain ⟨hsimply, hcov, hsurj⟩ :=
    CH2_surjective_covering_with_readout χ KN CH2MetricReadout hM hN f hK hcharts
  refine ⟨hsimply, hcov, hsurj, ?_⟩
  intro z w
  change dist (f (χ.symm z)) (f (χ.symm w)) = _
  rw [hN (f (χ.symm z)) (f (χ.symm w))]
  simp only [hK, χ.apply_symm_apply, CH2Distance]

/-- This complete embedded-copy argument actually proves a homeomorphism,
so the resulting covering has one sheet. Multiple-sheet quotients require
the more general local-isometry extension argument, not a global isometry. -/
-- Review role: BRIDGE | KernelGeometryCover.CH2_global_homeomorph
def CH2_global_homeomorph
    (χ : M ≃ₜ CH2Ball) (KN : N → N → ℂ) (readout : ℂ → ℂ → ℂ → ℂ → ℝ)
    (hM : MetricFromKernel (fun x y => CH2Kernel (χ x) (χ y)) readout)
    (hN : MetricFromKernel KN readout)
    (f : M → N) (hK : ∀ x y, KN (f x) (f y) = CH2Kernel (χ x) (χ y))
    (hcharts : IsLocalHomeomorph f) : CH2Ball ≃ₜ N := by
  letI : Nonempty M := ⟨χ.symm ⟨0, by simp⟩⟩
  exact χ.symm.trans (completeCopyHomeomorph
    (isometry_of_exact_kernel _ KN readout hM hN f hK) hcharts)

end CH2
end Drk.FPL.KernelGeometryCover
