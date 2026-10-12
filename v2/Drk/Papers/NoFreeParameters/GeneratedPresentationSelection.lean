import Drk.Papers.NoFreeParameters.ClosureConnections
import Drk.Papers.NoFreeParameters.GlobalReturnSelection

/-!
Connect one already permitted presentation of the actual generated action to
the maintained kernel carried by the same whole state. Only the calculated
scalar kernel readouts are needed: no whole successor is prescribed, and no
Hausdorff topology on the whole-state space is required.

The calculated limit is still a construction calculation. This module neither
manufactures a permitted presentation nor defines C3 by the desired formula.
For the existing shared-return constructor, its actual output equation supplies
that calculation and carriage supplies the canonical-kernel identification.

The converse audit below makes the remaining hypothesis precise: on an exact
branch the scalar readout calculation is equivalent to kernel invariance of
the proposed Q, hence to its quadratic. It does not identify the actual
whole-state or section action. Existential choice of a later event and an
allowed presentation cannot supply that missing calculation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Drk.FPL.GeneratedPresentationSelection

open Drk.DRK Drk.DRK.RecursiveResponse Filter Topology
open KernelJetCarrier CommutatorSelection GlobalReturnSelection

section CalculatedPresentation

variable (compact : Bool) (m : ℕ)
    {State I : Type*} [Zero State] [TopologicalSpace State]
    (A : Analytic.Presentations State (Kernel m × State) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal (Kernel m) State) (hreal : Analytic.Realizes A l P)
    (C : KernelCarriage P) (D : P.AdmittedDomain) (B : D.ReproductiveBranch)
    {s : State} (hs : D.admitted s)
    (hcanonical : C.kernelIn s = kernel compact (m + 1))
    (j : ℕ) (p : A.presentation (orbit P j s)) (u v : Coordinate m)
    (hcalc : ∀ z w, Tendsto
      (fun i => (A.value (orbit P j s) p i).1 z w) l
      (𝓝 (C.kernelIn (orbit P j s)
        ((tangentGenerator u v).mulVec z) ((tangentGenerator u v).mulVec w))))

include hreal hcanonical hcalc B hs

/-- C4 and carriage identify the computed first-component readouts with the
same exact canonical kernel. Only one presentation at one actual future event
is calculated; neither a separate action formula nor a successor is supplied. -/
-- Review role: BRIDGE | GeneratedPresentationSelection.canonical_return_of_future_presentation
theorem canonical_return_of_future_presentation (z w : Coordinate m) :
    kernel compact (m + 1) ((tangentGenerator u v).mulVec z)
      ((tangentGenerator u v).mulVec w) = kernel compact (m + 1) z w := by
  have hstable := ((hreal _ _).mp (orbit_output P D B hs j)) p
  have heval : Continuous (fun output : Kernel m × State => output.1 z w) :=
    (continuous_apply w).comp ((continuous_apply z).comp continuous_fst)
  have he := tendsto_nhds_unique ((heval.tendsto _).comp hstable) (hcalc z w)
  have hcarried : C.kernelIn (orbit P j s) = P.kernel :=
    C.kernelIn_eq D (orbit_admitted P D B hs j)
  have hcanonical' : P.kernel = kernel compact (m + 1) :=
    (C.kernelIn_eq D hs).symm.trans hcanonical
  simpa only [hcarried, hcanonical'] using he.symm

/-- The full trace-corrected quadratic follows from the calculated readouts
and exact reproductive return, before imposing any dimension restriction. -/
-- Review role: BRIDGE | GeneratedPresentationSelection.quadratic_of_future_presentation
theorem quadratic_of_future_presentation :
    tangentGenerator u v * tangentGenerator u v = -1 := by
  have hunitary := KernelReturnRigidity.unitary_of_kernel_return compact (m + 1)
    (by omega) (tangentGenerator u v)
    (canonical_return_of_future_presentation compact m A l P hreal C D B hs
      hcanonical j p u v hcalc)
  calc
    _ = -((tangentGenerator u v).conjTranspose * tangentGenerator u v) := by
      simp only [KernelJetGenerator.tangentGenerator_skew, neg_mul, neg_neg]
    _ = -1 := by rw [hunitary]

/-- One calculated future presentation bounds arbitrary ambient dimension.
No lower-dimensional exclusion is built into the coordinate type. -/
-- Review role: MAIN | GeneratedPresentationSelection.dimension_le_two_of_future_presentation
theorem dimension_le_two_of_future_presentation : m ≤ 2 := by
  have h := QuadraticCommutatorSelection.dimension_le_two u v (-1) (by norm_num)
    (by simpa using (quadratic_of_future_presentation compact m A l P hreal C D B hs
      hcanonical j p u v hcalc))
  simpa using h

/-- Retain the original dimension-two endpoint with the candidate lower bound
explicit; the quadratic and upper bound are calculated from the same event. -/
-- Review role: MAIN | GeneratedPresentationSelection.dimension_two_of_future_presentation
theorem dimension_two_of_future_presentation (hm : 2 ≤ m) : m = 2 :=
  Nat.le_antisymm (dimension_le_two_of_future_presentation compact m A l P hreal C D B hs
    hcanonical j p u v hcalc) hm

omit hcalc in
/-- On the admitted branch every presentation already returns the same K.
The additional scalar limit formula is exactly kernel invariance of the
proposed matrix, not an identification of the actual section action. -/
-- Review role: DIAGNOSTIC | GeneratedPresentationSelection.presentation_limit_iff_kernel_return
theorem presentation_limit_iff_kernel_return :
    (∀ z w, Tendsto (fun i => (A.value (orbit P j s) p i).1 z w) l
      (𝓝 (C.kernelIn (orbit P j s)
        ((tangentGenerator u v).mulVec z) ((tangentGenerator u v).mulVec w)))) ↔
    (∀ z w, kernel compact (m + 1) ((tangentGenerator u v).mulVec z)
      ((tangentGenerator u v).mulVec w) = kernel compact (m + 1) z w) := by
  constructor
  · intro hc
    exact canonical_return_of_future_presentation compact m A l P hreal C D B hs
      hcanonical j p u v hc
  · intro hreturn z w
    have hstable := ((hreal _ _).mp (orbit_output P D B hs j)) p
    have heval : Continuous (fun output : Kernel m × State => output.1 z w) :=
      (continuous_apply w).comp ((continuous_apply z).comp continuous_fst)
    have hcarried : C.kernelIn (orbit P j s) = P.kernel :=
      C.kernelIn_eq D (orbit_admitted P D B hs j)
    have hcanonical' : P.kernel = kernel compact (m + 1) :=
      (C.kernelIn_eq D hs).symm.trans hcanonical
    simpa only [hcarried, hcanonical', hreturn] using
      ((heval.tendsto _).comp hstable)

omit hcalc in
/-- The exact remaining scalar supplier is equivalent to the desired
quadratic for this Q. No calculated-limit premise is assumed in this iff. -/
-- Review role: DIAGNOSTIC | GeneratedPresentationSelection.presentation_limit_iff_quadratic
theorem presentation_limit_iff_quadratic :
    (∀ z w, Tendsto (fun i => (A.value (orbit P j s) p i).1 z w) l
      (𝓝 (C.kernelIn (orbit P j s)
        ((tangentGenerator u v).mulVec z) ((tangentGenerator u v).mulVec w)))) ↔
    tangentGenerator u v * tangentGenerator u v = -1 := by
  constructor
  · intro hc
    exact quadratic_of_future_presentation compact m A l P hreal C D B hs
      hcanonical j p u v hc
  · intro hquad
    apply (presentation_limit_iff_kernel_return compact m A l P hreal C D B hs
      hcanonical j p u v).mpr
    have hunitary : (tangentGenerator u v).conjTranspose * tangentGenerator u v = 1 := by
      rw [KernelJetGenerator.tangentGenerator_skew, neg_mul, hquad, neg_neg]
    exact KernelSectionTransport.kernel_unitary_invariant compact (m + 1) _ hunitary

omit hcalc in
/-- Even when the event, presentation and intrinsic pair may all be chosen,
this scalar-only supplier says precisely that a quadratic pair exists. It
adds no constraint from the evolving second component of the actual return. -/
-- Review role: DIAGNOSTIC | GeneratedPresentationSelection.exists_future_presentation_iff_quadratic_pair
theorem exists_future_presentation_iff_quadratic_pair :
    (∃ j, ∃ p : A.presentation (orbit P j s), ∃ u v : Coordinate m,
      ∀ z w, Tendsto (fun i => (A.value (orbit P j s) p i).1 z w) l
        (𝓝 (C.kernelIn (orbit P j s)
          ((tangentGenerator u v).mulVec z) ((tangentGenerator u v).mulVec w)))) ↔
    (∃ u v : Coordinate m, tangentGenerator u v * tangentGenerator u v = -1) := by
  constructor
  · rintro ⟨j', p', u', v', hc⟩
    exact ⟨u', v', (presentation_limit_iff_quadratic compact m A l P hreal C D B hs
      hcanonical j' p' u' v').mp hc⟩
  · rintro ⟨u', v', hquad⟩
    obtain ⟨p₀⟩ := A.nonempty (orbit P 0 s)
    exact ⟨0, p₀, u', v', (presentation_limit_iff_quadratic compact m A l P hreal C D B hs
      hcanonical 0 p₀ u' v').mpr hquad⟩

omit hcalc in
/-- Under the existing exact-branch assumptions, existential scalar supplier
coverage is selection reformulated. The CH2 direction uses the existing
calculated companion pair; it does not identify an arbitrary successor. -/
-- Review role: DIAGNOSTIC | GeneratedPresentationSelection.exists_future_presentation_iff_dimension_two
theorem exists_future_presentation_iff_dimension_two (hm : 2 ≤ m) :
    (∃ j, ∃ p : A.presentation (orbit P j s), ∃ u v : Coordinate m,
      ∀ z w, Tendsto (fun i => (A.value (orbit P j s) p i).1 z w) l
        (𝓝 (C.kernelIn (orbit P j s)
          ((tangentGenerator u v).mulVec z) ((tangentGenerator u v).mulVec w)))) ↔
    m = 2 := by
  rw [exists_future_presentation_iff_quadratic_pair compact m A l P hreal C D B hs hcanonical]
  constructor
  · rintro ⟨u', v', hquad⟩
    have hle := QuadraticCommutatorSelection.dimension_le_two u' v' (-1) (by norm_num)
      (by simpa using hquad)
    simp only [Fintype.card_fin] at hle
    omega
  · intro hdim
    subst m
    let ν : Fin 2 → ℂ := ![1, 0]
    refine ⟨ν, CarriedAnchorFrame.companion 1 ν, ?_⟩
    exact CarriedAnchorFrame.tangentGenerator_square (by norm_num)
      (by norm_num [ν, Fin.sum_univ_two])

end CalculatedPresentation

/-- Specialize to the existing shared-return constructor. Its actual output
computes the presentation readouts, while its proper carriage supplies the
canonical identity. Any existing presentation family realizing that action
can be used; no new presentation is inserted to establish C3. -/
-- Review role: BRIDGE | GeneratedPresentationSelection.dimension_two_of_shared_constructor
theorem dimension_two_of_shared_constructor
    (compact : Bool) (m : ℕ) (u v : Coordinate m)
    {State I : Type*} [Zero State] [TopologicalSpace State]
    (kernelIn : State → Kernel m) (extra : State → Prop) (next : State → State)
    (A : Analytic.Presentations State (Kernel m × State) I)
    (l : Filter I) [NeBot l]
    (hreal : Analytic.Realizes A l (proposal compact m u v kernelIn extra next))
    (D : (proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch) (hm : 2 ≤ m) : m = 2 := by
  obtain ⟨s, hs⟩ := B.nonempty
  obtain ⟨p⟩ := A.nonempty s
  apply dimension_two_of_future_presentation compact m A l
    (proposal compact m u v kernelIn extra next) hreal
    (carriage compact m u v kernelIn extra next) D B hs (D.carries hs).1 0 p u v _ hm
  intro z w
  have hstable := ((hreal s _).mp
    (actual_output compact m u v kernelIn extra next s)) p
  have heval : Continuous (fun output : Kernel m × State => output.1 z w) :=
    (continuous_apply w).comp ((continuous_apply z).comp continuous_fst)
  exact (heval.tendsto _).comp hstable

end Drk.FPL.GeneratedPresentationSelection
