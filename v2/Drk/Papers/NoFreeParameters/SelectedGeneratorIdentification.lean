import Drk.Papers.NoFreeParameters.ConstructedSelection
import Drk.Papers.NoFreeParameters.ActualSuccessorCovariance
import Drk.Papers.NoFreeParameters.SectionPresentationTransport

/-!
Identify the return of an admitted unit-trace constructor with the carried
CH2/CP2 return. The dimension, companion, and unit phase are derived from one
admitted predecessor event; none is supplied as an additional identification
hypothesis. Branch endpoints specialize that admission-only result.
The selected constructor permits an arbitrary whole-state `next`, so the
identification concerns its computed carrier return, kernel, and section
pullback, rather than equating unrelated whole-state updates.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Drk.FPL.SelectedGeneratorIdentification

open Matrix CommutatorSelection KernelJetCarrier CarriedAnchorFrame

private theorem unit_pairing {u : Fin 2 → ℂ}
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    ∑ i, star (u i) * u i = 1 := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) hu
  simpa [Complex.normSq_eq_conj_mul_self, Complex.star_def] using h

private theorem unitary_normSq (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (u : Fin 2 → ℂ) :
    ∑ i, Complex.normSq ((U.mulVec u) i) = ∑ i, Complex.normSq (u i) := by
  have hov : overlap (U.mulVec u) (U.mulVec u) = overlap u u := by
    simpa only [conjTranspose_conjTranspose, mulVec_mulVec, hU, one_mulVec] using
      KernelSectionTransport.overlap_adjoint U.conjTranspose u (U.mulVec u)
  have h := congrArg Complex.re hov
  simpa [overlap, Fin.sum_univ_two, Complex.mul_re, Complex.star_def,
    Complex.normSq_apply] using h

/-- Recover the companion directly from the selected generator's action. -/
-- Review role: SUPPORT | SelectedGeneratorIdentification.recoveredCompanion
def recoveredCompanion (u v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  -(tangentGenerator u v).mulVec u

/-- The reconstructed frame, not the transport determinant, defines the phase. -/
-- Review role: SUPPORT | SelectedGeneratorIdentification.recoveredPhase
def recoveredPhase (u v : Fin 2 → ℂ) : ℂ :=
  (!![u 0, recoveredCompanion u v 0; u 1, recoveredCompanion u v 1]).det

private theorem pair_trace_zero (u v : Fin 2 → ℂ)
    (htrace : (tangentGenerator u v).trace = 0) : (pairBlock u v).trace = 0 := by
  have h := tangent_trace u v
  rw [htrace] at h
  norm_num at h
  exact h

private theorem pairing_swap (u v : Fin 2 → ℂ)
    (htrace : (tangentGenerator u v).trace = 0) :
    (∑ i, star (v i) * u i) = ∑ i, star (u i) * v i := by
  have h := pair_trace_zero u v htrace
  simp only [pairBlock, Matrix.trace, Matrix.diag, Finset.sum_sub_distrib] at h
  simpa only [mul_comm] using sub_eq_zero.mp h

private theorem recovered_formula (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    recoveredCompanion u v = v - (∑ i, star (v i) * u i) • u := by
  rw [recoveredCompanion, balanced_generator_eq_pairBlock u v htrace,
    pairBlock_mulVec, unit_pairing hu, one_smul, neg_sub]

/-- Trace balance makes the recovered companion orthogonal to its entering anchor. -/
-- Review role: BRIDGE | SelectedGeneratorIdentification.recovered_orthogonal
theorem recovered_orthogonal (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    ∑ i, star (u i) * recoveredCompanion u v i = 0 := by
  rw [recovered_formula u v hu htrace]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  simp_rw [mul_left_comm (star (u _))]
  rw [← Finset.mul_sum, unit_pairing hu, mul_one, pairing_swap u v htrace, sub_self]

/-- Removing the real longitudinal part of the second displacement leaves
the same complete generator. -/
-- Review role: BRIDGE | SelectedGeneratorIdentification.generator_recovered
theorem generator_recovered (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    tangentGenerator u v = pairBlock u (recoveredCompanion u v) := by
  have hc : star (∑ i, star (v i) * u i) = ∑ i, star (v i) * u i := by
    simp only [star_sum, StarMul.star_mul, star_star]
    simpa only [mul_comm] using (pairing_swap u v htrace).symm
  rw [recovered_formula u v hu htrace, balanced_generator_eq_pairBlock u v htrace]
  ext i j
  simp only [pairBlock, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    star_sub, StarMul.star_mul, hc]
  ring

/-- The frame determinant recovers the existing companion without an
independently supplied phase or companion vector. -/
-- Review role: BRIDGE | SelectedGeneratorIdentification.recovered_eq_companion
theorem recovered_eq_companion (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    recoveredCompanion u v = companion (recoveredPhase u v) u :=
  companion_unique _ hu (recovered_orthogonal u v hu htrace) rfl

/-- The branch-derived quadratic makes the recovered frame phase a unit. -/
-- Review role: BRIDGE | SelectedGeneratorIdentification.recoveredPhase_norm
theorem recoveredPhase_norm (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = -1) :
    ‖recoveredPhase u v‖ = 1 := by
  have hunit : (tangentGenerator u v).conjTranspose * tangentGenerator u v = 1 := by
    rw [KernelJetGenerator.tangentGenerator_skew, neg_mul, hquad, neg_neg]
  have hnorm : ∑ i, Complex.normSq (recoveredCompanion u v i) = 1 := by
    simpa [recoveredCompanion] using
      (unitary_normSq _ hunit u).trans hu
  rw [recovered_eq_companion u v hu htrace] at hnorm
  have hδ : Complex.normSq (recoveredPhase u v) = 1 := by
    simp only [companion, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.normSq_neg, map_mul, Complex.star_def,
      Complex.normSq_conj] at hnorm
    have hun : Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
      simpa [Fin.sum_univ_two] using hu
    nlinarith
  rw [Complex.normSq_eq_norm_sq] at hδ
  nlinarith [norm_nonneg (recoveredPhase u v)]

/-- A selected return equals the implemented carried return with its own
recovered phase. No independent generator-identification premise is used. -/
-- Review role: MAIN | SelectedGeneratorIdentification.generator_eq_sharedReturn
theorem generator_eq_sharedReturn (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    tangentGenerator u v = GlobalReturnSuccessor.sharedReturn (recoveredPhase u v) u := by
  rw [generator_recovered u v hu htrace, recovered_eq_companion u v hu htrace]
  exact (tangentGenerator_eq_pairBlock _ _).symm

/-- Equality of the carrier return forces its phase to be the recovered frame
determinant. It is not a freely chosen normalization. -/
-- Review role: BRIDGE | SelectedGeneratorIdentification.phase_unique
theorem phase_unique (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) (δ : ℂ)
    (he : tangentGenerator u v = GlobalReturnSuccessor.sharedReturn δ u) :
    δ = recoveredPhase u v := by
  have hμ : recoveredCompanion u v = companion δ u := by
    simp only [recoveredCompanion, he, IntrinsicPhaseSuccessor.own_direction hu, neg_neg]
  have hd : recoveredPhase u v = δ := by
    unfold recoveredPhase
    rw [hμ]
    exact frame_det δ hu
  exact hd.symm

/-- The selected quadratic identifies precisely one unit carried phase. -/
-- Review role: MAIN | SelectedGeneratorIdentification.exists_unique_phase
theorem exists_unique_phase (u v : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0)
    (hquad : tangentGenerator u v * tangentGenerator u v = -1) :
    ∃! δ : ℂ, ‖δ‖ = 1 ∧
      tangentGenerator u v = GlobalReturnSuccessor.sharedReturn δ u := by
  refine ⟨recoveredPhase u v,
    ⟨recoveredPhase_norm u v hu htrace hquad, generator_eq_sharedReturn u v hu htrace⟩, ?_⟩
  intro δ hδ
  exact phase_unique u v hu δ hδ.2

/-- On the implemented survivor the recovered phase is the original carried
frame phase, with no change to the determinant-one transport. -/
-- Review role: BRIDGE | SelectedGeneratorIdentification.recoveredPhase_of_companion
theorem recoveredPhase_of_companion (δ : ℂ) (u : Fin 2 → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) :
    recoveredPhase u (companion δ u) = δ :=
  (phase_unique u (companion δ u) hu δ rfl).symm

/-- Selection and identification are composed for the same arbitrary-dimensional
unit-trace branch. The dimension and unique phase are both conclusions; only
the inputs already present in the selected constructor class are retained. -/
-- Review role: MAIN | SelectedGeneratorIdentification.selected_branch_generator
theorem selected_branch_generator
    (compact : Bool) (m : ℕ) {State : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    ∃ h : m = 2, ∃! δ : ℂ, ‖δ‖ = 1 ∧
      (h ▸ tangentGenerator u v : Matrix (Fin 2) (Fin 2) ℂ) =
        GlobalReturnSuccessor.sharedReturn δ (h ▸ u : Fin 2 → ℂ) := by
  obtain ⟨s, hs⟩ := B.nonempty
  have hdim := ActualGeneratedCarrier.dimension_two_of_admitted_state_of_trace
    compact m u v kernelIn extra next D hs hu htrace
  refine ⟨hdim, ?_⟩
  subst m
  exact exists_unique_phase u v hu htrace
    (GlobalReturnSelection.quadratic_of_reproductive_branch
      compact 2 u v kernelIn extra next D B)

/-- Once the selected coordinate equality is used, the same branch has the
canonical cubic kernel and its geometric section transport is exactly the
implemented shared return. No kernel or action identification is supplied. -/
-- Review role: MAIN | SelectedGeneratorIdentification.selected_branch_kernel_and_sections
theorem selected_branch_kernel_and_sections
    (compact : Bool) {State : Type*} (u v : Fin 2 → ℂ)
    (kernelIn : State → GlobalReturnSelection.Kernel 2)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact 2 u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    ‖recoveredPhase u v‖ = 1 ∧
      tangentGenerator u v = GlobalReturnSuccessor.sharedReturn (recoveredPhase u v) u ∧
      (∀ s, D.admitted s →
        kernelIn s = kernel compact 3 ∧
        GlobalReturnSelection.returnedKernel 2 u v kernelIn s = kernel compact 3) ∧
      (∀ f : (Fin 2 → ℂ) → ℂ,
        KernelSectionTransport.pullback (tangentGenerator u v) f =
          KernelSectionTransport.pullback
            (GlobalReturnSuccessor.sharedReturn (recoveredPhase u v) u) f) := by
  have hQ := generator_eq_sharedReturn u v hu htrace
  refine ⟨recoveredPhase_norm u v hu htrace
    (GlobalReturnSelection.quadratic_of_reproductive_branch
      compact 2 u v kernelIn extra next D B), hQ, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht⟩ := B.continues hs
    exact ⟨(D.carries hs).1, congrArg Prod.fst (Option.some.inj ht.2.1)⟩
  · intro f
    rw [hQ]

/-- One admitted state already determines the dimension, unique phase,
canonical carried/returned kernel, and every finite section evaluation. Its
required predecessor supplies the exact kernel event for the same fixed
generator. Forward branch existence is unnecessary for these conclusions. -/
-- Review role: MAIN | SelectedGeneratorIdentification.selected_admitted_identification
theorem selected_admitted_identification
    (compact : Bool) (m : ℕ) {State : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    {s : State} (hs : D.admitted s)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    ∃ h : m = 2,
      let u₂ : Fin 2 → ℂ := h ▸ u
      let v₂ : Fin 2 → ℂ := h ▸ v
      let K₂ : State → GlobalReturnSelection.Kernel 2 := h ▸ kernelIn
      ∃! δ : ℂ,
        ‖δ‖ = 1 ∧ tangentGenerator u₂ v₂ = GlobalReturnSuccessor.sharedReturn δ u₂ ∧
        (∀ s, D.admitted s →
          K₂ s = kernel compact 3 ∧
          GlobalReturnSelection.returnedKernel 2 u₂ v₂ K₂ s = kernel compact 3) ∧
        (∀ (f : (Fin 2 → ℂ) → ℂ) (e : SectionPresentationTransport.Expansion compact 3 f),
          SectionPresentationTransport.evaluate compact 3 (tangentGenerator u₂ v₂) f e =
            KernelSectionTransport.pullback (GlobalReturnSuccessor.sharedReturn δ u₂) f) := by
  have hdim := ActualGeneratedCarrier.dimension_two_of_admitted_state_of_trace
    compact m u v kernelIn extra next D hs hu htrace
  refine ⟨hdim, ?_⟩
  subst m
  dsimp only
  obtain ⟨p, hp, hout⟩ := D.prior hs
  have hcarry : kernelIn p = kernel compact 3 := (D.carries hp).1
  have hquad : tangentGenerator u v * tangentGenerator u v = -1 := by
    simpa using ActualGeneratedCarrier.quadratic_of_actual_output
      compact 2 u v kernelIn extra next hcarry hout
  have hδ := recoveredPhase_norm u v hu htrace hquad
  have hQ := generator_eq_sharedReturn u v hu htrace
  have hreturn := ActualGeneratedCarrier.kernel_return_of_actual_output
    compact 2 u v kernelIn extra next hcarry hout
  refine ⟨recoveredPhase u v, ⟨hδ, hQ, ?_, ?_⟩, ?_⟩
  · intro t ht
    have hKt : kernelIn t = kernel compact 3 := (D.carries ht).1
    refine ⟨hKt, ?_⟩
    funext z w
    simpa only [GlobalReturnSelection.returnedKernel, hKt] using hreturn z w
  · intro f e
    rw [SectionPresentationTransport.evaluate_eq_pullback, hQ]
  · intro δ hδ
    exact phase_unique u v hu δ hδ.2.1

/-- This version retains the dimension equality inside its conclusion. It
recovers the unique phase, canonical carried/returned kernel, and every finite
section evaluation from one selected branch, without assuming its dimension. -/
-- Review role: MAIN | SelectedGeneratorIdentification.selected_branch_identification
theorem selected_branch_identification
    (compact : Bool) (m : ℕ) {State : Type*}
    (u v : GlobalReturnSelection.Coordinate m)
    (kernelIn : State → GlobalReturnSelection.Kernel m)
    (extra : State → Prop) (next : State → State)
    (D : (GlobalReturnSelection.proposal compact m u v kernelIn extra next).AdmittedDomain)
    (B : D.ReproductiveBranch)
    (hu : ∑ i, Complex.normSq (u i) = 1)
    (htrace : (tangentGenerator u v).trace = 0) :
    ∃ h : m = 2,
      let u₂ : Fin 2 → ℂ := h ▸ u
      let v₂ : Fin 2 → ℂ := h ▸ v
      let K₂ : State → GlobalReturnSelection.Kernel 2 := h ▸ kernelIn
      ∃! δ : ℂ,
        ‖δ‖ = 1 ∧ tangentGenerator u₂ v₂ = GlobalReturnSuccessor.sharedReturn δ u₂ ∧
        (∀ s, D.admitted s →
          K₂ s = kernel compact 3 ∧
          GlobalReturnSelection.returnedKernel 2 u₂ v₂ K₂ s = kernel compact 3) ∧
        (∀ (f : (Fin 2 → ℂ) → ℂ) (e : SectionPresentationTransport.Expansion compact 3 f),
          SectionPresentationTransport.evaluate compact 3 (tangentGenerator u₂ v₂) f e =
            KernelSectionTransport.pullback (GlobalReturnSuccessor.sharedReturn δ u₂) f) := by
  obtain ⟨s, hs⟩ := B.nonempty
  exact selected_admitted_identification compact m u v kernelIn extra next D hs hu htrace

end Drk.FPL.SelectedGeneratorIdentification
