import Drk.Papers.NoFreeParameters.SelectedGeneratorIdentification
import Drk.Papers.NoFreeParameters.CarriedFrameEquivalence

/-!
Unitary equivalence and a canonical representative of the selected kernel return.

The equivalence preserves the exact signed cubic kernel and conjugates the
complete return on its two-dimensional carrier. The same witness intertwines
pullback on every section, not only on a selected response vector. Admission in
the existing arbitrary-dimensional unit-anchor, trace-balanced constructor
derives dimension two and its canonical representative; neither dimension nor
an independently chosen identification is added as a premise.

The kernel sign is retained. Compact and noncompact kernels are different even
on the interior half-anchor probe, and the existing unitary label maps do not
identify them. The constructor's arbitrary whole-state `next` is not identified
with the implemented whole-state successor by these carrier equivalences.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Drk.FPL.SelectedKernelEquivalence

open Matrix GlobalReturnSuccessor KernelJetCarrier CarriedFrameEquivalence
open CommutatorSelection

/-- A single unitary label change preserves the exact kernel and conjugates
the full return. No rescaling of a returned kernel is permitted. -/
-- Review role: SUPPORT | SelectedKernelEquivalence.KernelReturnEquivalent
def KernelReturnEquivalent (compact : Bool)
    (Q R : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
    U.conjTranspose * U = 1 ∧
    (∀ z w : Vec, kernel compact 3 (U.mulVec z) (U.mulVec w) = kernel compact 3 z w) ∧
    R = U * Q * U.conjTranspose

/-- Identity coordinates preserve the same kernel and return. -/
-- Review role: SUPPORT | SelectedKernelEquivalence.equivalent_refl
theorem equivalent_refl (compact : Bool) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    KernelReturnEquivalent compact Q Q := by
  refine ⟨1, by simp, ?_, by simp⟩
  intro z w
  simp

/-- The inverse unitary change preserves exact kernel return as well. -/
-- Review role: SUPPORT | SelectedKernelEquivalence.equivalent_symm
theorem equivalent_symm {compact : Bool} {Q R : Matrix (Fin 2) (Fin 2) ℂ}
    (h : KernelReturnEquivalent compact Q R) : KernelReturnEquivalent compact R Q := by
  obtain ⟨U, hU, _, hR⟩ := h
  have hUi : U.conjTranspose.conjTranspose * U.conjTranspose = 1 := by
    simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU
  refine ⟨U.conjTranspose, hUi,
    KernelSectionTransport.kernel_unitary_invariant compact 3 U.conjTranspose hUi, ?_⟩
  rw [hR, conjTranspose_conjTranspose]
  calc
    Q = (U.conjTranspose * U) * Q * (U.conjTranspose * U) := by rw [hU]; simp
    _ = U.conjTranspose * (U * Q * U.conjTranspose) * U := by noncomm_ring

/-- Consecutive exact changes compose without a residual scalar factor. -/
-- Review role: SUPPORT | SelectedKernelEquivalence.equivalent_trans
theorem equivalent_trans {compact : Bool} {Q R S : Matrix (Fin 2) (Fin 2) ℂ}
    (hQR : KernelReturnEquivalent compact Q R)
    (hRS : KernelReturnEquivalent compact R S) : KernelReturnEquivalent compact Q S := by
  obtain ⟨U, hU, _, hR⟩ := hQR
  obtain ⟨V, hV, _, hS⟩ := hRS
  have hVU : (V * U).conjTranspose * (V * U) = 1 := by
    rw [conjTranspose_mul]
    calc
      _ = U.conjTranspose * (V.conjTranspose * V) * U := by noncomm_ring
      _ = 1 := by rw [hV, mul_one, hU]
  refine ⟨V * U, hVU,
    KernelSectionTransport.kernel_unitary_invariant compact 3 (V * U) hVU, ?_⟩
  rw [hS, hR, conjTranspose_mul]
  noncomm_ring

/-- The same matrix intertwines the full pullback on every section. This
follows from unitary return conjugacy, rather than being an extra hypothesis. -/
-- Review role: BRIDGE | SelectedKernelEquivalence.pullback_intertwines
theorem pullback_intertwines
    (U Q R : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) (hR : R = U * Q * U.conjTranspose)
    (f : Section) :
    KernelSectionTransport.pullback R (KernelSectionTransport.pullback U f) =
      KernelSectionTransport.pullback U (KernelSectionTransport.pullback Q f) := by
  have hcomm : R * U = U * Q := by
    rw [hR]
    calc
      _ = U * Q * (U.conjTranspose * U) := by noncomm_ring
      _ = _ := by rw [hU, mul_one]
  have hadj := congrArg Matrix.conjTranspose hcomm
  simp only [conjTranspose_mul] at hadj
  funext z
  change f (U.conjTranspose.mulVec (R.conjTranspose.mulVec z)) =
    f (Q.conjTranspose.mulVec (U.conjTranspose.mulVec z))
  simp only [mulVec_mulVec, hadj]

/-- Equivalence supplies one witness for exact kernel preservation, return
conjugacy, and the complete section intertwining law. -/
-- Review role: BRIDGE | SelectedKernelEquivalence.equivalent_with_sections
theorem equivalent_with_sections {compact : Bool}
    {Q R : Matrix (Fin 2) (Fin 2) ℂ} (h : KernelReturnEquivalent compact Q R) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U.conjTranspose * U = 1 ∧
      (∀ z w : Vec, kernel compact 3 (U.mulVec z) (U.mulVec w) = kernel compact 3 z w) ∧
      R = U * Q * U.conjTranspose ∧
      ∀ f : Section,
        KernelSectionTransport.pullback R (KernelSectionTransport.pullback U f) =
          KernelSectionTransport.pullback U (KernelSectionTransport.pullback Q f) := by
  obtain ⟨U, hU, hK, hR⟩ := h
  exact ⟨U, hU, hK, hR, pullback_intertwines U Q R hU hR⟩

/-- All unit carried returns belong to the same equivalence class for a fixed
kernel sign. The witness is the already uniquely calculated frame change. -/
-- Review role: MAIN | SelectedKernelEquivalence.sharedReturn_equivalent
theorem sharedReturn_equivalent (compact : Bool) {δ δ' : ℂ} {u u' : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1)
    (hδ' : ‖δ'‖ = 1) (hu' : ∑ i, Complex.normSq (u' i) = 1) :
    KernelReturnEquivalent compact (sharedReturn δ u) (sharedReturn δ' u') := by
  let U := coordinateChange δ u δ' u'
  have hU : U.conjTranspose * U = 1 := coordinateChange_unitary hδ hu hδ' hu'
  exact ⟨U, hU, KernelSectionTransport.kernel_unitary_invariant compact 3 U hU,
    sharedReturn_coordinateChange hδ hu hδ' hu'⟩

/-- The canonical carried frame has phase one and first coordinate anchor. -/
-- Review role: SUPPORT | SelectedKernelEquivalence.canonicalReturn
def canonicalReturn : Matrix (Fin 2) (Fin 2) ℂ := sharedReturn 1 ![1, 0]

/-- The canonical return is the nontrivial quarter return on the full carrier. -/
-- Review role: BRIDGE | SelectedKernelEquivalence.canonicalReturn_formula
theorem canonicalReturn_formula : canonicalReturn = !![0, 1; -1, 0] := by
  rw [canonicalReturn, sharedReturn, CarriedAnchorFrame.tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pairBlock, CarriedAnchorFrame.companion]

/-- The maintained normalized kernel is nonzero for both retained signs. -/
-- Review role: SUPPORT | SelectedKernelEquivalence.canonicalKernel_ne_zero
theorem canonicalKernel_ne_zero (compact : Bool) : (kernel compact 3 : Kernel) ≠ 0 := by
  intro h
  have hzero := congrArg (fun K : Kernel => K 0 0) h
  simp at hzero

/-- Every unit carried return has the same canonical representative while
retaining its signed cubic kernel. -/
-- Review role: MAIN | SelectedKernelEquivalence.sharedReturn_normal_form
theorem sharedReturn_normal_form (compact : Bool) {δ : ℂ} {u : Vec}
    (hδ : ‖δ‖ = 1) (hu : ∑ i, Complex.normSq (u i) = 1) :
    KernelReturnEquivalent compact (sharedReturn δ u) canonicalReturn := by
  exact sharedReturn_equivalent compact hδ hu (by norm_num)
    (by norm_num [Fin.sum_univ_two])

/-- Admission derives the dimension and the same nonzero kernel at every
admitted state, together with equivalence to the canonical full return. The
only selection inputs are the constructor's existing unit anchor and trace
balance; its arbitrary whole-state `next` is not identified here. -/
-- Review role: MAIN | SelectedKernelEquivalence.selected_admitted_normal_form
theorem selected_admitted_normal_form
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
      (kernel compact 3 : Kernel) ≠ 0 ∧
      (∀ t, D.admitted t →
        K₂ t = kernel compact 3 ∧
        GlobalReturnSelection.returnedKernel 2 u₂ v₂ K₂ t = kernel compact 3) ∧
      KernelReturnEquivalent compact (tangentGenerator u₂ v₂) canonicalReturn := by
  obtain ⟨hdim, hident⟩ := SelectedGeneratorIdentification.selected_admitted_identification
    compact m u v kernelIn extra next D hs hu htrace
  refine ⟨hdim, ?_⟩
  subst m
  dsimp only at hident ⊢
  obtain ⟨δ, hδ, _⟩ := hident
  refine ⟨canonicalKernel_ne_zero compact, hδ.2.2.1, ?_⟩
  rw [hδ.2.1]
  exact sharedReturn_normal_form compact hδ.1 hu

/-- A strictly interior diagonal point distinguishes the two signed kernels. -/
-- Review role: BRIDGE | SelectedKernelEquivalence.signed_kernel_ne
theorem signed_kernel_ne : (kernel true 3 : Kernel) ≠ kernel false 3 := by
  intro h
  have he := congrArg (fun K : Kernel => K ![(1 / 2 : ℂ), 0] ![(1 / 2 : ℂ), 0]) h
  norm_num [kernel, overlap, Fin.sum_univ_two, map_ofNat] at he

/-- No unitary label transport identifies the opposite signs, even though
their first response carriers and canonical quarter return are shared. -/
-- Review role: MAIN | SelectedKernelEquivalence.no_unitary_opposite_signs
theorem no_unitary_opposite_signs (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U.conjTranspose * U = 1) :
    ¬ ∀ z w : Vec, kernel true 3 (U.mulVec z) (U.mulVec w) = kernel false 3 z w := by
  intro h
  apply signed_kernel_ne
  funext z w
  exact (KernelSectionTransport.kernel_unitary_invariant true 3 U hU z w).symm.trans (h z w)

end Drk.FPL.SelectedKernelEquivalence
