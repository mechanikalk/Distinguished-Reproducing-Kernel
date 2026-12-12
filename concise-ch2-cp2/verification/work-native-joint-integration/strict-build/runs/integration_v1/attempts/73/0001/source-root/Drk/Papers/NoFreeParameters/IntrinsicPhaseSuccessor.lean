import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor
import Drk.Papers.NoFreeParameters.SymmetricCandidateStates

/-!
Glue the existing CH2 and CP2 fixed-generator sectors into one state-dependent
successor. The same carried generator transports every content component at
each event, and remains constant along each admitted history.

The determinant-phase curve belongs to this one nonlinear proposal's admitted
domain. Its actual successor direction has a nonzero transverse derivative.
These are explicit complex-dimension-two candidates, not universal DRK selection.
The derivative concerns the direction readout along admitted inputs; no
normed-vector-space structure on the whole State is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.IntrinsicPhaseSuccessor
open Drk.FPL Drk.FPL.GlobalReturnSuccessor Drk.FPL.KernelJetCarrier
variable (compact : Bool) (Index : Type*)

/-- Recompute the existing return from the same input's carried frame. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.gluedStep
def gluedStep (s : State compact Index) : State compact Index :=
  step compact Index s.phase s.direction s
/-- The first component uses the same state-generated matrix as all produced content. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.gluedKernel
def gluedKernel (s : State compact Index) : Kernel :=
  GlobalReturnSuccessor.returnedKernel compact Index s.phase s.direction s
/-- The union of the existing compatible frame sectors. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.GluedAdmitted
def GluedAdmitted (s : State compact Index) : Prop :=
  s.kernelIn = kernel compact 3 ∧ ValidFrame s
/-- Each valid state belongs to its own existing fixed-generator sector. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.own_sector
theorem own_sector {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    Admitted compact Index s.phase s.direction s := ⟨hs.1, hs.2, rfl⟩
/-- The generated operator is retained by the actual state-dependent step. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.glued_generator
theorem glued_generator {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    stateGenerator (gluedStep compact Index s) = stateGenerator s :=
  generator_regenerated compact Index s.phase s.direction (own_sector compact Index hs)
/-- The same update preserves its internal kernel and unit carried frame. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.glued_step_admitted
theorem glued_step_admitted {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    GluedAdmitted compact Index (gluedStep compact Index s) := by
  have h := step_admitted compact Index s.phase s.direction hs.2.1 hs.2.2
    (own_sector compact Index hs)
  exact ⟨h.1, h.2.1⟩
/-- Agreement of carried generators identifies every component of the step. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.glued_step_eq_fixed
theorem glued_step_eq_fixed (δ : ℂ) (ν : Vec) {s : State compact Index}
    (hgen : stateGenerator s = sharedReturn δ ν) :
    gluedStep compact Index s = step compact Index δ ν s := by
  have hq : sharedReturn s.phase s.direction = sharedReturn δ ν := hgen
  have hk : GlobalReturnSuccessor.returnedKernel compact Index s.phase s.direction s =
      GlobalReturnSuccessor.returnedKernel compact Index δ ν s := by
    funext z w
    change s.kernelIn ((sharedReturn s.phase s.direction).mulVec z)
      ((sharedReturn s.phase s.direction).mulVec w) =
      s.kernelIn ((sharedReturn δ ν).mulVec z) ((sharedReturn δ ν).mulVec w)
    rw [hq]
  simp only [gluedStep, step, hk, hq]

/-- One pair-valued action uses the input's own generator at every event. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.gluedProposal
def gluedProposal : Drk.DRK.ClosureProposal Kernel (State compact Index) :=
  { proposal compact Index 0 0 with
    action := fun s => some (gluedKernel compact Index s, gluedStep compact Index s) }
/-- The glued and fixed-sector proposals agree wherever their generators agree. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.glued_action_eq_fixed
theorem glued_action_eq_fixed (δ : ℂ) (ν : Vec) {s : State compact Index}
    (hgen : stateGenerator s = sharedReturn δ ν) :
    (gluedProposal compact Index).action s = (proposal compact Index δ ν).action s := by
  have hq : sharedReturn s.phase s.direction = sharedReturn δ ν := hgen
  have hk : GlobalReturnSuccessor.returnedKernel compact Index s.phase s.direction s =
      GlobalReturnSuccessor.returnedKernel compact Index δ ν s := by
    funext z w
    change s.kernelIn ((sharedReturn s.phase s.direction).mulVec z)
      ((sharedReturn s.phase s.direction).mulVec w) =
      s.kernelIn ((sharedReturn δ ν).mulVec z) ((sharedReturn δ ν).mulVec w)
    rw [hq]
  simp only [gluedProposal, proposal, gluedKernel, gluedStep, step, hk, hq]
/-- The successor is extracted from this proposal's actual pair output. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.glued_actual_successor
theorem glued_actual_successor (s : State compact Index) :
    (gluedProposal compact Index).successor s = gluedStep compact Index s := rfl

/-- Public fixed-sector predecessors supply predecessors for the union. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.gluedDomain
def gluedDomain : (gluedProposal compact Index).AdmittedDomain where
  admitted := GluedAdmitted compact Index
  wellDefined := fun _ => ⟨_, rfl⟩
  carries := fun hs => hs
  prior := fun {s} hs => by
    obtain ⟨p, hp, hout⟩ :=
      (domain compact Index s.phase s.direction hs.2.1 hs.2.2).prior (own_sector compact Index hs)
    refine ⟨p, ⟨hp.1, hp.2.1⟩, ?_⟩
    change (gluedProposal compact Index).action p = some (kernel compact 3, s)
    rw [glued_action_eq_fixed compact Index s.phase s.direction hp.2.2]
    exact hout
/-- Exact return and continued admission hold on this nonempty constructed domain. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.glued_branch
theorem glued_branch : (gluedDomain compact Index).ReproductiveBranch where
  nonempty := by
    let ν : Vec := ![1,0]
    refine ⟨seedState compact Index 1 ν, rfl, ?_⟩
    constructor
    · norm_num [seedState]
    · norm_num [seedState, ν, Fin.sum_univ_two]
  continues := fun {s} hs => by
    refine ⟨gluedStep compact Index s, hs, ?_, glued_step_admitted compact Index hs⟩
    change some (gluedKernel compact Index s, _) = some (kernel compact 3, _)
    have hk := exact_kernel_return compact Index s.phase s.direction hs.2.1 hs.2.2
      (own_sector compact Index hs)
    simp only [gluedKernel, hk]
/-- The nonlinear action preserves the original sector along every history. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.glued_orbit_eq_fixed
theorem glued_orbit_eq_fixed (δ : ℂ) (ν : Vec)
    (hδ : ‖δ‖ = 1) (hν : ∑ i, Complex.normSq (ν i) = 1)
    {s : State compact Index} (hs : Admitted compact Index δ ν s) (k : ℕ) :
    ((gluedProposal compact Index).successor^[k]) s =
      ((proposal compact Index δ ν).successor^[k]) s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have ht := Drk.DRK.RecursiveResponse.orbit_admitted
      (proposal compact Index δ ν) (domain compact Index δ ν hδ hν)
      (branch compact Index δ ν hδ hν) hs k
    rw [glued_actual_successor, actual_successor]
    exact glued_step_eq_fixed compact Index δ ν ht.2.2


open CarriedAnchorFrame CommutatorSelection

/-- The generated return sends its unit first vector to minus its derived companion. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.own_direction
theorem own_direction {δ : ℂ} {ν : Vec}
    (hν : ∑ i, Complex.normSq (ν i) = 1) :
    (sharedReturn δ ν).mulVec ν = -companion δ ν := by
  have hn : (∑ i, star (ν i) * ν i) = 1 := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hν
    simpa [Complex.normSq_eq_conj_mul_self, Complex.star_def] using h
  have ho₀ := companion_orthogonal δ ν
  simp only [Fin.sum_univ_two] at ho₀
  have ho := congrArg star ho₀
  simp only [star_add, StarMul.star_mul, star_star, star_zero] at ho
  have hz : (∑ i, star (companion δ ν i) * ν i) = 0 := by
    simpa only [Fin.sum_univ_two, mul_comm] using ho
  rw [sharedReturn, tangentGenerator_eq_pairBlock, pairBlock_mulVec, hn, hz]
  simp

/-- Vary only the stored tangent-determinant phase of the admitted input. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.phaseCurve
def phaseCurve (s : State compact Index) (t : ℝ) : State compact Index :=
  { s with phase := Complex.exp ((t : ℂ) * Complex.I) * s.phase }

/-- Every phase-curve input remains admitted by this same nonlinear proposal. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.phase_curve_admitted
theorem phase_curve_admitted {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    GluedAdmitted compact Index (phaseCurve compact Index s t) := by
  refine ⟨hs.1, ?_, hs.2.2⟩
  change ‖Complex.exp ((t : ℂ) * Complex.I) * s.phase‖ = 1
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hs.2.1, mul_one]

/-- The phase curve starts at the original whole state. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.phase_curve_zero
theorem phase_curve_zero (s : State compact Index) :
    phaseCurve compact Index s 0 = s := by
  simp [phaseCurve]

/-- Compute the actual successor direction along the admitted phase curve. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.phase_successor_direction
theorem phase_successor_direction {s : State compact Index}
    (hs : GluedAdmitted compact Index s) (t : ℝ) :
    ((gluedProposal compact Index).successor (phaseCurve compact Index s t)).direction =
      -(Complex.exp ((t : ℂ) * Complex.I) • companion s.phase s.direction) := by
  change (sharedReturn (Complex.exp ((t : ℂ) * Complex.I) * s.phase) s.direction).mulVec
    s.direction = _
  rw [own_direction hs.2.2]
  congr 1
  ext i
  fin_cases i <;> simp [companion] <;> ring

/-- Differentiate the actual successor readout of this same proposal. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.phase_successor_direction_derivative
theorem phase_successor_direction_derivative {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    HasDerivAt
      (fun t : ℝ => ((gluedProposal compact Index).successor
        (phaseCurve compact Index s t)).direction)
      (-(Complex.I • companion s.phase s.direction)) 0 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using Complex.ofRealCLM.hasDerivAt
  have hd := (((h.mul_const Complex.I).cexp.smul_const
    (companion s.phase s.direction)).neg)
  simpa only [phase_successor_direction compact Index hs, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, mul_one, one_mul] using hd

/-- The actual phase-induced direction velocity cannot vanish. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.phase_successor_direction_nonzero
theorem phase_successor_direction_nonzero {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    -(Complex.I • companion s.phase s.direction) ≠ 0 := by
  have hm : companion s.phase s.direction ≠ 0 := by
    intro heq
    have hn := companion_normSq hs.2.1 hs.2.2
    simp only [heq, Pi.zero_apply, map_zero, Finset.sum_const_zero] at hn
    norm_num at hn
  exact neg_ne_zero.mpr (smul_ne_zero Complex.I_ne_zero hm)

/-- The computed phase velocity is orthogonal to the original carried direction. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.phase_successor_direction_transverse
theorem phase_successor_direction_transverse (s : State compact Index) :
    ∑ i, star (s.direction i) * (-(Complex.I • companion s.phase s.direction) i) = 0 := by
  have h := companion_orthogonal s.phase s.direction
  simp only [Fin.sum_univ_two] at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination -Complex.I * h



/-- Read the same kernel, phase, direction and every retained section as a packet. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.asPacket
def asPacket (s : State compact Index) : SymmetricCandidateStates.Packet 2 Index where
  kernelIn := s.kernelIn
  determinantPhase := s.phase
  anchor := s.direction
  content := fun i => (s.content i : Section)

/-- The actual successor realizes packet transport with its own carried generator.
The two kernel-coordinate conventions agree by exact canonical invariance. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.asPacket_successor
theorem asPacket_successor {s : State compact Index}
    (hs : GluedAdmitted compact Index s) :
    asPacket compact Index ((gluedProposal compact Index).successor s) =
      SymmetricCandidateStates.transport (stateGenerator s) (asPacket compact Index s) := by
  have hd : (stateGenerator s).det = 1 :=
    sharedReturn_det_one s.phase s.direction hs.2.1 hs.2.2
  have hU : (stateGenerator s).conjTranspose * stateGenerator s = 1 :=
    sharedReturn_unitary s.phase s.direction hs.2.1 hs.2.2
  have hUa : (stateGenerator s).conjTranspose.conjTranspose *
      (stateGenerator s).conjTranspose = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hU
  apply SymmetricCandidateStates.Packet.ext
  · funext z w
    change s.kernelIn ((stateGenerator s).mulVec z) ((stateGenerator s).mulVec w) =
      s.kernelIn ((stateGenerator s).conjTranspose.mulVec z)
        ((stateGenerator s).conjTranspose.mulVec w)
    rw [hs.1]
    exact (KernelSectionTransport.kernel_unitary_invariant compact 3 _ hU z w).trans
      (KernelSectionTransport.kernel_unitary_invariant compact 3 _ hUa z w).symm
  · change s.phase = (stateGenerator s).det * s.phase
    rw [hd, one_mul]
  · rfl
  · rfl

section ConcreteCandidates

/-- Retain arbitrary indexed kernel sections with phase one and first coordinate anchor. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.sectionCandidate
def sectionCandidate (labels : Index → Vec) : State compact Index where
  kernelIn := kernel compact 3
  phase := 1
  direction := ![1, 0]
  content := fun i =>
    ⟨kernelSection compact 3 (labels i), Submodule.subset_span ⟨labels i, rfl⟩⟩

/-- Both kernel signs admit these same carried-frame states in the glued branch. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.sectionCandidate_admitted
theorem sectionCandidate_admitted (labels : Index → Vec) :
    (gluedDomain compact Index).admitted (sectionCandidate compact Index labels) := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [sectionCandidate]
  · norm_num [sectionCandidate, Fin.sum_univ_two]

/-- The pair output is computed by the one glued action, with its exact maintained kernel. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.sectionCandidate_actual_output
theorem sectionCandidate_actual_output (labels : Index → Vec) :
    (gluedProposal compact Index).action (sectionCandidate compact Index labels) =
      some (kernel compact 3, gluedStep compact Index (sectionCandidate compact Index labels)) := by
  have hs := sectionCandidate_admitted compact Index labels
  have hk := exact_kernel_return compact Index
    (sectionCandidate compact Index labels).phase
    (sectionCandidate compact Index labels).direction hs.2.1 hs.2.2
    (own_sector compact Index hs)
  change some (gluedKernel compact Index (sectionCandidate compact Index labels), _) = _
  simp only [gluedKernel, hk]

/-- The calculated carrier at the coordinate frame is the signed quarter matrix. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.coordinate_return
theorem coordinate_return :
    sharedReturn 1 ![1, 0] = (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sharedReturn, tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pairBlock, companion]

/-- The actual successor carries minus the second coordinate anchor. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.sectionCandidate_successor_direction
theorem sectionCandidate_successor_direction (labels : Index → Vec) :
    ((gluedProposal compact Index).successor
      (sectionCandidate compact Index labels)).direction = ![0, -1] := by
  change (sharedReturn 1 ![1, 0]).mulVec ![1, 0] = _
  rw [coordinate_return]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Every retained section is transported by the same quarter matrix as the anchor. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.sectionCandidate_successor_content
theorem sectionCandidate_successor_content (labels : Index → Vec) (i : Index) :
    (((gluedProposal compact Index).successor
      (sectionCandidate compact Index labels)).content i : Section) =
      kernelSection compact 3 ![(labels i) 1, -(labels i) 0] := by
  change KernelSectionTransport.pullback (sharedReturn 1 ![1, 0])
    (kernelSection compact 3 (labels i)) = _
  rw [KernelSectionTransport.pullback_section, coordinate_return]
  congr 1
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Phase-only admitted input motion gives the actual transverse velocity minus i e₁. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.sectionCandidate_phase_derivative
theorem sectionCandidate_phase_derivative (labels : Index → Vec) :
    HasDerivAt
      (fun t : ℝ => ((gluedProposal compact Index).successor
        (phaseCurve compact Index (sectionCandidate compact Index labels) t)).direction)
      ![0, -Complex.I] 0 := by
  simpa [sectionCandidate, companion] using
    phase_successor_direction_derivative compact Index
      (sectionCandidate_admitted compact Index labels)

/-- Axis labels give explicit CH2 inverse cubics and CP2 cubics without discarding content. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.axisCandidate
def axisCandidate (r : Index → ℂ) : State compact Index :=
  sectionCandidate compact Index (fun i => ![r i, 0])

/-- The original axis section formula, for both signs of the same kernel family. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.axisCandidate_content
theorem axisCandidate_content (r : Index → ℂ) (i : Index) (z : Vec) :
    ((axisCandidate compact Index r).content i : Section) z =
      if compact then (1 + z 0 * star (r i)) ^ 3
      else ((1 - z 0 * star (r i)) ^ 3)⁻¹ := by
  cases compact <;>
    simp [axisCandidate, sectionCandidate, kernelSection, kernel, overlap, Fin.sum_univ_two]

/-- The produced axis sections are calculated from the actual successor on both geometries. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.axisCandidate_successor_content
theorem axisCandidate_successor_content (r : Index → ℂ) (i : Index) (z : Vec) :
    (((gluedProposal compact Index).successor
      (axisCandidate compact Index r)).content i : Section) z =
      if compact then (1 - z 1 * star (r i)) ^ 3
      else ((1 + z 1 * star (r i)) ^ 3)⁻¹ := by
  change (((gluedProposal compact Index).successor
      (sectionCandidate compact Index (fun i => ![r i, 0]))).content i : Section) z = _
  rw [sectionCandidate_successor_content]
  cases compact <;>
    simp [kernelSection, kernel, overlap, Fin.sum_univ_two, sub_eq_add_neg]

/-- For CH2, labels of norm below one and their produced labels both lie in the ball.
This asserts chart membership, not existence of an analytic RKHS realization. -/
-- Review role: SUPPORT | IntrinsicPhaseSuccessor.axis_labels_in_ball
theorem axis_labels_in_ball (r : Index → ℂ) (hr : ∀ i, ‖r i‖ < 1) (i : Index) :
    (∑ j, Complex.normSq ((![r i, 0] : Vec) j)) < 1 ∧
      (∑ j, Complex.normSq ((![0, -r i] : Vec) j)) < 1 := by
  have hnonneg := norm_nonneg (r i)
  have hlt := hr i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_zero, Complex.normSq_neg, add_zero, zero_add]
  rw [Complex.normSq_eq_norm_sq]
  constructor <;> nlinarith

/-- The variable-dimensional symmetric packet is this actual admitted state at n = 2. -/
-- Review role: BRIDGE | IntrinsicPhaseSuccessor.axisCandidate_asPacket
theorem axisCandidate_asPacket (r : Index → ℂ) :
    asPacket compact Index (axisCandidate compact Index r) =
      SymmetricCandidateStates.testPacket compact 2 Index 1 (0 : Fin 2) r := by
  apply SymmetricCandidateStates.Packet.ext
  · rfl
  · rfl
  · funext j
    fin_cases j <;>
      simp [asPacket, axisCandidate, sectionCandidate, SymmetricCandidateStates.testPacket,
        SymmetricCandidateStates.coordinateAnchor]
  · funext i
    change kernelSection compact 3 ![r i, 0] =
      kernelSection compact 3 (r i • SymmetricCandidateStates.coordinateAnchor (0 : Fin 2))
    congr 1
    ext j
    fin_cases j <;> simp [SymmetricCandidateStates.coordinateAnchor]

end ConcreteCandidates

end Drk.FPL.IntrinsicPhaseSuccessor
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
