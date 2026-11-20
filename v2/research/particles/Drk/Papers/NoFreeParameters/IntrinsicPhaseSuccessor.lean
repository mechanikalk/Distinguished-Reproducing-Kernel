import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Paper extract: glue the existing CH2/CP2 fixed-generator sectors into
the actual state-dependent successor, preserve the regenerated return, and
calculate its nonzero phase-induced direction derivative. Retained
definitions and proofs are unchanged; packet interfaces, phase-selection
alternatives, and specialized axis examples are omitted.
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

end Drk.FPL.IntrinsicPhaseSuccessor
-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
