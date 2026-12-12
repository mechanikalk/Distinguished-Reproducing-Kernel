-- Review setup: SUPPORT | unnamed instances and section setup; roles: docs/lean-review-roles.md
import Drk.Papers.NoFreeParameters.ConstructedKernelReturnConnections
import Drk.Papers.NoFreeParameters.QuaternionicRelativeCompactRigidity

/-!
Connect the quaternionic relative-pair calculation to the SAME actual carried
kernel proposal. An admitted compact transition forces its seed phase to be
real ±1. The constructed inverse branch supplies its imaginary phase curve's
admission. An actual event of this curve necessarily fails compact return by
the SAME generator, excluding joint return of these two specified faces.
For an independently supplied compact domain, phase closure remains explicit.

The positive control below retains the internally stored kernel, phase, a
four-stage carried pair, and arbitrary indexed vector content. One calculated
pair generator transports the pair and every content vector. Its static real
compact sectors have exact return, renewal and predecessors; unit inverse
sectors do as well. These selected finite pair sectors are component recursive
constructions, not the full symmetry-defined DRK domain, analytic section
realizations, or an exclusion of every quaternionic datum.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Drk.FPL.QuaternionicRelativeConstruction
open Quaternion Drk.DRK QuaternionicRelativePrimitive QuaternionicPairReturn
open QuaternionicRelativeCompactRigidity ConstructedKernelReturnConnections
open scoped BigOperators

-- Review role: SUPPORT | QuaternionicRelativeConstruction.Kernel
abbrev Kernel := Vec → Vec → ℍ

/-- Specialize the existing actual quaternionic proposal to the calculated seed
pair. No independent return predicate is installed in its action. -/
-- Review role: BRIDGE | QuaternionicRelativeConstruction.seedProposal
def seedProposal {State : Type*} (kernelIn : State → Kernel) (extra : State → Prop)
    (phase : State → ℍ) (next : State → State) :=
  quaternionicProposal true kernelIn extra (fun _ => entering) (fun s => partner (phase s)) next

/-- Real-phase rigidity now consumes a genuine admitted transition. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.phase_real_of_transition
theorem phase_real_of_transition {State : Type*} (kernelIn : State → Kernel)
    (extra : State → Prop) (phase : State → ℍ) (next : State → State)
    (D : (seedProposal kernelIn extra phase next).AdmittedDomain)
    {s t : State} (h : D.Transition s t) : phase s = 1 ∨ phase s = -1 := by
  apply (quarter_compact_return_iff (phase s)).mp
  exact CarriedKernelReturn.exact_return_of_transition
    (quaternionicKernel true) (quaternionic_kernel_nonzero true)
    kernelIn extra (fun s => QuaternionicPairKernelReturn.generator entering (partner (phase s)))
    next D h

/-- A phase family of actual admitted events cannot return this compact kernel.
Its only family premise concerns state phases; return comes from transitions. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.no_phase_family_of_transitions
theorem no_phase_family_of_transitions {State : Type*} (kernelIn : State → Kernel)
    (extra : State → Prop) (phase : State → ℍ) (next : State → State)
    (D : (seedProposal kernelIn extra phase next).AdmittedDomain)
    (curve : ℝ → State) (z a : ℍ) (hz : z.re = 0)
    (hphase : ∀ r, phase (curve r) = phaseCurve z a r)
    (hevents : ∀ r, ∃ t, D.Transition (curve r) t) : False := by
  apply phase_compact_return_impossible z a hz
  intro r
  obtain ⟨t, ht⟩ := hevents r
  have he := phase_real_of_transition kernelIn extra phase next D ht
  rw [hphase r] at he
  exact (quarter_compact_return_iff _).mpr he

/-- Phase closure remains an explicit construction-specific supplier. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.no_phase_closed_branch
theorem no_phase_closed_branch {State : Type*} (kernelIn : State → Kernel)
    (extra : State → Prop) (phase : State → ℍ) (next : State → State)
    (D : (seedProposal kernelIn extra phase next).AdmittedDomain)
    (curve : ℝ → State) (z a : ℍ) (hz : z.re = 0)
    (hphase : ∀ r, phase (curve r) = phaseCurve z a r)
    (hadmitted : ∀ r, D.admitted (curve r)) : ¬ D.ReproductiveBranch := by
  intro B
  exact no_phase_family_of_transitions kernelIn extra phase next D curve z a hz hphase
    (fun r => B.continues (hadmitted r))

/-- The common quarter rotates the two defining vectors. Regeneration retains
BOTH quaternionic bracket blocks; no complex trace correction is substituted. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.rotated_pair_generator
theorem rotated_pair_generator (u v x : Vec) :
    QuaternionicPairKernelReturn.generator (-v) u x =
      QuaternionicPairKernelReturn.generator u v x := by
  have hblock : pairBlock (-v) u = pairBlock u v := by
    funext i j
    simp [pairBlock, sub_eq_add_neg, add_comm]
  have hcorrection : pairCorrection (-v) u = pairCorrection u v := by
    simp [pairCorrection, sub_eq_add_neg, add_comm]
  simp only [QuaternionicPairKernelReturn.generator, tangentAction, hcorrection]
  congr 1
  funext i
  simp only [pairOperator_apply, hblock]

-- Review role: SUPPORT | QuaternionicRelativeConstruction.frameFirst
def frameFirst (a : ℍ) (k : Fin 4) : Vec := ![entering, -partner a, -entering, partner a] k
-- Review role: SUPPORT | QuaternionicRelativeConstruction.frameSecond
def frameSecond (a : ℍ) (k : Fin 4) : Vec := ![partner a, entering, -partner a, -entering] k

-- Review role: BRIDGE | QuaternionicRelativeConstruction.frame_generator
theorem frame_generator (a : ℍ) (k : Fin 4) (x : Vec) :
    QuaternionicPairKernelReturn.generator (frameFirst a k) (frameSecond a k) x =
      quarter a x := by
  fin_cases k
  · rfl
  · exact rotated_pair_generator entering (partner a) x
  · exact (rotated_pair_generator (-partner a) entering x).trans
      (rotated_pair_generator entering (partner a) x)
  · simpa only [neg_neg] using
      (rotated_pair_generator (-entering) (-partner a) x).trans
        ((rotated_pair_generator (-partner a) entering x).trans
          (rotated_pair_generator entering (partner a) x))

-- Review role: BRIDGE | QuaternionicRelativeConstruction.frame_step
theorem frame_step (a : ℍ) (ha : normSq a = 1) (k : Fin 4) :
    frameFirst a (k+1) = quarter a (frameFirst a k) ∧
      frameSecond a (k+1) = quarter a (frameSecond a k) := by
  have hleft : star a*a=1 := by rw [star_mul_self,ha,coe_one]
  fin_cases k <;> constructor <;> funext i <;> fin_cases i <;>
    simp [frameFirst,frameSecond,quarter_formula,entering,partner,hleft,
      Matrix.cons_val_two,Matrix.cons_val_three]

/-- The generated return of the ACTUALLY transported pair is the same return. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.frame_regenerated
theorem frame_regenerated (a : ℍ) (ha : normSq a = 1) (k : Fin 4) (x : Vec) :
    QuaternionicPairKernelReturn.generator (quarter a (frameFirst a k))
      (quarter a (frameSecond a k)) x =
        QuaternionicPairKernelReturn.generator (frameFirst a k) (frameSecond a k) x := by
  rw [← (frame_step a ha k).1, ← (frame_step a ha k).2,
    frame_generator, frame_generator]

-- Review role: SUPPORT | QuaternionicRelativeConstruction.State
@[ext] structure State (Index : Type*) where
  kernelIn : Kernel
  phase : ℍ
  stage : Fin 4
  content : Index → Vec

-- Review role: SUPPORT | QuaternionicRelativeConstruction.phaseAllowed
def phaseAllowed (compact : Bool) (a : ℍ) : Prop :=
  if compact then a=1 ∨ a= -1 else normSq a=1

private theorem allowed_unit {compact : Bool} {a : ℍ} (ha : phaseAllowed compact a) :
    normSq a=1 := by
  cases compact
  · exact ha
  · rcases ha with rfl | rfl <;> norm_num

private theorem allowed_return {compact : Bool} {a : ℍ} (ha : phaseAllowed compact a)
    (x y : Vec) : quaternionicKernel compact (quarter a x) (quarter a y) =
      quaternionicKernel compact x y := by
  cases compact
  · exact inverse_kernel_return a ha x y
  · exact (quarter_compact_return_iff a).mpr ha x y

-- Review role: SUPPORT | QuaternionicRelativeConstruction.stateGenerator
def stateGenerator {Index : Type*} (s : State Index) : Vec → Vec :=
  QuaternionicPairKernelReturn.generator (frameFirst s.phase s.stage) (frameSecond s.phase s.stage)

-- Review role: BRIDGE | QuaternionicRelativeConstruction.state_generator_formula
theorem state_generator_formula {Index : Type*} (s : State Index) (x : Vec) :
    stateGenerator s x = quarter s.phase x := frame_generator s.phase s.stage x

/-- Stored phase and pair stage are retained; every vector uses the same Q.
The internal kernel is updated by precisely that same pullback. -/
-- Review role: SUPPORT | QuaternionicRelativeConstruction.step
def step {Index : Type*} (s : State Index) : State Index where
  kernelIn := CarriedKernelReturn.returnedKernel State.kernelIn stateGenerator s
  phase := s.phase
  stage := s.stage+1
  content := fun i => stateGenerator s (s.content i)

-- Review role: BRIDGE | QuaternionicRelativeConstruction.proposal
def proposal (compact : Bool) (Index : Type*) :=
  quaternionicProposal compact State.kernelIn (fun s => phaseAllowed compact s.phase)
    (fun s : State Index => frameFirst s.phase s.stage)
    (fun s => frameSecond s.phase s.stage) step

-- Review role: SUPPORT | QuaternionicRelativeConstruction.Admitted
def Admitted (compact : Bool) {Index : Type*} (s : State Index) : Prop :=
  s.kernelIn = quaternionicKernel compact ∧ phaseAllowed compact s.phase

-- Review role: MAIN | QuaternionicRelativeConstruction.actual_pair_transported
theorem actual_pair_transported (compact : Bool) {Index : Type*} {s : State Index}
    (hs : Admitted compact s) :
    frameFirst (step s).phase (step s).stage = stateGenerator s (frameFirst s.phase s.stage) ∧
      frameSecond (step s).phase (step s).stage = stateGenerator s (frameSecond s.phase s.stage) := by
  simpa only [step, state_generator_formula] using frame_step s.phase (allowed_unit hs.2) s.stage

-- Review role: MAIN | QuaternionicRelativeConstruction.actual_generator_regenerated
theorem actual_generator_regenerated {Index : Type*} (s : State Index) :
    stateGenerator (step s) = stateGenerator s := by
  funext x
  simp only [state_generator_formula]
  rfl

private theorem returned_kernel (compact : Bool) {Index : Type*} {s : State Index}
    (hs : Admitted compact s) :
    CarriedKernelReturn.returnedKernel State.kernelIn stateGenerator s =
      quaternionicKernel compact := by
  funext x y
  simp only [CarriedKernelReturn.returnedKernel,hs.1,state_generator_formula]
  exact allowed_return hs.2 x y

-- Review role: BRIDGE | QuaternionicRelativeConstruction.step_admitted
theorem step_admitted (compact : Bool) {Index : Type*} {s : State Index}
    (hs : Admitted compact s) : Admitted compact (step s) :=
  ⟨returned_kernel compact hs,hs.2⟩

-- Review role: BRIDGE | QuaternionicRelativeConstruction.actual_output
theorem actual_output (compact : Bool) {Index : Type*} {s : State Index}
    (hs : Admitted compact s) :
    (proposal compact Index).action s = some (quaternionicKernel compact,step s) := by
  change some (CarriedKernelReturn.returnedKernel State.kernelIn stateGenerator s,step s) = _
  rw [returned_kernel compact hs]

-- Review role: SUPPORT | QuaternionicRelativeConstruction.predecessor
def predecessor {Index : Type*} (s : State Index) : State Index where
  kernelIn := s.kernelIn
  phase := s.phase
  stage := s.stage-1
  content := fun i => -quarter s.phase (s.content i)

-- Review role: BRIDGE | QuaternionicRelativeConstruction.predecessor_admitted
theorem predecessor_admitted (compact : Bool) {Index : Type*} {s : State Index}
    (hs : Admitted compact s) : Admitted compact (predecessor s) := hs

-- Review role: MAIN | QuaternionicRelativeConstruction.step_predecessor
theorem step_predecessor (compact : Bool) {Index : Type*} {s : State Index}
    (hs : Admitted compact s) : step (predecessor s) = s := by
  have hk := returned_kernel compact (predecessor_admitted compact hs)
  cases s with
  | mk k a stage content =>
    apply State.ext
    · exact hk.trans hs.1.symm
    · rfl
    · simp [step,predecessor]
    · funext i
      simpa only [step,state_generator_formula,predecessor] using
        (quarter_inverse a (allowed_unit hs.2) (content i)).1

-- Review role: BRIDGE | QuaternionicRelativeConstruction.domain
def domain (compact : Bool) (Index : Type*) : (proposal compact Index).AdmittedDomain where
  admitted := Admitted compact
  wellDefined := fun _ => ⟨_,rfl⟩
  carries := fun hs => hs
  prior := fun {s} hs =>
    ⟨predecessor s,predecessor_admitted compact hs,
      (actual_output compact (predecessor_admitted compact hs)).trans
        (congrArg (fun t => some (quaternionicKernel compact,t)) (step_predecessor compact hs))⟩

/-- A recursive positive control for the selected static pair sectors. This
proves exactly the displayed closure API, not the full DRK datum. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.branch
theorem branch (compact : Bool) (Index : Type*) : (domain compact Index).ReproductiveBranch where
  nonempty := by
    refine ⟨⟨quaternionicKernel compact,1,0,fun _=>0⟩,rfl,?_⟩
    cases compact <;> simp [phaseAllowed]
  continues := fun hs => ⟨step _,hs,actual_output compact hs,step_admitted compact hs⟩

/-- Vary only the stored quaternionic phase. The internal kernel, pair stage,
and arbitrary indexed content are unchanged in this family of inputs. -/
-- Review role: SUPPORT | QuaternionicRelativeConstruction.phaseState
def phaseState {Index : Type*} (s : State Index) (z : ℍ) (r : ℝ) : State Index :=
  {s with phase := phaseCurve z s.phase r}

-- Review role: BRIDGE | QuaternionicRelativeConstruction.phase_state_zero
theorem phase_state_zero {Index : Type*} (s : State Index) (z : ℍ) : phaseState s z 0 = s := by
  simp [phaseState,phaseCurve_zero]

/-- For the constructed inverse branch, phase admission is DERIVED from the
same explicit domain. No phase-closure premise is added to the abstract datum. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.inverse_phase_admitted
theorem inverse_phase_admitted {Index : Type*} {s : State Index}
    (hs : Admitted false s) (z : ℍ) (hz : z.re=0) (hn : normSq z=1) (r : ℝ) :
    Admitted false (phaseState s z r) :=
  ⟨hs.1,phaseCurve_unit z s.phase hz hn (allowed_unit hs.2) r⟩

-- Review role: MAIN | QuaternionicRelativeConstruction.inverse_phase_transition
theorem inverse_phase_transition {Index : Type*} {s : State Index}
    (hs : Admitted false s) (z : ℍ) (hz : z.re=0) (hn : normSq z=1) (r : ℝ) :
    (domain false Index).Transition (phaseState s z r) (step (phaseState s z r)) := by
  have ht := inverse_phase_admitted hs z hz hn r
  exact ⟨ht,actual_output false ht,step_admitted false ht⟩

/-- The inverse domain supplies an actual phase event whose SAME generated
pair return fails the compact face. All indexed content and the internally
carried inverse kernel remain in the phase-varied state; neither compact
admission nor an independent phase-closure premise is supplied. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.inverse_phase_event_compact_failure
theorem inverse_phase_event_compact_failure {Index : Type*} {s : State Index}
    (hs : Admitted false s) (z : ℍ) (hz : z.re = 0) (hn : normSq z = 1) :
    ∃ r : ℝ, ∃ x y : Vec,
      (domain false Index).Transition (phaseState s z r) (step (phaseState s z r)) ∧
      quaternionicKernel true (stateGenerator (phaseState s z r) x)
        (stateGenerator (phaseState s z r) y) ≠ quaternionicKernel true x y := by
  obtain ⟨r, hr⟩ := not_forall.mp (phase_compact_return_impossible z s.phase hz)
  obtain ⟨x, hx⟩ := not_forall.mp hr
  obtain ⟨y, hy⟩ := not_forall.mp hx
  refine ⟨r, x, y, inverse_phase_transition hs z hz hn r, ?_⟩
  simpa only [state_generator_formula, phaseState, quaternionicKernel] using hy

/-- Fixing the actual quaternion-i direction removes even the choice and
unit/purity proofs from the final joint-return witness. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.inverse_event_compact_failure
theorem inverse_event_compact_failure {Index : Type*} {s : State Index}
    (hs : Admitted false s) :
    ∃ r : ℝ, ∃ x y : Vec,
      (domain false Index).Transition
        (phaseState s QuaternionicGeneratorContraction.iUnit r)
        (step (phaseState s QuaternionicGeneratorContraction.iUnit r)) ∧
      quaternionicKernel true
        (stateGenerator (phaseState s QuaternionicGeneratorContraction.iUnit r) x)
        (stateGenerator (phaseState s QuaternionicGeneratorContraction.iUnit r) y) ≠
          quaternionicKernel true x y :=
  inverse_phase_event_compact_failure hs QuaternionicGeneratorContraction.iUnit rfl
    QuaternionicGeneratorContraction.iUnit_normSq

/-- The already-admitted inverse phase family cannot also return the compact
kernel under its same actual generators. This is a joint-face contradiction,
not a transfer of admission between the two different kernel domains. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.no_joint_phase_return
theorem no_joint_phase_return {Index : Type*} {s : State Index}
    (hs : Admitted false s) :
    ¬ ∀ r : ℝ, ∀ x y : Vec,
      quaternionicKernel true
        (stateGenerator (phaseState s QuaternionicGeneratorContraction.iUnit r) x)
        (stateGenerator (phaseState s QuaternionicGeneratorContraction.iUnit r) y) =
          quaternionicKernel true x y := by
  obtain ⟨r, x, y, _, hbad⟩ := inverse_event_compact_failure hs
  intro h
  exact hbad (h r x y)

/-- The earlier relative derivative is the comparison of ACTUAL generators on
the full H² carrier. For unit z, the preceding theorem supplies admission of
the entire curve; this derivative formula itself only needs purity. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.actual_comparison_derivative
theorem actual_comparison_derivative {Index : Type*} {s : State Index}
    (hs : Admitted false s) (z : ℍ) (hz : z.re=0) (x : Vec) :
    HasDerivAt (fun r => stateGenerator (phaseState s z r) (-stateGenerator s x))
      ![-(star s.phase*z*s.phase)*x 0,z*x 1] 0 := by
  simpa only [state_generator_formula,phaseState,comparison] using
    comparison_derivative z s.phase hz (allowed_unit hs.2) x

/-- The full four-real-direction contraction on the first quaternionic
coordinate vanishes for these actual relative generators. The theorem
`actual_horizontal_at_seed` identifies this coordinate with the actual
boundary-horizontal carrier at seed stage zero. Unit z supplies admission of
the whole curve; the contraction identity only needs purity. -/
-- Review role: MAIN | QuaternionicRelativeConstruction.actual_primitive_zero
theorem actual_primitive_zero {Index : Type*} {s : State Index}
    (hs : Admitted false s) (z : ℍ) (hz : z.re=0) :
    (∑ i : Fin 4, QuaternionicGeneratorContraction.beta
      (QuaternionicGeneratorContraction.quaternionBasis i)
      (deriv (fun r => (stateGenerator (phaseState s z r)
        (-stateGenerator s ![QuaternionicGeneratorContraction.quaternionBasis i,0])) 0) 0)) = 0 := by
  simpa only [primitiveContraction,horizontalVelocity,comparison,
    state_generator_formula,phaseState] using
      primitiveContraction_zero z s.phase hz (allowed_unit hs.2)

/-- At seed stage zero, the actual successor's first carried vector is the
produced boundary anchor from the relative-family calculation. -/
-- Review role: BRIDGE | QuaternionicRelativeConstruction.phase_successor_anchor
theorem phase_successor_anchor {Index : Type*} (s : State Index) (hs : s.stage=0)
    (z : ℍ) (r : ℝ) :
    frameFirst (step (phaseState s z r)).phase (step (phaseState s z r)).stage =
      producedAnchor (phaseCurve z s.phase r) := by
  simp [step,phaseState,hs,frameFirst,partner,producedAnchor_formula]

/-- At seed stage zero, the actual produced anchor identifies the horizontal
space used in the full four-direction contraction above. -/
-- Review role: BRIDGE | QuaternionicRelativeConstruction.actual_horizontal_at_seed
theorem actual_horizontal_at_seed {Index : Type*} {s : State Index}
    (hs : Admitted false s) (hstage : s.stage=0) (x : Vec) :
    (∑ i, star (frameFirst (step s).phase (step s).stage i) * x i) = 0 ↔ x 1=0 := by
  have he : frameFirst (step s).phase (step s).stage = producedAnchor s.phase := by
    simpa only [phase_state_zero,phaseCurve_zero] using
      phase_successor_anchor s hstage 0 0
  rw [he]
  exact horizontal_at_anchor s.phase (allowed_unit hs.2) x

-- Review role: MAIN | QuaternionicRelativeConstruction.phase_successor_anchor_derivative
theorem phase_successor_anchor_derivative {Index : Type*} (s : State Index) (hs : s.stage=0)
    (z : ℍ) :
    HasDerivAt (fun r => frameFirst (step (phaseState s z r)).phase
      (step (phaseState s z r)).stage) ![0,z*s.phase] 0 := by
  simpa only [phase_successor_anchor s hs] using producedAnchor_derivative z s.phase

end Drk.FPL.QuaternionicRelativeConstruction
