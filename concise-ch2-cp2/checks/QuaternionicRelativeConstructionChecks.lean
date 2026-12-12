import Drk.Papers.NoFreeParameters.QuaternionicRelativeConstruction

noncomputable section
open Quaternion Drk.FPL Drk.DRK
open QuaternionicRelativePrimitive QuaternionicRelativeConstruction QuaternionicGeneratorContraction
open ConstructedKernelReturnConnections
open scoped BigOperators

-- The rigidity hypothesis is an actual admitted transition, not supplied kernel invariance.
example {S : Type*} (ki : S → Kernel) (extra : S → Prop) (a : S → ℍ) (next : S → S)
    (D : (seedProposal ki extra a next).AdmittedDomain) {s t : S}
    (h : D.Transition s t) : a s = 1 ∨ a s = -1 :=
  phase_real_of_transition ki extra a next D h

-- Nonreal i cannot pass even one such actual compact event.
example {S : Type*} (ki : S → Kernel) (extra : S → Prop) (a : S → ℍ) (next : S → S)
    (D : (seedProposal ki extra a next).AdmittedDomain) {s t : S}
    (ha : a s = iUnit) : ¬ D.Transition s t := by
  intro h
  have hr := phase_real_of_transition ki extra a next D h
  rw [ha] at hr
  rcases hr with h | h <;> have he := congrArg (fun q : ℍ => q.re) h <;>
    norm_num [iUnit] at he

-- Phase closure is explicit, and the branch supplies genuine outgoing events.
example {S : Type*} (ki : S → Kernel) (extra : S → Prop) (a : S → ℍ) (next : S → S)
    (D : (seedProposal ki extra a next).AdmittedDomain) (curve : ℝ → S) (base : ℍ)
    (ha : ∀ t, a (curve t) = phaseCurve iUnit base t)
    (hadm : ∀ t, D.admitted (curve t)) : ¬ D.ReproductiveBranch :=
  no_phase_closed_branch ki extra a next D curve iUnit base rfl ha hadm

-- Regeneration retains the full left and right blocks of an arbitrary pair.
example (u v x : Vec) :
    QuaternionicPairKernelReturn.generator (-v) u x =
      QuaternionicPairKernelReturn.generator u v x := rotated_pair_generator u v x

-- At a unit phase, this formal rotation is the actual common-Q pair transport.
example (a : ℍ) (ha : normSq a = 1) (k : Fin 4) (x : Vec) :
    QuaternionicPairKernelReturn.generator (quarter a (frameFirst a k))
      (quarter a (frameSecond a k)) x = quarter a x := by
  rw [frame_regenerated a ha,frame_generator]

-- The stored pair in the successor is the transported pair, not a separately reseeded one.
example (compact : Bool) {I : Type*} {s : State I} (hs : Admitted compact s) :
    frameFirst (step s).phase (step s).stage = stateGenerator s (frameFirst s.phase s.stage) ∧
      frameSecond (step s).phase (step s).stage = stateGenerator s (frameSecond s.phase s.stage) :=
  actual_pair_transported compact hs

-- Every arbitrary retained content vector uses that same calculated return.
example {I : Type*} (s : State I) (i : I) :
    (step s).content i = stateGenerator s (s.content i) := rfl

-- The stored phase is unchanged along this static-sector recursion.
example {I : Type*} (s : State I) : (step s).phase = s.phase := rfl

-- Explicit predecessors include every content component.
example (compact : Bool) {I : Type*} {s : State I} (hs : Admitted compact s) :
    step (predecessor s) = s := step_predecessor compact hs

-- Real compact sectors and all unit inverse sectors have recursive branches.
example (I : Type*) : (domain true I).ReproductiveBranch := branch true I
example (I : Type*) : (domain false I).ReproductiveBranch := branch false I

-- The inverse positive control really permits a nonreal phase and arbitrary content.
example {I : Type*} (content : I → Vec) :
    Admitted false (⟨quaternionicKernel false,iUnit,0,content⟩ : State I) := by
  exact ⟨rfl,iUnit_normSq⟩

-- The positive control is a selected sector: its compact admission does not claim phase closure.
example {I : Type*} (content : I → Vec) :
    ¬ Admitted true (⟨quaternionicKernel true,iUnit,0,content⟩ : State I) := by
  rintro ⟨_,h⟩
  rcases h with h | h <;> have he := congrArg (fun q : ℍ => q.re) h <;>
    norm_num [iUnit] at he

-- This recursive control moves retained content; recurrence is not pointwise identity.
example : (step (⟨quaternionicKernel true,1,0,fun _ : Unit => entering⟩ : State Unit)).content () =
    ![0,1] := by
  change stateGenerator _ entering = _
  rw [state_generator_formula,quarter_formula]
  simp [entering]

-- Inverse phase closure is supplied by this same explicit domain, not assumed.
example {I : Type*} {s : State I} (hs : Admitted false s) (t : ℝ) :
    (domain false I).Transition (phaseState s iUnit t) (step (phaseState s iUnit t)) :=
  inverse_phase_transition hs iUnit rfl iUnit_normSq t

-- One of these actual inverse events fails the compact face under precisely
-- the same generator, with its carried kernel and arbitrary content retained.
example {I : Type*} {s : State I} (hs : Admitted false s) :
    ∃ r : ℝ, ∃ x y : Vec,
      (domain false I).Transition (phaseState s iUnit r) (step (phaseState s iUnit r)) ∧
      (phaseState s iUnit r).kernelIn = s.kernelIn ∧
      (phaseState s iUnit r).content = s.content ∧
      quaternionicKernel true (stateGenerator (phaseState s iUnit r) x)
        (stateGenerator (phaseState s iUnit r) y) ≠ quaternionicKernel true x y := by
  obtain ⟨r, x, y, ht, hbad⟩ := inverse_event_compact_failure hs
  exact ⟨r, x, y, ht, rfl, rfl, hbad⟩

-- A literal inverse seed with any indexed content supplies the final
-- contradiction; neither a phase-family assumption nor compact admission
-- appears at this call site.
example {I : Type*} (content : I → Vec) :
    ¬ ∀ r : ℝ, ∀ x y : Vec,
      quaternionicKernel true
        (stateGenerator (phaseState (⟨quaternionicKernel false,1,0,content⟩ : State I) iUnit r) x)
        (stateGenerator (phaseState (⟨quaternionicKernel false,1,0,content⟩ : State I) iUnit r) y) =
          quaternionicKernel true x y :=
  no_joint_phase_return (show Admitted false
    (⟨quaternionicKernel false,1,0,content⟩ : State I) from ⟨rfl,by simp [phaseAllowed]⟩)

-- Phase variation retains every internal-kernel and indexed-content field at input.
example {I : Type*} (s : State I) (z : ℍ) (t : ℝ) :
    (phaseState s z t).kernelIn = s.kernelIn ∧ (phaseState s z t).content = s.content :=
  ⟨rfl,rfl⟩

-- The full-carrier derivative is the actual comparison of the admitted inverse family.
example {I : Type*} {s : State I} (hs : Admitted false s) (x : Vec) :
    HasDerivAt (fun t => stateGenerator (phaseState s iUnit t) (-stateGenerator s x))
      ![-(star s.phase*iUnit*s.phase)*x 0,iUnit*x 1] 0 :=
  actual_comparison_derivative hs iUnit rfl x

-- The contracted coordinate is the actual horizontal space at the produced seed anchor.
example {I : Type*} {s : State I} (hs : Admitted false s) (hstage : s.stage=0) (x : Vec) :
    (∑ i, star (frameFirst (step s).phase (step s).stage i) * x i)=0 ↔ x 1=0 :=
  actual_horizontal_at_seed hs hstage x

-- The actual phase-response direction is nonzero at the same unit inverse input.
example {I : Type*} {s : State I} (hs : Admitted false s) (hstage : s.stage=0) :
    HasDerivAt (fun t => frameFirst (step (phaseState s iUnit t)).phase
      (step (phaseState s iUnit t)).stage) ![0,iUnit*s.phase] 0 ∧
      (![0,iUnit*s.phase] : Vec) ≠ 0 := by
  refine ⟨phase_successor_anchor_derivative s hstage iUnit,?_⟩
  exact producedAnchor_velocity_nonzero iUnit s.phase iUnit_normSq hs.2

#print axioms phase_real_of_transition
#print axioms no_phase_family_of_transitions
#print axioms no_phase_closed_branch
#print axioms rotated_pair_generator
#print axioms frame_generator
#print axioms frame_step
#print axioms frame_regenerated
#print axioms state_generator_formula
#print axioms actual_pair_transported
#print axioms actual_generator_regenerated
#print axioms step_admitted
#print axioms actual_output
#print axioms step_predecessor
#print axioms branch
#print axioms inverse_phase_admitted
#print axioms inverse_phase_transition
#print axioms inverse_phase_event_compact_failure
#print axioms inverse_event_compact_failure
#print axioms no_joint_phase_return
#print axioms actual_comparison_derivative
#print axioms actual_primitive_zero
#print axioms actual_horizontal_at_seed
#print axioms phase_successor_anchor_derivative
