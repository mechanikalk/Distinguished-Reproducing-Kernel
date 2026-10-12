import Drk.Papers.NoFreeParameters.ConstructedUniqueness

noncomputable section
open Drk.FPL Drk.FPL.ConstructedUniqueness
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ReproductiveSpecificationSymmetry
open ActualSuccessorCovariance KernelJetCarrier CarriedAnchorFrame
open CarriedFrameEquivalence

#print axioms rule_eq_actual
#print axioms exists_unique_rule
#print axioms history_kernel_and_admission
#print axioms history_eq_iterates
#print axioms histories_unique
#print axioms exists_unique_history
#print axioms histories_transport
#print axioms state_eq_frame_transport_iff
#print axioms histories_frame_equivalent

private theorem nonreal_frame_change :
    coordinateChange 1 (![1, 0] : Vec) Complex.I (![0, 1] : Vec) =
      !![0, -Complex.I; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [coordinateChange, frame, companion, Matrix.mul_apply, Fin.sum_univ_two]

-- The uniquely determined coordinate change must retain a non-real carried
-- phase. It cannot silently restrict all frame changes to determinant one.
example (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (hanchor : U.mulVec (![1, 0] : Vec) = ![0, 1]) (hphase : U.det = Complex.I) :
    U = !![0, -Complex.I; 1, 0] := by
  have h := coordinateChange_unique (δ := (1 : ℂ))
    (u := (![1, 0] : Vec)) (by norm_num)
    (by norm_num [Fin.sum_univ_two]) U hU hanchor (by simpa using hphase)
  exact h.trans nonreal_frame_change

private def zeroContentSeed (compact : Bool) : State compact Unit :=
  seedState compact Unit 1 ![1, 0]

private theorem zeroContentSeed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (zeroContentSeed compact) := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [zeroContentSeed, seedState]
  · norm_num [zeroContentSeed, seedState, Fin.sum_univ_two]

-- Complete zero-content seeds with different anchors and carried phases have
-- histories related by one fixed, explicitly non-real coordinate change.
example (compact : Bool) (history other : ℕ → State compact Unit)
    (returned otherReturned : ℕ → Kernel)
    (hzero : history 0 = zeroContentSeed compact)
    (hotherzero : other 0 = seedState compact Unit Complex.I ![0, 1])
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1)))
    (hother : ∀ n, Specification (other n) (otherReturned n, other (n + 1)))
    (n : ℕ) :
    other n = transportState compact Unit !![0, -Complex.I; 1, 0] (history n) := by
  have hcontent : ∀ i, (other 0).content i = sectionTransport compact
      (coordinateChange (history 0).phase (history 0).direction
        (other 0).phase (other 0).direction) ((history 0).content i) := by
    intro i
    rw [hzero, hotherzero]
    apply Subtype.ext
    rfl
  have he := histories_frame_equivalent history other returned otherReturned
    hstep hother hcontent n
  simpa only [hzero, hotherzero, zeroContentSeed, seedState, nonreal_frame_change] using he

-- Any proposed history of this seed must move the complete state, while both
-- its returned kernel and its successor's internal kernel remain exactly K.
-- The returned-kernel sequence is arbitrary in the hypotheses, on both signs.
example (compact : Bool) (history : ℕ → State compact Unit) (returned : ℕ → Kernel)
    (hzero : history 0 = zeroContentSeed compact)
    (hstep : ∀ n, Specification (history n) (returned n, history (n + 1))) :
    (history 1).direction = ![0, -1] ∧ history 1 ≠ history 0 ∧
      returned 0 = kernel compact 3 ∧ (history 1).kernelIn = kernel compact 3 := by
  have hd : (history 1).direction = ![0, -1] := by
    rw [history_eq_iterates history returned hzero hstep 1]
    change (sharedReturn (1 : ℂ) (![1, 0] : Vec)).mulVec ![1, 0] = _
    rw [own_direction (by norm_num [Fin.sum_univ_two])]
    funext i
    fin_cases i <;> norm_num [companion]
  refine ⟨hd, ?_, (history_kernel_and_admission history returned hstep 0).1,
    (history_kernel_and_admission history returned hstep 1).2.1⟩
  intro he
  have hcoordinate := congrArg (fun s : State compact Unit => s.direction 0) he
  rw [hzero] at hcoordinate
  change (history 1).direction 0 = 1 at hcoordinate
  rw [hd] at hcoordinate
  norm_num at hcoordinate

private def originSection (compact : Bool) : sectionSpan compact :=
  ⟨kernelSection compact 3 (0 : Vec), Submodule.subset_span ⟨0, rfl⟩⟩

private def markedSeed (compact : Bool) : State compact Unit :=
  { zeroContentSeed compact with content := fun _ => originSection compact }

private theorem markedSeed_admitted (compact : Bool) :
    GluedAdmitted compact Unit (markedSeed compact) :=
  zeroContentSeed_admitted compact

-- The same valid frame does not erase arbitrary section content. These two
-- admitted states are never coordinate-equivalent, even for arbitrary U.
example (compact : Bool) :
    GluedAdmitted compact Unit (zeroContentSeed compact) ∧
    GluedAdmitted compact Unit (markedSeed compact) ∧
    (zeroContentSeed compact).phase = (markedSeed compact).phase ∧
    (zeroContentSeed compact).direction = (markedSeed compact).direction ∧
    ∀ U : Matrix (Fin 2) (Fin 2) ℂ,
      transportState compact Unit U (zeroContentSeed compact) ≠ markedSeed compact := by
  refine ⟨zeroContentSeed_admitted compact, markedSeed_admitted compact, rfl, rfl, ?_⟩
  intro U he
  have hc := congrArg (fun s : State compact Unit => (s.content () : Section) 0) he
  change (0 : ℂ) = kernel compact 3 0 0 at hc
  cases compact <;> norm_num [kernel, overlap] at hc
