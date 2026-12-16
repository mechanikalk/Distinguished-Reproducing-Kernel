import Drk.Papers.NoFreeParameters.GlobalReturnSuccessor

noncomputable section
open Matrix Drk.FPL.GlobalReturnSuccessor Drk.FPL.CarriedAnchorFrame
  Drk.FPL.CommutatorSelection Drk.FPL.KernelJetCarrier Drk.FPL.KernelSectionTransport

#print axioms sharedReturn_unitary
#print axioms sharedReturn_det_one
#print axioms fullCarrier_det_one
#print axioms fullCarrier_unitary
#print axioms fullCarrier_preservesForm
#print axioms fullCarrier_projective
#print axioms fullCarrier_section_transport
#print axioms sectionTransport
#print axioms carriage
#print axioms actual_successor
#print axioms exact_kernel_return
#print axioms generator_regenerated
#print axioms step_admitted
#print axioms branch
#print axioms recursive_kernel_and_generator
#print axioms carried_direction_nonzero

private def direction : Vec := ![1, 0]

private theorem direction_unit : ∑ i, Complex.normSq (direction i) = 1 := by
  norm_num [direction, Fin.sum_univ_two]

private theorem quarter_matrix : sharedReturn 1 direction = !![0, 1; -1, 0] := by
  rw [sharedReturn, tangentGenerator_eq_pairBlock]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pairBlock, companion, direction]

private def point (i : Fin 2) : Vec := fun j => if j = i then 1 / 2 else 0

private def sampleSection (i : Fin 2) : sectionSpan false :=
  ⟨kernelSection false 3 (point i), Submodule.subset_span ⟨point i, rfl⟩⟩

private def sample : State false (Fin 2) where
  kernelIn := kernel false 3
  phase := 1
  direction := direction
  content := sampleSection

private theorem sample_admitted : Admitted false (Fin 2) 1 direction sample :=
  ⟨rfl, ⟨by simp [sample], direction_unit⟩, rfl⟩

-- This constructed branch has a genuine whole-state change.
private theorem whole_state_changes :
    (proposal false (Fin 2) 1 direction).successor sample ≠ sample := by
  intro h
  rw [actual_successor] at h
  have hv := congrArg (fun s : State false (Fin 2) => s.direction 1) h
  change ((sharedReturn 1 direction).mulVec direction) 1 = direction 1 at hv
  rw [quarter_matrix] at hv
  norm_num [direction, mulVec, dotProduct, Fin.sum_univ_two] at hv

private theorem first_content_formula :
    (((proposal false (Fin 2) 1 direction).successor sample).content 0 : Section) =
      kernelSection false 3 ![0, -1 / 2] := by
  change pullback (sharedReturn 1 direction) (kernelSection false 3 (point 0)) = _
  rw [pullback_section, quarter_matrix]
  congr 1
  ext i
  fin_cases i <;> norm_num [point, mulVec, dotProduct, Fin.sum_univ_two]

-- Indexed section content actually evolves as well, rather than only the frame.
private theorem section_content_changes :
    ((proposal false (Fin 2) 1 direction).successor sample).content 0 ≠ sample.content 0 := by
  intro h
  have hv := congrArg (fun f : sectionSpan false => (f : Section) (point 0)) h
  dsimp only at hv
  rw [first_content_formula] at hv
  change kernelSection false 3 ![0, -1 / 2] (point 0) =
    kernelSection false 3 (point 0) (point 0) at hv
  norm_num [kernelSection, kernel, overlap, point, Fin.sum_univ_two,
    Complex.star_def, map_ofNat] at hv

#print axioms whole_state_changes
#print axioms section_content_changes

-- No fresh renewal hypothesis: the constructed branch supplies every iterate.
example (n : ℕ) :
    let next := ((proposal false (Fin 2) 1 direction).successor^[n]) sample
    next.kernelIn = kernel false 3 ∧ stateGenerator next = sharedReturn 1 direction :=
  recursive_kernel_and_generator false (Fin 2) 1 direction (by simp) direction_unit sample_admitted n

-- Every indexed component uses the same operator, with no bound on the index type.
example (Index : Type*) (s : State false Index) (i : Index) (z : Vec) :
    (((proposal false Index 1 direction).successor s).content i : Section) z =
      (s.content i : Section) ((sharedReturn 1 direction).conjTranspose.mulVec z) := rfl

-- The same actual successor is reconstructed by the inverse full C3 carrier.
example (Index : Type*) (s : State false Index) (i : Index) :
    (((proposal false Index 1 direction).successor s).content i : Section) =
      Drk.FPL.ProjectiveKernelTransport.chartPullback false 3
        (fullCarrier 1 direction).conjTranspose (s.content i : Section) :=
  (fullCarrier_section_transport false 1 direction (s.content i)).symm

-- The first component is computed from the internal kernel, not hard-coded K.
example : returnedKernel false (Fin 2) 1 direction {sample with kernelIn := 0} = 0 := rfl

example : ¬ Admitted false (Fin 2) 1 direction {sample with kernelIn := 0} := by
  intro h
  have hk := congrFun (congrFun h.1 0) 0
  norm_num [kernel, overlap] at hk
