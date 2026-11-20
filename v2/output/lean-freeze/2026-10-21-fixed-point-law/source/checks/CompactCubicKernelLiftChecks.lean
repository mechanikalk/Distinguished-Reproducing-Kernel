import Drk.Papers.NoFreeParameters.CompactCubicKernelLift

noncomputable section
open Drk.FPL CompactCubicSections CompactCubicTransport CompactCubicKernelLift
open ActualPhaseCharacter
open QuaternionicPhaseEmbedding (iCircle)

-- Identity label transport gives identity on every cubic section.
example : lift (Equiv.refl Vec) (fun _ _ => rfl) = LinearEquiv.refl ℂ sectionSpace := by
  ext f z
  rfl

-- The actual label action and its inverse are calculated without a supplied
-- finite-dimensional representation.
example (z : Vec) : quarterLabels z = ![z 0, Complex.I * z 1] ∧
    quarterLabels.symm z = ![z 0, -Complex.I * z 1] := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [quarterLabels, axisEmbedding, QuaternionicPhaseEmbedding.iCircle,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply]

-- Arbitrary finite expansions keep their coefficients under the same actual
-- quarter label action. This is an identity of actual sections, not just labels.
example (c : Vec →₀ ℂ) :
    quarterInput (Finsupp.linearCombination ℂ kernelVector c) =
      Finsupp.linearCombination ℂ (fun w => kernelVector (quarterLabels w)) c := by
  rw [← lift_quarterLabels]
  exact lift_finite_expansion quarterLabels quarterLabels_preservesKernel c

-- Inverse transport returns every actual kernel section to itself.
example (e : Vec ≃ Vec) (hK : PreservesKernel e) (w : Vec) :
    lift e.symm (preservesKernel_inverse e hK) (kernelVector (e w)) = kernelVector w := by
  rw [lift_section, e.symm_apply_apply]

-- Ten calculated interior labels suffice to identify the entire transport.
example (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (hprobe : ∀ i, e (probe i) = quarterLabels (probe i)) : lift e hK = quarterInput := by
  exact (lift_eq_of_probe_labels e quarterLabels hK quarterLabels_preservesKernel hprobe).trans
    lift_quarterLabels

-- Matrix syntax is only used to identify the quarter action. The proposed
-- inverting map e need not be supplied as a matrix or as a linear carrier lift.
example (e : Vec ≃ Vec) (hK : PreservesKernel e)
    (hrel : ∀ z, e ((axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).mulVec (e.symm z)) =
      (axisEmbedding iCircle : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose.mulVec z) : False := by
  exact no_kernel_label_inverter e hK hrel

private def swapLabels : Vec ≃ Vec where
  toFun z := ![z 1, z 0]
  invFun z := ![z 1, z 0]
  left_inv z := by ext i; fin_cases i <;> rfl
  right_inv z := by ext i; fin_cases i <;> rfl

-- Swapping the two coordinates is a genuine exact kernel automorphism.
example : PreservesKernel swapLabels := by
  intro z w
  simp [swapLabels, KernelJetCarrier.kernel, KernelJetCarrier.overlap,
    Fin.sum_univ_two, add_comm]

-- Its explicitly calculated conjugation fails for the actual quarter axis.
-- The obstruction is not being attributed to absence of all kernel symmetries.
example : swapLabels (quarterLabels (swapLabels.symm ![1, 0])) ≠
    quarterLabels.symm ![1, 0] := by
  intro h
  have h0 := congrFun h 0
  norm_num [swapLabels, quarterLabels, axisEmbedding, QuaternionicPhaseEmbedding.iCircle,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h0
  have hi := congrArg Complex.im h0
  norm_num at hi

#print axioms preservesKernel_inverse
#print axioms pullback_section
#print axioms lift_apply
#print axioms lift_section
#print axioms lift_finite_expansion
#print axioms linearMap_eq_of_probe_sections
#print axioms lift_eq_of_probe_labels
#print axioms lift_inverse
#print axioms lift_inversion_relation
#print axioms quarterLabels_preservesKernel
#print axioms lift_quarterLabels
#print axioms lift_eq_quarter_of_label_action
#print axioms no_kernel_label_inverter
#print axioms no_kernel_inversion_of_quarter_probes
