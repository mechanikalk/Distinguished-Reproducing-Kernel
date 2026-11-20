import Drk.Papers.NoFreeParameters.ReturnReconstruction

open Drk.FPL Drk.FPL.ReturnReconstruction
open Filter Topology

#print axioms parts_sum
#print axioms selfPart_hermitian
#print axioms skewPart_skew
#print axioms selfPart_twoTerm
#print axioms skewPart_twoTerm
#print axioms twoTerm_iff_selfPart
#print axioms generator_recovered
#print axioms generator_unique
#print axioms unitary_parts_commute
#print axioms unitary_parts_quadratic
#print axioms dimension_two_of_reconstructed_return

-- The identity return has no recovered skew response.
example : skewPart (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [skewPart]

private def central3 : Matrix (Fin 3) (Fin 3) ℂ := Complex.I • 1

private theorem central3_skew : central3.conjTranspose = -central3 := by
  simp [central3, Matrix.conjTranspose_smul]

private theorem central3_unitary : central3.conjTranspose * central3 = 1 := by
  dsimp [central3]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_one]
  norm_num [Complex.star_def]

private theorem central3_self : selfPart central3 = 0 := by
  have h := selfPart_twoTerm central3 central3_skew 0 1
  simpa [BackwardReturnSelection.twoTerm] using h

private theorem central3_response : skewPart central3 = central3 := by
  have h := skewPart_twoTerm central3 central3_skew 0 1
  simpa [BackwardReturnSelection.twoTerm] using h

private theorem central3_ne_zero : central3 ≠ 0 := by
  intro h
  have hi := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
  simp [central3] at hi

-- Exact unitary kernel symmetry, a scalar self part, and a nonzero skew part
-- hold in dimension three. They alone do not make the skew part one bracket.
example (z w : Fin 3 → ℂ) :
    KernelJetCarrier.kernel false 4 (central3.mulVec z) (central3.mulVec w) =
      KernelJetCarrier.kernel false 4 z w :=
  KernelSectionTransport.kernel_unitary_invariant false 4 central3 central3_unitary z w

example (u v : Fin 3 → ℂ) :
    skewPart central3 ≠ CommutatorSelection.tangentGenerator u v := by
  intro hcomm
  have hreturn : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), ∀ᶠ w in 𝓝 (0 : Fin 3 → ℂ),
      KernelJetCarrier.kernel false 4 (central3.mulVec z) (central3.mulVec w) =
        KernelJetCarrier.kernel false 4 z w :=
    Eventually.of_forall fun z => Eventually.of_forall fun w =>
      KernelSectionTransport.kernel_unitary_invariant false 4 central3 central3_unitary z w
  have hd := dimension_two_of_reconstructed_return false (m := 1) central3 0 u v
    hreturn (by rw [central3_response]; exact central3_ne_zero)
    (by simpa using central3_self) hcomm
  norm_num at hd
