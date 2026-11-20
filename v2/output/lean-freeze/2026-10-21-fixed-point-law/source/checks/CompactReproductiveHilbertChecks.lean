import Drk.Papers.NoFreeParameters.CompactReproductiveHilbert

noncomputable section
open Drk.FPL CompactReproductiveHilbert GlobalReturnSuccessor
open KernelJetCarrier IntrinsicPhaseSuccessor
open scoped InnerProductSpace

-- The literal compact kernel is reproduced, including the off-axis value 1.
example : inner ℂ (carrierFeature (coherentSection ![1, 0]))
    (carrierFeature (coherentSection ![0, 1])) = 1 := by
  rw [carrier_kernel_gram]
  norm_num [kernel, overlap, Fin.sum_univ_two]

-- The map is onto the full ten-dimensional Hilbert carrier; no density or
-- surjectivity premise is used to promote a proper isometry to a unitary.
example (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1) :
    Function.Surjective (hilbertReturn U hU) :=
  (hilbertReturn U hU).surjective

-- Exact metric preservation applies to any polynomial in all ten
-- coefficients, not just coherent vectors or their first spatial jets.
example (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (v : EuclideanSpace ℂ (Fin 10)) : ‖hilbertReturn U hU v‖ = ‖v‖ :=
  (hilbertReturn U hU).norm_map v

-- The kernel feature vectors transform by the actual spatial label map.
example (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.conjTranspose * U = 1)
    (w : Fin 2 → ℂ) :
    hilbertReturn U hU (carrierFeature (coherentSection w)) =
      carrierFeature (coherentSection (U.mulVec w)) := by
  rw [hilbertReturn_sectionTransport]
  apply congrArg carrierFeature
  apply Subtype.ext
  exact KernelSectionTransport.pullback_section true 3 U w

-- The same-state successor preserves every indexed content pairing.
example {Index : Type*} (s : State true Index)
    (hs : GluedAdmitted true Index s) (i j : Index) :
    inner ℂ (carrierFeature ((gluedStep true Index s).content i))
      (carrierFeature ((gluedStep true Index s).content j)) =
      inner ℂ (carrierFeature (s.content i)) (carrierFeature (s.content j)) :=
  successor_content_inner s hs.2 i j

#print axioms carrier_reproducing
#print axioms carrier_kernel_gram
#print axioms synthesis_transport
#print axioms coefficientTransport_kernel
#print axioms coefficient_inner_preserved
#print axioms sectionTransport_inner
#print axioms hilbertReturn
#print axioms hilbertReturn_sectionTransport
#print axioms successor_content_unitary
#print axioms successor_content_inner
