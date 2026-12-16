import Drk.Papers.NoFreeParameters.SelectedKernelEquivalence

open Drk.FPL Drk.FPL.SelectedKernelEquivalence
open GlobalReturnSuccessor KernelJetCarrier

#print axioms equivalent_refl
#print axioms equivalent_symm
#print axioms equivalent_trans
#print axioms pullback_intertwines
#print axioms equivalent_with_sections
#print axioms sharedReturn_equivalent
#print axioms canonicalReturn_formula
#print axioms canonicalKernel_ne_zero
#print axioms sharedReturn_normal_form
#print axioms selected_admitted_normal_form
#print axioms signed_kernel_ne
#print axioms no_unitary_opposite_signs

-- A non-real phase and a different anchor reduce to the same full return;
-- the section law must use the same witness and hold on every section.
example (compact : Bool) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U.conjTranspose * U = 1 ∧
      (∀ z w : Vec, kernel compact 3 (U.mulVec z) (U.mulVec w) = kernel compact 3 z w) ∧
      canonicalReturn = U * sharedReturn Complex.I ![0, 1] * U.conjTranspose ∧
      ∀ f : Section,
        KernelSectionTransport.pullback canonicalReturn (KernelSectionTransport.pullback U f) =
          KernelSectionTransport.pullback U
            (KernelSectionTransport.pullback (sharedReturn Complex.I ![0, 1]) f) := by
  apply equivalent_with_sections
  exact sharedReturn_normal_form compact (by norm_num)
    (by norm_num [Fin.sum_univ_two])

-- The canonical representative is a nonstationary return, not the identity.
example : canonicalReturn ≠ 1 := by
  rw [canonicalReturn_formula]
  intro h
  have hc := congrArg (fun Q : Matrix (Fin 2) (Fin 2) ℂ => Q 0 1) h
  norm_num at hc
