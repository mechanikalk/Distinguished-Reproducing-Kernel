import Drk.Papers.NoFreeParameters.CompactReproductiveClosure
import Drk.Papers.NoFreeParameters.GeneratedConstructionIdentification
import Drk.Papers.NoFreeParameters.KernelReturnRigidity

open Drk.FPL
open scoped Drk.FPL.ActualStateTopology

-- The evaluated compact construction itself has a nonempty continuing domain.
example (Index : Type*) :
    ∃ D : ((GeneratedConstructionIdentification.construction true Index).proposal
      Filter.atTop).AdmittedDomain, D.ReproductiveBranch :=
  GeneratedConstructionIdentification.reproductive_branch true Index

-- Compact matrix return entails return of BOTH signed kernels by the same R.
-- This does not introduce an opposite-face state or an opposite-face admission clause.
example (R : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ z w, KernelJetCarrier.kernel true 3 (R.mulVec z) (R.mulVec w) =
      KernelJetCarrier.kernel true 3 z w) :
    ∀ compact : Bool, ∀ z w,
      KernelJetCarrier.kernel compact 3 (R.mulVec z) (R.mulVec w) =
        KernelJetCarrier.kernel compact 3 z w := by
  have hR : R.conjTranspose * R = 1 :=
    (KernelReturnRigidity.kernel_return_iff_unitary true 3 (by decide) R).mp h
  intro compact
  exact (KernelReturnRigidity.kernel_return_iff_unitary compact 3 (by decide) R).mpr hR

#print axioms CompactReproductiveClosure.compact_recursive_closure
#print axioms CompactReproductiveClosure.compact_recursive_response
#print axioms CompactReproductiveClosure.compact_recursive_section_return
#print axioms GeneratedConstructionIdentification.reproductive_branch
#print axioms KernelReturnRigidity.kernel_return_iff_unitary
