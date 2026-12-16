import Drk.Papers.NoFreeParameters.CompactDualLieAlgebra

open Drk.FPL CompactDualLieAlgebra CH2LieCommutators

#print axioms CompactDualLieAlgebra.X_conjTranspose
#print axioms CompactDualLieAlgebra.Xc_trace
#print axioms CompactDualLieAlgebra.Xc_skew
#print axioms CompactDualLieAlgebra.Xc_isSu3
#print axioms CompactDualLieAlgebra.Xc_inverse
#print axioms CompactDualLieAlgebra.inverse_isSu21
#print axioms CompactDualLieAlgebra.H_trace
#print axioms CompactDualLieAlgebra.H_skew
#print axioms CompactDualLieAlgebra.H_isSu21
#print axioms CompactDualLieAlgebra.H_shared
#print axioms CompactDualLieAlgebra.tangent_commutator_sign
#print axioms CompactDualLieAlgebra.tangent_commutator
#print axioms CompactDualLieAlgebra.stabilizer_tangent_commutator
#print axioms CompactDualLieAlgebra.stabilizer_commutator
#print axioms CompactDualLieAlgebra.compact_sum_isSu3
#print axioms CompactDualLieAlgebra.compact_decomposition

-- Recovering a compact tangent matrix's noncompact partner needs no extra data.
example (u : Tangent) : IsSu3 (Xc u) ∧ (-Complex.I : ℂ) • Xc u = X u :=
  ⟨Xc_isSu3 u, Xc_inverse u⟩

-- The complete compact equation-defined algebra is exhausted by the shared
-- stabilizer and i times the existing noncompact tangent matrices.
example (M : Mat) : IsSu3 M ↔
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.conjTranspose = -A ∧ ∃ u : Tangent, M = H A + Xc u := by
  constructor
  · exact compact_decomposition M
  · rintro ⟨A, hA, u, rfl⟩
    exact compact_sum_isSu3 A hA u
