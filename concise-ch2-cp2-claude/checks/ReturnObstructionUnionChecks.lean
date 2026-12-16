import Drk.Papers.NoFreeParameters.ReturnObstructionUnion

open Drk.FPL.ReturnObstructionUnion

-- These statements concern an arbitrary finite matrix return; none requires
-- a scalar Hermitian part, a displacement pair, or a two-term return formula.
#print axioms adjoint_eq_parts
#print axioms unitary_iff_parts
#print axioms kernel_defect_iff_parts_failure
#print axioms local_kernel_defect_iff_parts_failure

-- This separate selection endpoint asks only for scalar H² and an identified
-- S=bQ. It does not request scalar H or a finite two-term form of R.
#print axioms dimension_two_of_local_return_and_selfPart_square
