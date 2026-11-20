import Drk.Papers.NoFreeParameters.CommonPhaseReturn

open Drk.FPL Drk.FPL.KernelJetCarrier Drk.FPL.KernelJetGenerator
open Drk.FPL.CommonPhaseReturn

-- The same coefficients are proved for every first response, also in CH3.
example (c : ℂ) (v : Fin 3 → ℂ) :
    KernelSectionTransport.pullback (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (jet 4 v) =
      c.re • jet 4 v + c.im • generator centralGenerator (jet 4 v) :=
  jet_common_response 4 c v

-- A nontrivial central return preserves the canonical CH3 kernel exactly.
example (z w : Fin 3 → ℂ) :
    kernel false 4 ((centralGenerator (n := Fin 3)).mulVec z)
      ((centralGenerator (n := Fin 3)).mulVec w) = kernel false 4 z w := by
  exact kernel_common_return false 4 Complex.I (by norm_num) z w

-- Its full first-jet quadratic also holds in CH4. These geometric tests do
-- not instantiate a whole-state DRK action or the single-pair bracket hypothesis.
example (v : Fin 4 → ℂ) :
    generator centralGenerator (generator centralGenerator (jet 5 v)) =
      (-1 : ℝ) • jet 5 v := central_jet_quadratic 5 v

#print axioms scalarMatrix_twoTerm
#print axioms jet_common_response
#print axioms scalarMatrix_unitary
#print axioms kernel_common_return
#print axioms central_square
#print axioms central_jet_quadratic
#print axioms central_ch2_is_ad_Z
