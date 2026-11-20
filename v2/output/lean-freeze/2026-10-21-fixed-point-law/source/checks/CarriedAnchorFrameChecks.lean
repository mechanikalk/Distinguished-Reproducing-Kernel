import Drk.Papers.NoFreeParameters.CarriedAnchorFrame

noncomputable section
open Drk.FPL.CarriedAnchorFrame Drk.FPL.CommutatorSelection

#print axioms companion_orthogonal
#print axioms companion_normSq
#print axioms frame_det
#print axioms companion_unique
#print axioms frame_unitary
#print axioms pairBlock_trace
#print axioms tangentGenerator_eq_pairBlock
#print axioms pairBlock_square
#print axioms tangentGenerator_square

-- A non-real determinant phase and a non-real first vector are both retained.
private def testDirection : Fin 2 → ℂ := ![3 / 5, (4 / 5) * Complex.I]

private theorem testDirection_unit : ∑ i, Complex.normSq (testDirection i) = 1 := by
  norm_num [testDirection, Fin.sum_univ_two, Complex.normSq_apply]

example : companion Complex.I testDirection = ![-4 / 5, (3 / 5) * Complex.I] := by
  funext i
  fin_cases i <;> apply Complex.ext <;> norm_num [companion, testDirection]

example : (frame Complex.I testDirection).det = Complex.I :=
  frame_det _ testDirection_unit

example :
    tangentGenerator testDirection (companion Complex.I testDirection) *
      tangentGenerator testDirection (companion Complex.I testDirection) = -1 :=
  tangentGenerator_square (by simp) testDirection_unit

-- The determinant calculation retains an arbitrary phase coefficient; it
-- does not silently turn the determinant representative into one.
example : (frame (2 : ℂ) testDirection).det = 2 := frame_det _ testDirection_unit
