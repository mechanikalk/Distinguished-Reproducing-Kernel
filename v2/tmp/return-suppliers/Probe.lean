import Drk.Papers.NoFreeParameters.ConjunctiveReturn
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (Q : H →L[ℂ] H)
#synth NormedRing (H →L[ℂ] H)
#synth Algebra ℝ (H →L[ℂ] H)
#synth NormedAlgebra ℝ (H →L[ℂ] H)
#synth NormedRing (Algebra.adjoin ℝ {Q})
#synth NormedAlgebra ℝ (Algebra.adjoin ℝ {Q})
#synth IsTopologicalRing (Algebra.adjoin ℝ {Q})
#check NormedSpace.exp
#check Subalgebra.normedRing
