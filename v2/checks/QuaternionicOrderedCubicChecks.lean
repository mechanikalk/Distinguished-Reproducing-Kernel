import Drk.Papers.NoFreeParameters.QuaternionicOrderedCubic

/-! A positive ordered extension is tested against the existing quaternionic
boundary action. These are tests of this explicit kernel and its same real
feature metric, not a classification of all reproductive candidates. -/

noncomputable section
open Drk.FPL Quaternion QuaternionicOrderedCubic QuaternionicGeneratorContraction
open scoped RealInnerProductSpace

-- All four compared labels lie strictly inside the unit ball.
example : normSq firstProbe < 1 ∧ normSq secondProbe < 1 ∧
    normSq firstMoved < 1 ∧ normSq secondMoved < 1 := by
  norm_num [firstProbe, secondProbe, firstMoved, secondMoved, Quaternion.normSq_def']

-- The positive extension is literally the original scalar cubic whenever
-- the labels commute, rather than merely having the same diagonal metric.
example : kernel firstProbe secondProbe = (1 + firstProbe * star secondProbe) ^ 3 := by
  apply kernel_on_commuting_slice
  show firstProbe * star secondProbe = star secondProbe * firstProbe
  apply Quaternion.ext <;> norm_num [firstProbe, secondProbe]

-- Positivity is tested on arbitrary quaternionic labels AND coefficients.
example (q v : Fin 7 → ℍ) :
    0 ≤ ∑ i, ∑ j, inner ℝ (v i) (kernel (q i) (q j) * v j) :=
  finite_gram_nonnegative q v

-- The standard right action preserves the full boundary bracket by its
-- corresponding vertical action, as well as the real horizontal metric.
example (x y : QuaternionicBoundaryObstruction.Horizontal 1) :
    let h : normSq iUnit = 1 := by norm_num [iUnit, Quaternion.normSq_def']
    QuaternionicBoundaryObstruction.horizontalGram
      (QuaternionicBoundaryObstruction.horizontalAction 1 iUnit h x)
      (QuaternionicBoundaryObstruction.horizontalAction 1 iUnit h y) =
        QuaternionicBoundaryObstruction.horizontalGram x y ∧
    QuaternionicBoundaryObstruction.bracket
      (QuaternionicBoundaryObstruction.horizontalAction 1 iUnit h x)
      (QuaternionicBoundaryObstruction.horizontalAction 1 iUnit h y) =
        QuaternionicBoundaryObstruction.verticalAction iUnit h
          (QuaternionicBoundaryObstruction.bracket x y) := by
  dsimp
  exact ⟨QuaternionicBoundaryObstruction.horizontalAction_preserves_gram _ _ _ _,
    QuaternionicBoundaryObstruction.bracket_equivariant _ _ _ _⟩

-- Dividing by the same two diagonal contractions exhibits the distinct
-- normalized evaluation-projection coefficients explicitly.
example :
    normSq (kernel firstProbe secondProbe) / (125 / 64 : ℝ) ^ 2 = 4913 / 15625 ∧
    normSq (kernel firstMoved secondMoved) / (125 / 64 : ℝ) ^ 2 = 8177 / 15625 := by
  rw [probe_readings.1, probe_readings.2.1]
  norm_num

-- Even separate, arbitrary invertible real value-side maps at the two probes
-- cannot repair the mismatch. All nonzero quaternionic scalar weights are special cases.
example (U : Carrier ≃ₗᵢ[ℝ] Carrier) (A B : ℍ ≃ₗ[ℝ] ℍ)
    (hA : ∀ v, evaluation firstMoved (U v) = A (evaluation firstProbe v))
    (hB : ∀ v, evaluation secondMoved (U v) = B (evaluation secondProbe v)) : False := by
  apply no_real_isometric_two_fiber_transport U
  · intro v
    rw [hA]
    exact ⟨fun h => by rw [h, map_zero], fun h => A.injective (by simpa using h)⟩
  · intro v
    rw [hB]
    exact ⟨fun h => by rw [h, map_zero], fun h => B.injective (by simpa using h)⟩

#print axioms evaluation_adjoint
#print axioms evaluation_contraction
#print axioms finite_gram_nonnegative
#print axioms kernel_on_commuting_slice
#print axioms energy_triple
#print axioms probe_transport
#print axioms probe_readings
#print axioms no_real_isometric_two_fiber_transport
