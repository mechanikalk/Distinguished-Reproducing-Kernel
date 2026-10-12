import Drk.Papers.NoFreeParameters.OctonionicScalarJetTransport
import Drk.Papers.NoFreeParameters.OctonionicCubicEndpoint

open Drk.FPL.OctonionicBoundaryObstruction Drk.FPL.OctonionicScalarJetTransport

example (b : Bool) (z : Vertical) (x : Horizontal) :
    scalarJet (verticalSymmetry b z) (horizontalSymmetry b x) = scalarJet z x :=
  scalarJet_transport b z x

example (b : Bool) (x : Horizontal) :
    beta (1, 0) (horizontalSymmetry b x) = 0 ↔ beta (1, 0) x = 0 :=
  vector_nullspace_fixed b x

example {z : Vertical} (hz : z ≠ 0) :
    ∃ x : Horizontal, scalarJet z x ≠ 0 := scalarJet_nonzero hz

example {z : Vertical} (hz : z ≠ 0) :
    ∃ b : Bool, horizontalSymmetry b (1, 0) = (1, 0) ∧
      beta (1, 0) (horizontalSymmetry b (0, z)) ∉
        Submodule.span ℝ {beta (1, 0) (0, z)} := nonzero_radial_bracket_line_moves hz

example : ¬ (∀ x : Horizontal,
    scalarJet (Pi.single (0 : Fin 7) 1) (horizontalSymmetry true x) = 0 ↔
      scalarJet (Pi.single (0 : Fin 7) 1) x = 0) := scalar_nullspace_not_fixed

-- Nonconstancy is calculated on the existing literal kernel at an interior
-- marker. No separately postulated primitive response is used below.
private theorem cubic_nonconstant :
    ∃ x y, Drk.FPL.OctonionicCubicEndpoint.kernel x y ≠
      Drk.FPL.OctonionicCubicEndpoint.kernel 0 0 := by
  let p := Drk.FPL.OctonionicCubicEndpoint.marker (0 : Fin 8) (1 / 2)
  refine ⟨p, p, ?_⟩
  dsimp [p]
  rw [Drk.FPL.OctonionicCubicEndpoint.axis_diagonal _ _ (by norm_num),
    Drk.FPL.OctonionicCubicEndpoint.kernel_zero_left]
  intro heq
  have hreal := congrArg Prod.fst heq
  norm_num [Drk.FPL.OctonionicCubicEndpoint.one] at hreal

example (z : Vertical)
    (hreturn : ∀ x y,
      Drk.FPL.OctonionicCubicEndpoint.kernel (rightGenerator z x) (rightGenerator z y) =
        Drk.FPL.OctonionicCubicEndpoint.kernel x y) :
    primitiveContraction z ≠ 0 :=
  contraction_nonzero_of_kernel_return z _ cubic_nonconstant hreturn

-- The existing obstruction now consumes exact return and line invariance,
-- rather than a separate nonzero primitive premise. Invariance is still an
-- explicit, stronger requirement than covariance.
example {Y : Type*} (z : Vertical) (K : Horizontal → Horizontal → Y)
    (hK : ∃ x y, K x y ≠ K 0 0)
    (hreturn : ∀ x y, K (rightGenerator z x) (rightGenerator z y) = K x y)
    (hline : ∀ b : Bool, verticalSymmetry b (primitiveContraction z) ∈
      Submodule.span ℝ {primitiveContraction z}) : False := by
  exact no_invariant_line
    (Drk.FPL.BoundaryInvariantLine.hasInvariantLine_iff.mpr
      ⟨primitiveContraction z, contraction_nonzero_of_kernel_return z K hK hreturn,
        hline⟩)

-- A nonzero constant kernel alone cannot replace the nonconstancy witness.
example :
    (∀ x y : Horizontal,
      (fun _ _ : Horizontal => (1 : ℝ)) (rightGenerator 0 x) (rightGenerator 0 y) = 1) ∧
    primitiveContraction 0 = 0 := by
  simp [primitiveContraction_eq]

-- The stronger obstruction already applies on strictly interior source
-- labels, without nonzero-response or invariant-line hypotheses.
example (z : Vertical) :
    ¬ (∀ p q : Horizontal,
      Drk.FPL.OctonionicCubicEndpoint.normSq p < 1 →
      Drk.FPL.OctonionicCubicEndpoint.normSq q < 1 →
      Drk.FPL.OctonionicCubicEndpoint.kernel (rightGenerator z p) (rightGenerator z q) =
        Drk.FPL.OctonionicCubicEndpoint.kernel p q) :=
  no_exact_right_generator_return z

-- A global exact return would restrict to those same interior probes.
example (z : Vertical)
    (hreturn : ∀ p q : Horizontal,
      Drk.FPL.OctonionicCubicEndpoint.kernel (rightGenerator z p) (rightGenerator z q) =
        Drk.FPL.OctonionicCubicEndpoint.kernel p q) : False :=
  no_exact_right_generator_return z (fun p q _ _ => hreturn p q)

#print axioms no_exact_right_generator_return
#print axioms beta_radial
#print axioms scalarJet_formula
#print axioms scalarJet_transport
#print axioms scalarJet_nullspace_transport
#print axioms vector_nullspace_fixed
#print axioms scalarJet_nonzero
#print axioms nonzero_radial_bracket_line_moves
#print axioms scalar_nullspace_not_fixed
#print axioms primitiveContraction_eq
#print axioms contraction_nonzero_of_kernel_return
