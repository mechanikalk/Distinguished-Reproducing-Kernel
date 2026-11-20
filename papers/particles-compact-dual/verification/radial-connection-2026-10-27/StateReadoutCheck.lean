import Particles

noncomputable section
set_option autoImplicit false
namespace ParticleConnectionAudit
open Particles.UnitaryTools
open Drk.FPL.KernelJetCarrier
open HilbertPolya.NativeRadialSymbol HilbertPolya.CompactCubicCoherentSymbols

/-- The original radius is invariant under every shared unitary frame move. -/
theorem shared_radial_coordinate (B : U (Fin 2)) (z : Fin 2 → ℂ) :
    radialCoordinate (B.val.mulVec z) = radialCoordinate z := by
  have h := Drk.FPL.KernelSectionTransport.unitary_normSq B.val B.property.1 z
  have hr : Complex.normSq ((B.val.mulVec z) 0) + Complex.normSq ((B.val.mulVec z) 1) =
      Complex.normSq (z 0) + Complex.normSq (z 1) := by
    simpa only [Fin.sum_univ_two] using h
  simp only [radialCoordinate, radiusSquared, hr]

/-- The actual projection symbols, not a separately assigned trivial action. -/
theorem shared_projection_symbol (B : U (Fin 2)) (j : Fin 4) (z : Fin 2 → ℂ) :
    symbol (degreeProjection j) (B.val.mulVec z) = symbol (degreeProjection j) z := by
  rw [projection_symbol, projection_symbol, shared_radial_coordinate]

/-- In particular each actual radial eigencolumn defines an invariant observable. -/
theorem shared_radial_eigenchannel (B : U (Fin 2)) (k : Fin 4) (z : Fin 2 → ℂ) :
    (∑ j : Fin 4, radialEigenvectors j k * symbol (degreeProjection j) (B.val.mulVec z)) =
      ∑ j : Fin 4, radialEigenvectors j k * symbol (degreeProjection j) z := by
  simp only [shared_projection_symbol]

#print axioms shared_radial_coordinate
#print axioms shared_projection_symbol
#print axioms shared_radial_eigenchannel
#print axioms HilbertPolya.ReturnMatchingReadout.specification_for_any_content
#print axioms Particles.ModeOrbit.act_chart
#print axioms Particles.ModeOrbit.successor_unique
#print axioms Particles.DepthLaw.zero_depth_not_massless
end ParticleConnectionAudit
