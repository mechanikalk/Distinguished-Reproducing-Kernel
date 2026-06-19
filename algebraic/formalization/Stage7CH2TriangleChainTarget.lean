import Mathlib.Data.Complex.Basic

/-!
# Stage 7 CH2 Triangle And Chain Target

This file names the triangle and chain trigonometry targets for the CH2 core.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

inductive CH2TriangleKind where
  | pointTriangle
  | idealTriangle
  | chainTriangle
  | mixedTriangle
deriving DecidableEq, Repr

inductive CH2TriangleInvariant where
  | pairModuli
  | polarSpreads
  | vertexSpreads
  | triplePhase
  | gramDeterminant
  | chainCrossRatio
  | boundaryContactData
deriving DecidableEq, Repr

inductive CH2TriangleLaw where
  | gramConstraint
  | phaseModulusConstraint
  | vertexCofactorFormula
  | cyclicSpreadLaw
  | pythagoras
  | idealChainTest
  | geodesicPositionDiscriminator
  | uniqueChainThroughBoundaryPair
  | chainTriangleIdentities
  | chainTangencyDiscriminator
  | chainCrossRatioLaws
  | intrinsicChainPlaneCrossRatio
  | geodesicChainCovariance
  | mixedProjectiveDescent
deriving DecidableEq, Repr

inductive TriangleUsesInvariant :
    CH2TriangleKind -> CH2TriangleInvariant -> Prop where
  | point_pair : TriangleUsesInvariant .pointTriangle .pairModuli
  | point_phase : TriangleUsesInvariant .pointTriangle .triplePhase
  | point_gram : TriangleUsesInvariant .pointTriangle .gramDeterminant
  | point_vertex_spread : TriangleUsesInvariant .pointTriangle .vertexSpreads
  | ideal_phase : TriangleUsesInvariant .idealTriangle .triplePhase
  | ideal_boundary : TriangleUsesInvariant .idealTriangle .boundaryContactData
  | chain_spread : TriangleUsesInvariant .chainTriangle .polarSpreads
  | chain_phase : TriangleUsesInvariant .chainTriangle .triplePhase
  | chain_gram : TriangleUsesInvariant .chainTriangle .gramDeterminant
  | chain_cross_ratio : TriangleUsesInvariant .chainTriangle .chainCrossRatio
  | mixed_boundary : TriangleUsesInvariant .mixedTriangle .boundaryContactData
  | mixed_phase : TriangleUsesInvariant .mixedTriangle .triplePhase

inductive TriangleHasLaw :
    CH2TriangleKind -> CH2TriangleLaw -> Prop where
  | point_gram_constraint :
      TriangleHasLaw .pointTriangle .gramConstraint
  | point_phase_modulus :
      TriangleHasLaw .pointTriangle .phaseModulusConstraint
  | point_vertex_cofactor :
      TriangleHasLaw .pointTriangle .vertexCofactorFormula
  | point_cyclic_spread :
      TriangleHasLaw .pointTriangle .cyclicSpreadLaw
  | point_pythagoras :
      TriangleHasLaw .pointTriangle .pythagoras
  | ideal_chain_test :
      TriangleHasLaw .idealTriangle .idealChainTest
  | chain_geodesic_position :
      TriangleHasLaw .chainTriangle .geodesicPositionDiscriminator
  | chain_unique_boundary_pair :
      TriangleHasLaw .chainTriangle .uniqueChainThroughBoundaryPair
  | chain_triangle_identities :
      TriangleHasLaw .chainTriangle .chainTriangleIdentities
  | chain_tangency :
      TriangleHasLaw .chainTriangle .chainTangencyDiscriminator
  | chain_cross_ratio_laws :
      TriangleHasLaw .chainTriangle .chainCrossRatioLaws
  | chain_intrinsic_cross_ratio :
      TriangleHasLaw .chainTriangle .intrinsicChainPlaneCrossRatio
  | chain_covariance :
      TriangleHasLaw .chainTriangle .geodesicChainCovariance
  | mixed_projective_descent :
      TriangleHasLaw .mixedTriangle .mixedProjectiveDescent

theorem pointTriangle_uses_triplePhase :
    TriangleUsesInvariant .pointTriangle .triplePhase :=
  TriangleUsesInvariant.point_phase

theorem pointTriangle_uses_vertexSpreads :
    TriangleUsesInvariant .pointTriangle .vertexSpreads :=
  TriangleUsesInvariant.point_vertex_spread

theorem pointTriangle_has_cyclicSpreadLaw :
    TriangleHasLaw .pointTriangle .cyclicSpreadLaw :=
  TriangleHasLaw.point_cyclic_spread

theorem pointTriangle_has_pythagoras :
    TriangleHasLaw .pointTriangle .pythagoras :=
  TriangleHasLaw.point_pythagoras

theorem chainTriangle_uses_polarSpreads :
    TriangleUsesInvariant .chainTriangle .polarSpreads :=
  TriangleUsesInvariant.chain_spread

theorem chainTriangle_uses_chainCrossRatio :
    TriangleUsesInvariant .chainTriangle .chainCrossRatio :=
  TriangleUsesInvariant.chain_cross_ratio

theorem chainTriangle_has_geodesicPositionDiscriminator :
    TriangleHasLaw .chainTriangle .geodesicPositionDiscriminator :=
  TriangleHasLaw.chain_geodesic_position

theorem chainTriangle_has_uniqueChainThroughBoundaryPair :
    TriangleHasLaw .chainTriangle .uniqueChainThroughBoundaryPair :=
  TriangleHasLaw.chain_unique_boundary_pair

theorem chainTriangle_has_chainTriangleIdentities :
    TriangleHasLaw .chainTriangle .chainTriangleIdentities :=
  TriangleHasLaw.chain_triangle_identities

theorem chainTriangle_has_tangencyDiscriminator :
    TriangleHasLaw .chainTriangle .chainTangencyDiscriminator :=
  TriangleHasLaw.chain_tangency

theorem chainTriangle_has_chainCrossRatioLaws :
    TriangleHasLaw .chainTriangle .chainCrossRatioLaws :=
  TriangleHasLaw.chain_cross_ratio_laws

theorem chainTriangle_has_intrinsicChainPlaneCrossRatio :
    TriangleHasLaw .chainTriangle .intrinsicChainPlaneCrossRatio :=
  TriangleHasLaw.chain_intrinsic_cross_ratio

theorem chainTriangle_has_geodesicChainCovariance :
    TriangleHasLaw .chainTriangle .geodesicChainCovariance :=
  TriangleHasLaw.chain_covariance

theorem idealTriangle_uses_boundaryContactData :
    TriangleUsesInvariant .idealTriangle .boundaryContactData :=
  TriangleUsesInvariant.ideal_boundary

theorem idealTriangle_has_chainTest :
    TriangleHasLaw .idealTriangle .idealChainTest :=
  TriangleHasLaw.ideal_chain_test

theorem mixedTriangle_has_projectiveDescent :
    TriangleHasLaw .mixedTriangle .mixedProjectiveDescent :=
  TriangleHasLaw.mixed_projective_descent

end UniversalHermitianClosureGeometryCH2
end Drk
