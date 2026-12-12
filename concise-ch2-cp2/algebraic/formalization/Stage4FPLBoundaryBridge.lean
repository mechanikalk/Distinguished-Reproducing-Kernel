import Drk.Papers.NoFreeParameters.EulerCancellation
import Drk.Papers.NoFreeParameters.Ladder
import Drk.Papers.GeneralizedForces

/-!
# Stage 4 FPL Boundary Bridge

This file checks the FPL-side names used by the algebraic `CH2` project.  It
does not yet import the raw Hermitian representative calculus.  Instead it
records the exact bridge objects that the Hermitian boundary/contact spread
must eventually instantiate inside the FPL tree.
-/

namespace Drk
namespace UniversalHermitianClosureGeometryCH2

universe u v w

/-- FPL-side boundary/contact residue data attached to a Hermitian boundary
spread.

The Hermitian calculus supplies the null representatives, incidence,
cross-ratio, and triple-product phase.  The FPL/BSO layer supplies the standard
contact-volume normalization and scalar/non-radial residue predicates. -/
structure BoundaryContactSpreadFPLBridge (P : ReproductionProblem.{u}) where
  contactResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  contactResidue_isStandard : contactResidue.HasStandardContactVolume
  standardContactVolume :
    BoundaryScalarObstruction.StandardContactVolumeData P
  standardContactVolume_eq :
    contactResidue.storedStandardContactVolumeData = standardContactVolume
  coefficient_ne_zero : contactResidue.contactVolume.coefficient ≠ 0

namespace BoundaryContactSpreadFPLBridge

variable {P : ReproductionProblem.{u}}

/-- Build the FPL bridge from any BSO contact residue. -/
def fromResidue
    (R : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P) :
    BoundaryContactSpreadFPLBridge.{u, v} P where
  contactResidue := R
  contactResidue_isStandard := R.hasStandardContactVolume
  standardContactVolume := R.storedStandardContactVolumeData
  standardContactVolume_eq := rfl
  coefficient_ne_zero := R.contactVolume_coefficient_ne_zero

/-- The bridge exposes the nonzero standard contact-volume total. -/
theorem standardContactVolume_totalVolume_ne_zero
    (B : BoundaryContactSpreadFPLBridge.{u, v} P) :
    B.standardContactVolume.totalVolume ≠ 0 := by
  rw [← B.standardContactVolume_eq]
  exact B.contactResidue.storedStandardContactVolumeData_totalVolume_ne_zero

/-- Scalar-only FPL obstruction forces the bridge residue to be scalar. -/
theorem residue_isScalar_of_scalarOnly
    (B : BoundaryContactSpreadFPLBridge.{u, v} P)
    (h : NoFreeParameters.ScalarOnlyObstruction.{u, v} P) :
    B.contactResidue.IsScalar :=
  NoFreeParameters.ScalarOnlyObstruction.boundaryResidue_scalar h
    B.contactResidue

/-- Scalar-only FPL obstruction rules out non-radial boundary/contact data in
the bridged residue. -/
theorem noNonRadialResidue_of_scalarOnly
    (B : BoundaryContactSpreadFPLBridge.{u, v} P)
    (h : NoFreeParameters.ScalarOnlyObstruction.{u, v} P) :
    ¬ B.contactResidue.HasNonRadialWitness :=
  NoFreeParameters.ScalarOnlyObstruction.noNonRadialBoundaryResidue h
    B.contactResidue

end BoundaryContactSpreadFPLBridge

/-- A checked interface for the missing boundary chart from projectivized null
Hermitian geometry into the FPL boundary scalar-obstruction carrier.

The algebraic calculus owns the null boundary, incidence, cross-ratio, and
triple-product phase readouts.  The FPL/BSO layer owns the boundary angular
carrier and its contact residue.  This structure is the theorem-facing place
where a concrete Heisenberg/CR chart, or later a finite Hermitian boundary
chart, must prove that those readouts land in the stored BSO angular factor. -/
structure BoundaryChartToFPL (P : ReproductionProblem.{u}) where
  projectivizedNullBoundary : Type u
  contactResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  bridge : BoundaryContactSpreadFPLBridge.{u, v} P
  bridge_contactResidue : bridge.contactResidue = contactResidue
  chart :
    projectivizedNullBoundary -> contactResidue.angularData.point
  boundaryCrossRatio : projectivizedNullBoundary ->
    projectivizedNullBoundary ->
      projectivizedNullBoundary ->
        projectivizedNullBoundary -> Complex
  boundaryTripleProduct : projectivizedNullBoundary ->
    projectivizedNullBoundary -> projectivizedNullBoundary -> Complex
  angularFactorFromCrossRatio :
    projectivizedNullBoundary -> projectivizedNullBoundary -> Prop
  angularFactorFromTriple :
    projectivizedNullBoundary -> projectivizedNullBoundary ->
      projectivizedNullBoundary -> Prop
  crossRatio_angularFactor_compatible :
    ∀ ξ η : projectivizedNullBoundary,
      angularFactorFromCrossRatio ξ η ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart η)
  triple_angularFactor_compatible :
    ∀ ξ η ζ : projectivizedNullBoundary,
      angularFactorFromTriple ξ η ζ ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart ζ)
  chart_hits_standard_contact_volume :
    bridge.standardContactVolume.boundaryCarrier =
      contactResidue.storedStandardContactVolumeData.boundaryCarrier

namespace BoundaryChartToFPL

variable {P : ReproductionProblem.{u}} (C : BoundaryChartToFPL.{u, v} P)

/-- The charted boundary bridge exposes the underlying FPL contact residue. -/
def toBridge : BoundaryContactSpreadFPLBridge.{u, v} P :=
  C.bridge

/-- The charted boundary bridge carries standard contact-volume data. -/
theorem bridge_has_standard_contact_volume :
    C.bridge.contactResidue.HasStandardContactVolume :=
  C.bridge.contactResidue_isStandard

/-- The charted boundary bridge carries nonzero total contact volume. -/
theorem standardContactVolume_totalVolume_ne_zero :
    C.bridge.standardContactVolume.totalVolume ≠ 0 :=
  C.bridge.standardContactVolume_totalVolume_ne_zero

/-- The charted boundary bridge carries a nonzero leading contact-volume
coefficient. -/
theorem contactVolume_coefficient_ne_zero :
    C.bridge.contactResidue.contactVolume.coefficient ≠ 0 :=
  C.bridge.coefficient_ne_zero

/-- Scalar-only FPL obstruction makes the charted residue scalar. -/
theorem residue_isScalar_of_scalarOnly
    (h : NoFreeParameters.ScalarOnlyObstruction.{u, v} P) :
    C.bridge.contactResidue.IsScalar :=
  C.bridge.residue_isScalar_of_scalarOnly h

/-- Scalar-only FPL obstruction rules out non-radial angular data for the
charted residue. -/
theorem noNonRadialResidue_of_scalarOnly
    (h : NoFreeParameters.ScalarOnlyObstruction.{u, v} P) :
    ¬ C.bridge.contactResidue.HasNonRadialWitness :=
  C.bridge.noNonRadialResidue_of_scalarOnly h

end BoundaryChartToFPL

/-- Provenance package connecting the algebraic `CH2` calculus to the selected
FPL theorem ladder.

This does not fill the analytic Heisenberg chart or selected-kernel phase
split.  It records that the source data are anchored in the FPL-selected
canonical `CH2` normalization, boundary Bergman model, standard contact
residue, and global Bergman power-law package. -/
structure FPLSelectedCH2BranchProvenance
    (P : ReproductionProblem.{w}) where
  selection : NoFreeParameters.SelectionFromLadderData.{u, v, w} P
  canonical : NoFreeParameters.CanonicalCH2NormalizationData.{u, v} P
  canonical_eq_selection : canonical = selection.canonical
  hyperbolicData : NoFreeParameters.HyperbolicBergmanClassData.{u, v} P
  hyperbolicData_eq_selection : hyperbolicData = selection.hyperbolicData
  boundaryModel :
    BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.{u, v} P
  boundaryModel_eq_selection :
    boundaryModel = selection.hyperbolicData.boundaryPowerLawModel
  globalPowerLaw : GlobalBergmanRigidity.GlobalBergmanPowerLaw P
  globalPowerLaw_eq_selection :
    globalPowerLaw =
      selection.canonical.globalIdentification.curvature.globalPowerLaw

namespace FPLSelectedCH2BranchProvenance

variable {P : ReproductionProblem.{w}}

/-- Build selected-branch provenance directly from FPL ladder output. -/
def ofSelection
    (D : NoFreeParameters.SelectionFromLadderData.{u, v, w} P) :
    FPLSelectedCH2BranchProvenance.{u, v, w} P where
  selection := D
  canonical := D.canonical
  canonical_eq_selection := rfl
  hyperbolicData := D.hyperbolicData
  hyperbolicData_eq_selection := rfl
  boundaryModel := D.hyperbolicData.boundaryPowerLawModel
  boundaryModel_eq_selection := rfl
  globalPowerLaw := D.canonical.globalIdentification.curvature.globalPowerLaw
  globalPowerLaw_eq_selection := rfl

variable (S : FPLSelectedCH2BranchProvenance.{u, v, w} P)

/-- The selected FPL branch has canonical real dimension four. -/
theorem canonical_realDimension_eq_four :
    S.canonical.realDimension = 4 :=
  NoFreeParameters.CanonicalCH2NormalizationData.realDimension_eq_four
    S.canonical

/-- The selected FPL branch has canonical complex dimension two. -/
theorem canonical_complexDimension_eq_two :
    S.canonical.globalIdentification.curvature.complexDimension = 2 :=
  S.canonical.globalIdentification.curvature.complexDimension_eq_two

/-- The selected FPL branch exposes its boundary contact residue. -/
def standardContactResidue :
    BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P :=
  S.boundaryModel.standardContactResidue

/-- The selected FPL branch exposes standard contact volume for its boundary
contact residue. -/
theorem standardContactResidue_hasStandardContactVolume :
    S.standardContactResidue.HasStandardContactVolume :=
  BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.contactResidue_standard
    S.boundaryModel

/-- The selected FPL branch exposes nonzero total standard contact volume. -/
theorem standardContactResidue_totalVolume_ne_zero :
    S.standardContactResidue.storedStandardContactVolumeData.totalVolume ≠ 0 :=
  BoundaryScalarObstruction.BoundaryContactResidue.storedStandardContactVolumeData_totalVolume_ne_zero
    S.standardContactResidue

/-- The selected FPL branch exposes a nonzero leading contact-volume
coefficient. -/
theorem standardContactResidue_coefficient_ne_zero :
    S.standardContactResidue.contactVolume.coefficient ≠ 0 :=
  BoundaryScalarObstruction.BoundaryContactResidue.contactVolume_coefficient_ne_zero
    S.standardContactResidue

/-- In the same universe as the algebraic calculus, the selected FPL branch
directly supplies the boundary/contact spread bridge. -/
def toBoundaryContactSpreadFPLBridge
    {Q : ReproductionProblem.{u}}
    (S : FPLSelectedCH2BranchProvenance.{u, v, u} Q) :
    BoundaryContactSpreadFPLBridge.{u, v} Q where
  contactResidue := S.standardContactResidue
  contactResidue_isStandard :=
    S.standardContactResidue_hasStandardContactVolume
  standardContactVolume :=
    S.standardContactResidue.storedStandardContactVolumeData
  standardContactVolume_eq := rfl
  coefficient_ne_zero :=
    S.standardContactResidue_coefficient_ne_zero

/-- The selected-branch boundary bridge uses the selected standard contact
residue. -/
theorem boundaryContactSpreadBridge_contactResidue_eq
    {Q : ReproductionProblem.{u}}
    (S : FPLSelectedCH2BranchProvenance.{u, v, u} Q) :
    S.toBoundaryContactSpreadFPLBridge.contactResidue =
      S.standardContactResidue :=
  rfl

/-- The selected-branch boundary bridge uses the stored standard
contact-volume data of the selected contact residue. -/
theorem boundaryContactSpreadBridge_standardContactVolume_eq
    {Q : ReproductionProblem.{u}}
    (S : FPLSelectedCH2BranchProvenance.{u, v, u} Q) :
    S.toBoundaryContactSpreadFPLBridge.standardContactVolume =
      S.standardContactResidue.storedStandardContactVolumeData :=
  rfl

/-- The selected-branch boundary bridge exposes nonzero total standard contact
volume. -/
theorem boundaryContactSpreadBridge_totalVolume_ne_zero
    {Q : ReproductionProblem.{u}}
    (S : FPLSelectedCH2BranchProvenance.{u, v, u} Q) :
    S.toBoundaryContactSpreadFPLBridge.standardContactVolume.totalVolume ≠ 0 :=
  S.toBoundaryContactSpreadFPLBridge.standardContactVolume_totalVolume_ne_zero

/-- The selected-branch boundary bridge exposes a nonzero leading
contact-volume coefficient. -/
theorem boundaryContactSpreadBridge_coefficient_ne_zero
    {Q : ReproductionProblem.{u}}
    (S : FPLSelectedCH2BranchProvenance.{u, v, u} Q) :
    S.toBoundaryContactSpreadFPLBridge.contactResidue.contactVolume.coefficient ≠ 0 :=
  S.toBoundaryContactSpreadFPLBridge.coefficient_ne_zero

/-- The selected FPL branch exposes the nonzero exponent of the
boundary-selected Bergman power-law kernel. -/
theorem boundaryPowerLaw_exponent_ne_zero :
    S.boundaryModel.powerLaw.exponent ≠ 0 :=
  BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.exponent_ne_zero
    S.boundaryModel

/-- The selected FPL branch exposes equality between the reproduction kernel
and the boundary-selected Bergman power-law kernel. -/
theorem boundaryPowerLaw_kernel_eq :
    P.Kernel = S.boundaryModel.powerLaw.modelKernel :=
  BoundaryScalarObstruction.BoundaryBergmanPowerLawModel.kernel_eq_powerLaw
    S.boundaryModel

/-- The selected FPL branch exposes the global Bergman power-law kernel. -/
theorem globalPowerLaw_kernel_eq :
    P.Kernel =
      (FPLSelectedCH2BranchProvenance.globalPowerLaw S).powerLaw.modelKernel :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_eq_powerLaw
    (FPLSelectedCH2BranchProvenance.globalPowerLaw S)

/-- The selected boundary power-law model kernel agrees with the selected
global Bergman power-law model kernel. -/
theorem boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel :
    S.boundaryModel.powerLaw.modelKernel =
      (FPLSelectedCH2BranchProvenance.globalPowerLaw S).powerLaw.modelKernel := by
  calc
    S.boundaryModel.powerLaw.modelKernel = P.Kernel :=
      (FPLSelectedCH2BranchProvenance.boundaryPowerLaw_kernel_eq S).symm
    _ = (FPLSelectedCH2BranchProvenance.globalPowerLaw S).powerLaw.modelKernel :=
      FPLSelectedCH2BranchProvenance.globalPowerLaw_kernel_eq S

/-- The selected FPL branch exposes Hermitian symmetry of the selected global
Bergman power-law kernel. -/
theorem globalPowerLaw_kernel_hermitian
    (S : FPLSelectedCH2BranchProvenance.{u, v, w} P)
    (z q : P.Point) :
    P.Kernel q z = star (P.Kernel z q) :=
  GlobalBergmanRigidity.GlobalBergmanPowerLaw.kernel_hermitian
    (FPLSelectedCH2BranchProvenance.globalPowerLaw S) z q

/-- The selected boundary power-law model kernel inherits Hermitian symmetry
from the selected global Bergman power-law model. -/
theorem boundaryPowerLaw_modelKernel_hermitian
    (S : FPLSelectedCH2BranchProvenance.{u, v, w} P)
    (z q : P.Point) :
    S.boundaryModel.powerLaw.modelKernel q z =
      star (S.boundaryModel.powerLaw.modelKernel z q) := by
  rw [FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel S]
  exact (FPLSelectedCH2BranchProvenance.globalPowerLaw S).powerLaw.modelKernel_hermitian
    z q

end FPLSelectedCH2BranchProvenance

/-- The one-point compactified Heisenberg boundary model used for the concrete
`CH2` boundary chart.

`none` is the point at infinity.  `some (zeta,t)` is the finite Heisenberg
point with `zeta : Complex` and `t : Real`. -/
abbrev HeisenbergBoundaryPoint : Type :=
  Option (Complex × ℝ)

/-- The standard Siegel-model Hermitian form on `C^3`, written in coordinates
compatible with the Heisenberg lift.  It has matrix
`[[0,0,1],[0,1,0],[1,0,0]]`, hence signature `(2,1)` after the usual
complex-hyperbolic sign convention. -/
noncomputable def standardSiegelHermitian
    (z w : Fin 3 -> Complex) : Complex :=
  z 0 * star (w 2) + z 1 * star (w 1) + z 2 * star (w 0)

/-- The standard Siegel form is Hermitian. -/
theorem standardSiegelHermitian_conj_symm
    (z w : Fin 3 -> Complex) :
    standardSiegelHermitian w z =
      star (standardSiegelHermitian z w) := by
  simp [standardSiegelHermitian, mul_comm, add_comm, add_assoc]

/-- Finite Heisenberg lift:
`(zeta,t) ↦ ((-|zeta|^2 + i t)/2, zeta, 1)`.

The corresponding paper calculation proves this vector is null for
`standardSiegelHermitian`. -/
noncomputable def standardFiniteHeisenbergLift
    (p : Complex × ℝ) : Fin 3 -> Complex :=
  fun i =>
    if i = 0 then
      (-((Complex.normSq p.1 : ℝ) : Complex) + Complex.I * (p.2 : Complex)) / 2
    else if i = 1 then
      p.1
    else
      1

/-- Standard lift of the one-point compactified Heisenberg boundary. -/
noncomputable def standardHeisenbergLift :
    HeisenbergBoundaryPoint -> Fin 3 -> Complex
  | none =>
      fun i => if i = 0 then 1 else 0
  | some p =>
      standardFiniteHeisenbergLift p

/-- The finite Heisenberg lift is null for the standard Siegel Hermitian
form. -/
theorem standardFiniteHeisenbergLift_null (p : Complex × ℝ) :
    standardSiegelHermitian (standardFiniteHeisenbergLift p)
      (standardFiniteHeisenbergLift p) = 0 := by
  simp [standardSiegelHermitian, standardFiniteHeisenbergLift,
    Complex.mul_conj]
  ring

/-- The point at infinity is null for the standard Siegel Hermitian form. -/
theorem standardHeisenbergLift_infinity_null :
    standardSiegelHermitian (standardHeisenbergLift none)
      (standardHeisenbergLift none) = 0 := by
  simp [standardSiegelHermitian, standardHeisenbergLift]

/-- Every standard Heisenberg lift is null for the standard Siegel Hermitian
form. -/
theorem standardHeisenbergLift_null (p : HeisenbergBoundaryPoint) :
    standardSiegelHermitian (standardHeisenbergLift p)
      (standardHeisenbergLift p) = 0 := by
  cases p with
  | none =>
      exact standardHeisenbergLift_infinity_null
  | some q =>
      exact standardFiniteHeisenbergLift_null q

/-- The finite Heisenberg pair kernel induced by the standard Siegel Hermitian
form.  This is the coordinate kernel used by the boundary cross-ratio and
Cartan triple-product readouts. -/
noncomputable def standardFiniteHeisenbergPairKernel
    (p q : Complex × ℝ) : Complex :=
  p.1 * star q.1
    - (((Complex.normSq p.1 : ℝ) : Complex) +
        ((Complex.normSq q.1 : ℝ) : Complex)) / 2
    + Complex.I * ((p.2 : Complex) - (q.2 : Complex)) / 2

/-- Pairing formula for two finite Heisenberg lifts.  This is the algebraic
kernel used by the Heisenberg boundary cross ratio. -/
theorem standardFiniteHeisenbergLift_pair
    (p q : Complex × ℝ) :
    standardSiegelHermitian (standardFiniteHeisenbergLift p)
      (standardFiniteHeisenbergLift q) =
        p.1 * star q.1
          - (((Complex.normSq p.1 : ℝ) : Complex) +
              ((Complex.normSq q.1 : ℝ) : Complex)) / 2
          + Complex.I * ((p.2 : Complex) - (q.2 : Complex)) / 2 := by
  simp [standardSiegelHermitian, standardFiniteHeisenbergLift]
  ring

/-- Pairing formula for two finite Heisenberg lifts, using the named finite
pair kernel. -/
theorem standardFiniteHeisenbergLift_pairKernel
    (p q : Complex × ℝ) :
    standardSiegelHermitian (standardFiniteHeisenbergLift p)
      (standardFiniteHeisenbergLift q) =
        standardFiniteHeisenbergPairKernel p q := by
  simpa [standardFiniteHeisenbergPairKernel] using
    standardFiniteHeisenbergLift_pair p q

/-- The point at infinity pairs with every finite Heisenberg lift with value
`1` on the left. -/
theorem standardHeisenbergLift_infinity_pair_left
    (p : Complex × ℝ) :
    standardSiegelHermitian (standardHeisenbergLift none)
      (standardHeisenbergLift (some p)) = 1 := by
  simp [standardSiegelHermitian, standardHeisenbergLift,
    standardFiniteHeisenbergLift]

/-- The point at infinity pairs with every finite Heisenberg lift with value
`1` on the right. -/
theorem standardHeisenbergLift_infinity_pair_right
    (p : Complex × ℝ) :
    standardSiegelHermitian (standardHeisenbergLift (some p))
      (standardHeisenbergLift none) = 1 := by
  simp [standardSiegelHermitian, standardHeisenbergLift,
    standardFiniteHeisenbergLift]

/-- Standard Hermitian pairing of two Heisenberg boundary points. -/
noncomputable def standardHeisenbergPairing
    (p q : HeisenbergBoundaryPoint) : Complex :=
  standardSiegelHermitian (standardHeisenbergLift p)
    (standardHeisenbergLift q)

/-- Every standard Heisenberg boundary lift is self-null. -/
theorem standardHeisenbergPairing_self
    (p : HeisenbergBoundaryPoint) :
    standardHeisenbergPairing p p = 0 :=
  standardHeisenbergLift_null p

/-- The standard Heisenberg boundary pairing is Hermitian. -/
theorem standardHeisenbergPairing_conj_symm
    (p q : HeisenbergBoundaryPoint) :
    standardHeisenbergPairing q p =
      star (standardHeisenbergPairing p q) :=
  standardSiegelHermitian_conj_symm
    (standardHeisenbergLift p) (standardHeisenbergLift q)

/-- Finite-pair formula for the standard Heisenberg boundary pairing. -/
theorem standardHeisenbergPairing_finite
    (p q : Complex × ℝ) :
    standardHeisenbergPairing (some p) (some q) =
        p.1 * star q.1
          - (((Complex.normSq p.1 : ℝ) : Complex) +
              ((Complex.normSq q.1 : ℝ) : Complex)) / 2
          + Complex.I * ((p.2 : Complex) - (q.2 : Complex)) / 2 :=
  standardFiniteHeisenbergLift_pair p q

/-- Finite-pair formula for the standard Heisenberg boundary pairing, using
the named finite pair kernel. -/
theorem standardHeisenbergPairing_finiteKernel
    (p q : Complex × ℝ) :
    standardHeisenbergPairing (some p) (some q) =
      standardFiniteHeisenbergPairKernel p q := by
  simpa [standardFiniteHeisenbergPairKernel] using
    standardHeisenbergPairing_finite p q

/-- Infinity-left formula for the standard Heisenberg boundary pairing. -/
theorem standardHeisenbergPairing_infinity_left
    (p : Complex × ℝ) :
    standardHeisenbergPairing none (some p) = 1 :=
  standardHeisenbergLift_infinity_pair_left p

/-- Infinity-right formula for the standard Heisenberg boundary pairing. -/
theorem standardHeisenbergPairing_infinity_right
    (p : Complex × ℝ) :
    standardHeisenbergPairing (some p) none = 1 :=
  standardHeisenbergLift_infinity_pair_right p

/-- Boundary cross-ratio readout built from the standard Heisenberg pairing. -/
noncomputable def standardHeisenbergBoundaryCrossRatio
    (a b c d : HeisenbergBoundaryPoint) : Complex :=
  standardHeisenbergPairing c a * standardHeisenbergPairing d b /
    (standardHeisenbergPairing d a * standardHeisenbergPairing c b)

/-- Boundary triple-product readout built from the standard Heisenberg pairing,
with the DRK/Cartan sign convention. -/
noncomputable def standardHeisenbergBoundaryTripleProduct
    (a b c : HeisenbergBoundaryPoint) : Complex :=
  - (standardHeisenbergPairing a b * standardHeisenbergPairing b c *
      standardHeisenbergPairing c a)

/-- With the first boundary point at infinity, the Cartan triple-product
readout reduces to the negative finite Heisenberg pairing. -/
theorem standardHeisenbergBoundaryTripleProduct_infinity_left
    (p q : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct none (some p) (some q) =
      - standardHeisenbergPairing (some p) (some q) := by
  simp [standardHeisenbergBoundaryTripleProduct,
    standardHeisenbergPairing, standardSiegelHermitian,
    standardHeisenbergLift, standardFiniteHeisenbergLift]

/-- With the first boundary point at infinity, the Cartan triple-product
readout reduces to the negative named finite Heisenberg pair kernel. -/
theorem standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel
    (p q : Complex × ℝ) :
    standardHeisenbergBoundaryTripleProduct none (some p) (some q) =
      - standardFiniteHeisenbergPairKernel p q := by
  rw [standardHeisenbergBoundaryTripleProduct_infinity_left]
  rw [standardHeisenbergPairing_finiteKernel]

/-- With the first cross-ratio point at infinity, the standard Heisenberg
cross-ratio reduces to a quotient of finite pairings. -/
theorem standardHeisenbergBoundaryCrossRatio_infinity_first
    (b c d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio none (some b) (some c) (some d) =
      standardHeisenbergPairing (some d) (some b) /
        standardHeisenbergPairing (some c) (some b) := by
  simp [standardHeisenbergBoundaryCrossRatio,
    standardHeisenbergPairing, standardSiegelHermitian,
    standardHeisenbergLift, standardFiniteHeisenbergLift]

/-- With the first cross-ratio point at infinity, the standard Heisenberg
cross-ratio reduces to a quotient of named finite pair kernels. -/
theorem standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel
    (b c d : Complex × ℝ) :
    standardHeisenbergBoundaryCrossRatio none (some b) (some c) (some d) =
      standardFiniteHeisenbergPairKernel d b /
        standardFiniteHeisenbergPairKernel c b := by
  rw [standardHeisenbergBoundaryCrossRatio_infinity_first]
  rw [standardHeisenbergPairing_finiteKernel]
  rw [standardHeisenbergPairing_finiteKernel]

/-- Universe-lifted standard Heisenberg cross ratio, matching the chart
interface. -/
noncomputable def standardHeisenbergBoundaryCrossRatioULift
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) : Complex :=
  standardHeisenbergBoundaryCrossRatio a.down b.down c.down d.down

/-- Universe-lifted standard Heisenberg triple product, matching the chart
interface. -/
noncomputable def standardHeisenbergBoundaryTripleProductULift
    (a b c : ULift.{u} HeisenbergBoundaryPoint) : Complex :=
  standardHeisenbergBoundaryTripleProduct a.down b.down c.down

/-- Finite-chart Heisenberg contact-volume density for the convention
`theta = dt + 2 Im(conj zeta dzeta)`.  Relative to the oriented coordinate
density `dt dx dy`, this is the coefficient of `theta wedge dtheta`. -/
def standardFiniteHeisenbergContactVolumeDensity
    (_p : Complex × ℝ) : ℝ :=
  4

/-- A one-point compactified density candidate.  The finite chart is fixed by
the standard contact-form calculation; the value at infinity is left as an
explicit parameter so an analytic source theorem can choose the compactified
FPL boundary-carrier convention. -/
def standardHeisenbergContactVolumeDensityCandidate
    (infinityDensity : ℝ) :
    ULift.{u} HeisenbergBoundaryPoint -> ℝ :=
  fun ξ =>
    match ξ.down with
    | none => infinityDensity
    | some p => standardFiniteHeisenbergContactVolumeDensity p

/-- The compactified density candidate restricts to coefficient `4` on the
finite Heisenberg chart. -/
theorem standardHeisenbergContactVolumeDensityCandidate_finite
    (infinityDensity : ℝ) (p : Complex × ℝ) :
    standardHeisenbergContactVolumeDensityCandidate.{u} infinityDensity
      (ULift.up (some p)) = 4 :=
  rfl

/-- The compactified density candidate records the chosen density convention at
the point at infinity. -/
theorem standardHeisenbergContactVolumeDensityCandidate_infinity
    (infinityDensity : ℝ) :
    standardHeisenbergContactVolumeDensityCandidate.{u} infinityDensity
      (ULift.up (none : HeisenbergBoundaryPoint)) = infinityDensity :=
  rfl

/-- Concrete Heisenberg/CR boundary chart target.

This is the analytic instance slot for `BoundaryChartToFPL`: the projectivized
null boundary is now the one-point compactified Heisenberg model, and the data
records the null lift, cross-ratio/triple readouts, chart map into the FPL
angular carrier, and compatibility obligations. -/
structure HeisenbergCRBoundaryChartData
    (P : ReproductionProblem.{u}) where
  contactResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  bridge : BoundaryContactSpreadFPLBridge.{u, v} P
  bridge_contactResidue : bridge.contactResidue = contactResidue
  lift : HeisenbergBoundaryPoint -> Fin 3 -> Complex
  hermitian : (Fin 3 -> Complex) -> (Fin 3 -> Complex) -> Complex
  lift_eq_standard : lift = standardHeisenbergLift
  hermitian_eq_standard : hermitian = standardSiegelHermitian
  lift_null : ∀ p : HeisenbergBoundaryPoint,
    hermitian (lift p) (lift p) = 0
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    contactResidue.angularData.point
  boundaryCrossRatio :
    ULift.{u} HeisenbergBoundaryPoint ->
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Complex
  boundaryTripleProduct :
    ULift.{u} HeisenbergBoundaryPoint ->
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint -> Complex
  angularFactorFromCrossRatio :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint -> Prop
  angularFactorFromTriple :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop
  crossRatio_angularFactor_compatible :
    ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromCrossRatio ξ η ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart η)
  triple_angularFactor_compatible :
    ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromTriple ξ η ζ ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart ζ)
  chart_hits_standard_contact_volume :
    bridge.standardContactVolume.boundaryCarrier =
      contactResidue.storedStandardContactVolumeData.boundaryCarrier

namespace HeisenbergCRBoundaryChartData

variable {P : ReproductionProblem.{u}}
  (D : HeisenbergCRBoundaryChartData.{u, v} P)

/-- The Heisenberg/CR chart target fills the generic FPL boundary chart
interface. -/
def toBoundaryChartToFPL : BoundaryChartToFPL.{u, v} P where
  projectivizedNullBoundary := ULift.{u} HeisenbergBoundaryPoint
  contactResidue := D.contactResidue
  bridge := D.bridge
  bridge_contactResidue := D.bridge_contactResidue
  chart := D.chart
  boundaryCrossRatio := D.boundaryCrossRatio
  boundaryTripleProduct := D.boundaryTripleProduct
  angularFactorFromCrossRatio := D.angularFactorFromCrossRatio
  angularFactorFromTriple := D.angularFactorFromTriple
  crossRatio_angularFactor_compatible :=
    D.crossRatio_angularFactor_compatible
  triple_angularFactor_compatible :=
    D.triple_angularFactor_compatible
  chart_hits_standard_contact_volume :=
    D.chart_hits_standard_contact_volume

/-- The concrete chart uses the standard Heisenberg lift. -/
theorem lift_is_standard :
    D.lift = standardHeisenbergLift :=
  D.lift_eq_standard

/-- The concrete chart uses the standard Siegel Hermitian form. -/
theorem hermitian_is_standard :
    D.hermitian = standardSiegelHermitian :=
  D.hermitian_eq_standard

/-- Every Heisenberg lift is null for the stored Hermitian form. -/
theorem lift_is_null (p : HeisenbergBoundaryPoint) :
    D.hermitian (D.lift p) (D.lift p) = 0 :=
  D.lift_null p

/-- The specialized chart retains the FPL bridge consequences. -/
theorem standardContactVolume_totalVolume_ne_zero :
    D.bridge.standardContactVolume.totalVolume ≠ 0 :=
  D.toBoundaryChartToFPL.standardContactVolume_totalVolume_ne_zero

end HeisenbergCRBoundaryChartData

/-- Minimal input for the standard Heisenberg/CR boundary chart.

The lift, Hermitian form, nullity, cross-ratio, and triple-product readouts are
now fixed by the standard formulas above.  The remaining fields are precisely
the FPL angular-factor and contact-volume compatibility obligations. -/
structure StandardHeisenbergCRBoundaryChartInput
    (P : ReproductionProblem.{u}) where
  contactResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  bridge : BoundaryContactSpreadFPLBridge.{u, v} P
  bridge_contactResidue : bridge.contactResidue = contactResidue
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    contactResidue.angularData.point
  angularFactorFromCrossRatio :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint -> Prop
  angularFactorFromTriple :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop
  crossRatio_angularFactor_compatible :
    ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromCrossRatio ξ η ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart η)
  triple_angularFactor_compatible :
    ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromTriple ξ η ζ ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart ζ)
  chart_hits_standard_contact_volume :
    bridge.standardContactVolume.boundaryCarrier =
      contactResidue.storedStandardContactVolumeData.boundaryCarrier

namespace StandardHeisenbergCRBoundaryChartInput

variable {P : ReproductionProblem.{u}}
  (I : StandardHeisenbergCRBoundaryChartInput.{u, v} P)

/-- Fill the full Heisenberg/CR boundary chart target from the standard
readouts and the remaining FPL compatibility fields. -/
noncomputable def toHeisenbergCRBoundaryChartData :
    HeisenbergCRBoundaryChartData.{u, v} P where
  contactResidue := I.contactResidue
  bridge := I.bridge
  bridge_contactResidue := I.bridge_contactResidue
  lift := standardHeisenbergLift
  hermitian := standardSiegelHermitian
  lift_eq_standard := rfl
  hermitian_eq_standard := rfl
  lift_null := standardHeisenbergLift_null
  chart := I.chart
  boundaryCrossRatio := standardHeisenbergBoundaryCrossRatioULift
  boundaryTripleProduct := standardHeisenbergBoundaryTripleProductULift
  angularFactorFromCrossRatio := I.angularFactorFromCrossRatio
  angularFactorFromTriple := I.angularFactorFromTriple
  crossRatio_angularFactor_compatible :=
    I.crossRatio_angularFactor_compatible
  triple_angularFactor_compatible :=
    I.triple_angularFactor_compatible
  chart_hits_standard_contact_volume :=
    I.chart_hits_standard_contact_volume

/-- The standard input gives the generic FPL boundary chart interface. -/
noncomputable def toBoundaryChartToFPL : BoundaryChartToFPL.{u, v} P :=
  I.toHeisenbergCRBoundaryChartData.toBoundaryChartToFPL

/-- The filled chart uses the standard Heisenberg cross-ratio readout. -/
theorem boundaryCrossRatio_eq_standard
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) :
    I.toHeisenbergCRBoundaryChartData.boundaryCrossRatio a b c d =
      standardHeisenbergBoundaryCrossRatioULift a b c d :=
  rfl

/-- The filled chart uses the standard Heisenberg triple-product readout. -/
theorem boundaryTripleProduct_eq_standard
    (a b c : ULift.{u} HeisenbergBoundaryPoint) :
    I.toHeisenbergCRBoundaryChartData.boundaryTripleProduct a b c =
      standardHeisenbergBoundaryTripleProductULift a b c :=
  rfl

end StandardHeisenbergCRBoundaryChartInput

/-- Strong source input for the remaining Heisenberg/CR contact-volume and
angular-factor compatibility.

`StandardHeisenbergCRBoundaryChartInput` already fixes the lift, Hermitian
form, cross ratio, and triple product.  This stronger source object adds the
missing contact-volume information: an equivalence between the FPL angular
carrier reached by the chart and the stored standard contact-volume carrier,
plus the density equality identifying the charted density with the analytic
Heisenberg contact-volume density represented by `theta wedge dtheta`.
-/
structure HeisenbergContactAngularSourceInput
    (P : ReproductionProblem.{u}) where
  contactResidue : BoundaryScalarObstruction.BoundaryContactResidue.{u, v} P
  bridge : BoundaryContactSpreadFPLBridge.{u, v} P
  bridge_contactResidue : bridge.contactResidue = contactResidue
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    contactResidue.angularData.point
  angularFactorFromCrossRatio :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint -> Prop
  angularFactorFromTriple :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop
  crossRatio_angularFactor_compatible :
    ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromCrossRatio ξ η ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart η)
  triple_angularFactor_compatible :
    ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromTriple ξ η ζ ->
        contactResidue.angularData.factor (chart ξ) =
          contactResidue.angularData.factor (chart ζ)
  contactCarrierEquiv :
    contactResidue.angularData.point ≃
      contactResidue.storedStandardContactVolumeData.boundaryCarrier
  heisenbergContactVolumeDensity :
    ULift.{u} HeisenbergBoundaryPoint -> ℝ
  chart_contactVolumeDensity_eq :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      contactResidue.storedStandardContactVolumeData.volumeDensity
        (contactCarrierEquiv (chart ξ)) =
          heisenbergContactVolumeDensity ξ

namespace HeisenbergContactAngularSourceInput

variable {P : ReproductionProblem.{u}}
  (I : HeisenbergContactAngularSourceInput.{u, v} P)

/-- The bridge standard contact-volume carrier is the stored contact-volume
carrier of the source residue. -/
theorem bridge_standardContactVolume_boundaryCarrier_eq :
    I.bridge.standardContactVolume.boundaryCarrier =
      I.contactResidue.storedStandardContactVolumeData.boundaryCarrier := by
  rw [← I.bridge.standardContactVolume_eq]
  rw [I.bridge_contactResidue]

/-- The strong source input fills the standard Heisenberg/CR chart input. -/
noncomputable def toStandardHeisenbergCRBoundaryChartInput :
    StandardHeisenbergCRBoundaryChartInput.{u, v} P where
  contactResidue := I.contactResidue
  bridge := I.bridge
  bridge_contactResidue := I.bridge_contactResidue
  chart := I.chart
  angularFactorFromCrossRatio := I.angularFactorFromCrossRatio
  angularFactorFromTriple := I.angularFactorFromTriple
  crossRatio_angularFactor_compatible :=
    I.crossRatio_angularFactor_compatible
  triple_angularFactor_compatible :=
    I.triple_angularFactor_compatible
  chart_hits_standard_contact_volume :=
    I.bridge_standardContactVolume_boundaryCarrier_eq

/-- The strong source input fills the full Heisenberg/CR boundary chart data. -/
noncomputable def toHeisenbergCRBoundaryChartData :
    HeisenbergCRBoundaryChartData.{u, v} P :=
  I.toStandardHeisenbergCRBoundaryChartInput.toHeisenbergCRBoundaryChartData

/-- The strong source input fills the generic FPL boundary chart interface. -/
noncomputable def toBoundaryChartToFPL : BoundaryChartToFPL.{u, v} P :=
  I.toStandardHeisenbergCRBoundaryChartInput.toBoundaryChartToFPL

/-- The source input exposes the charted Heisenberg contact-volume density
identification. -/
theorem contactVolumeDensity_eq
    (ξ : ULift.{u} HeisenbergBoundaryPoint) :
    I.contactResidue.storedStandardContactVolumeData.volumeDensity
      (I.contactCarrierEquiv (I.chart ξ)) =
        I.heisenbergContactVolumeDensity ξ :=
  I.chart_contactVolumeDensity_eq ξ

/-- The source input exposes cross-ratio compatibility with the stored FPL
angular factor. -/
theorem crossRatio_angularFactor_compatible_readout
    (ξ η : ULift.{u} HeisenbergBoundaryPoint)
    (h : I.angularFactorFromCrossRatio ξ η) :
    I.contactResidue.angularData.factor (I.chart ξ) =
      I.contactResidue.angularData.factor (I.chart η) :=
  I.crossRatio_angularFactor_compatible ξ η h

/-- The source input exposes triple-product compatibility with the stored FPL
angular factor. -/
theorem triple_angularFactor_compatible_readout
    (ξ η ζ : ULift.{u} HeisenbergBoundaryPoint)
    (h : I.angularFactorFromTriple ξ η ζ) :
    I.contactResidue.angularData.factor (I.chart ξ) =
      I.contactResidue.angularData.factor (I.chart ζ) :=
  I.triple_angularFactor_compatible ξ η ζ h

/-- The boundary chart produced from the source input uses the standard
Heisenberg cross-ratio readout. -/
theorem boundaryCrossRatio_eq_standard
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) :
    I.toHeisenbergCRBoundaryChartData.boundaryCrossRatio a b c d =
      standardHeisenbergBoundaryCrossRatioULift a b c d :=
  rfl

/-- The boundary chart produced from the source input uses the standard
Heisenberg triple-product readout. -/
theorem boundaryTripleProduct_eq_standard
    (a b c : ULift.{u} HeisenbergBoundaryPoint) :
    I.toHeisenbergCRBoundaryChartData.boundaryTripleProduct a b c =
      standardHeisenbergBoundaryTripleProductULift a b c :=
  rfl

end HeisenbergContactAngularSourceInput

/-- Natural-source constraints for the Heisenberg/contact angular source.

`HeisenbergContactAngularSourceInput` is the constructor target for the
boundary chart.  This wrapper records the intended analytic interpretation of
that target: the source is anchored in the selected FPL `CH2` branch, the
charted null boundary is the standard projectivized Heisenberg lift, the
cross-ratio/triple angular factors are the standard Hermitian boundary
readouts, and the stored contact-density is the `theta wedge dtheta` density.

The qualitative interpretation fields are proposition-valued because this file
does not import a differential-form or argument calculus.  The concrete
density field is nevertheless pinned to the checked compactified Heisenberg
density candidate. -/
structure NaturalHeisenbergContactAngularSourceInput
    (P : ReproductionProblem.{u}) where
  source : HeisenbergContactAngularSourceInput.{u, v} P
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  source_contactResidue_eq_selected :
    source.contactResidue = provenance.standardContactResidue
  infinityDensity : ℝ
  heisenbergContactVolumeDensity_eq_standard :
    source.heisenbergContactVolumeDensity =
      standardHeisenbergContactVolumeDensityCandidate infinityDensity
  chart_is_projectivized_standardLift : Prop
  crossRatio_uses_standardPairing : Prop
  tripleProduct_uses_standardPairing : Prop
  angularFactor_is_standardBoundaryInvariant : Prop
  contactCarrierEquiv_matches_standardContactVolume : Prop
  contactDensity_is_theta_wedge_dtheta : Prop
  chart_is_projectivized_standardLift_proof :
    chart_is_projectivized_standardLift
  crossRatio_uses_standardPairing_proof :
    crossRatio_uses_standardPairing
  tripleProduct_uses_standardPairing_proof :
    tripleProduct_uses_standardPairing
  angularFactor_is_standardBoundaryInvariant_proof :
    angularFactor_is_standardBoundaryInvariant
  contactCarrierEquiv_matches_standardContactVolume_proof :
    contactCarrierEquiv_matches_standardContactVolume
  contactDensity_is_theta_wedge_dtheta_proof :
    contactDensity_is_theta_wedge_dtheta

namespace NaturalHeisenbergContactAngularSourceInput

variable {P : ReproductionProblem.{u}}
  (I : NaturalHeisenbergContactAngularSourceInput.{u, v} P)

/-- Forget natural-source constraints to the boundary constructor target. -/
def toHeisenbergContactAngularSourceInput :
    HeisenbergContactAngularSourceInput.{u, v} P :=
  I.source

/-- Natural-source constraints fill the generic FPL boundary chart interface. -/
noncomputable def toBoundaryChartToFPL : BoundaryChartToFPL.{u, v} P :=
  I.source.toBoundaryChartToFPL

/-- Natural-source constraints fill the full Heisenberg/CR boundary chart
data. -/
noncomputable def toHeisenbergCRBoundaryChartData :
    HeisenbergCRBoundaryChartData.{u, v} P :=
  I.source.toHeisenbergCRBoundaryChartData

/-- The natural boundary source uses the selected FPL branch contact residue. -/
theorem contactResidue_eq_selected :
    I.source.contactResidue = I.provenance.standardContactResidue :=
  I.source_contactResidue_eq_selected

/-- The natural boundary source bridge also uses the selected FPL contact
residue. -/
theorem sourceBridge_contactResidue_eq_selected :
    I.source.bridge.contactResidue =
      I.provenance.standardContactResidue := by
  calc
    I.source.bridge.contactResidue = I.source.contactResidue :=
      I.source.bridge_contactResidue
    _ = I.provenance.standardContactResidue :=
      I.source_contactResidue_eq_selected

/-- The natural boundary source inherits nonzero total contact volume from the
selected FPL branch. -/
theorem selectedContactResidue_totalVolume_ne_zero :
    I.source.contactResidue.storedStandardContactVolumeData.totalVolume ≠ 0 := by
  rw [I.contactResidue_eq_selected]
  exact I.provenance.standardContactResidue_totalVolume_ne_zero

/-- The natural boundary source bridge inherits nonzero total contact volume
from the selected FPL branch. -/
theorem sourceBridge_standardContactVolume_totalVolume_ne_zero :
    I.source.bridge.standardContactVolume.totalVolume ≠ 0 :=
  I.source.bridge.standardContactVolume_totalVolume_ne_zero

/-- The natural boundary source inherits a nonzero contact-volume coefficient
from the selected FPL branch. -/
theorem selectedContactResidue_coefficient_ne_zero :
    I.source.contactResidue.contactVolume.coefficient ≠ 0 := by
  rw [I.contactResidue_eq_selected]
  exact I.provenance.standardContactResidue_coefficient_ne_zero

/-- The natural boundary source bridge inherits a nonzero leading
contact-volume coefficient from the selected FPL branch. -/
theorem sourceBridge_contactVolume_coefficient_ne_zero :
    I.source.bridge.contactResidue.contactVolume.coefficient ≠ 0 :=
  I.source.bridge.coefficient_ne_zero

/-- The natural boundary source pins the compactified Heisenberg contact
density to the checked standard candidate. -/
theorem contactVolumeDensity_eq_standard :
    I.source.heisenbergContactVolumeDensity =
      standardHeisenbergContactVolumeDensityCandidate I.infinityDensity :=
  I.heisenbergContactVolumeDensity_eq_standard

/-- On the finite Heisenberg chart, the natural contact density is the
`theta wedge dtheta` coefficient `4` in the chosen orientation convention. -/
theorem finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    I.source.heisenbergContactVolumeDensity (ULift.up (some p)) = 4 := by
  rw [I.contactVolumeDensity_eq_standard]
  exact standardHeisenbergContactVolumeDensityCandidate_finite
    I.infinityDensity p

/-- At the compactification point, the natural source records the explicit
selected infinity-density convention. -/
theorem infinity_contactVolumeDensity_eq :
    I.source.heisenbergContactVolumeDensity
      (ULift.up (none : HeisenbergBoundaryPoint)) =
        I.infinityDensity := by
  rw [I.contactVolumeDensity_eq_standard]
  exact standardHeisenbergContactVolumeDensityCandidate_infinity
    I.infinityDensity

/-- The natural source exposes that its chart is the projectivized standard
Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    I.chart_is_projectivized_standardLift :=
  I.chart_is_projectivized_standardLift_proof

/-- The natural source exposes that its cross-ratio channel uses the standard
Hermitian pairing. -/
theorem crossRatio_uses_standardPairing_readout :
    I.crossRatio_uses_standardPairing :=
  I.crossRatio_uses_standardPairing_proof

/-- The natural source exposes that its triple-product channel uses the
standard Hermitian pairing. -/
theorem tripleProduct_uses_standardPairing_readout :
    I.tripleProduct_uses_standardPairing :=
  I.tripleProduct_uses_standardPairing_proof

/-- The natural source exposes that its angular factor is sourced from the
standard boundary invariants. -/
theorem angularFactor_is_standardBoundaryInvariant_readout :
    I.angularFactor_is_standardBoundaryInvariant :=
  I.angularFactor_is_standardBoundaryInvariant_proof

/-- The natural source exposes that its contact-carrier equivalence identifies
the stored standard contact-volume carrier. -/
theorem contactCarrierEquiv_matches_standardContactVolume_readout :
    I.contactCarrierEquiv_matches_standardContactVolume :=
  I.contactCarrierEquiv_matches_standardContactVolume_proof

/-- The natural source exposes the analytic contact-density interpretation. -/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    I.contactDensity_is_theta_wedge_dtheta :=
  I.contactDensity_is_theta_wedge_dtheta_proof

end NaturalHeisenbergContactAngularSourceInput

/-- Selected-branch formula input for the natural Heisenberg/contact boundary
source.

This is a sharper boundary source target than
`NaturalHeisenbergContactAngularSourceInput`.  It takes the selected FPL
branch provenance as the single source of the contact residue and bridge, then
asks only for the genuinely geometric data: the chart into the selected FPL
angular carrier, cross-ratio/triple compatibility, contact-carrier
identification, and compactified Heisenberg density identity. -/
structure SelectedHeisenbergContactAngularFormulaInput
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  chart : ULift.{u} HeisenbergBoundaryPoint ->
    provenance.standardContactResidue.angularData.point
  angularFactorFromCrossRatio :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint -> Prop
  angularFactorFromTriple :
    ULift.{u} HeisenbergBoundaryPoint ->
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop
  crossRatio_angularFactor_compatible :
    ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromCrossRatio ξ η ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart η)
  triple_angularFactor_compatible :
    ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromTriple ξ η ζ ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart ζ)
  contactCarrierEquiv :
    provenance.standardContactResidue.angularData.point ≃
      provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier
  infinityDensity : ℝ
  chart_contactVolumeDensity_eq :
    ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
      provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
        (contactCarrierEquiv (chart ξ)) =
          standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ
  chart_is_projectivized_standardLift : Prop
  crossRatio_uses_standardPairing : Prop
  tripleProduct_uses_standardPairing : Prop
  angularFactor_is_standardBoundaryInvariant : Prop
  contactCarrierEquiv_matches_standardContactVolume : Prop
  contactDensity_is_theta_wedge_dtheta : Prop
  chart_is_projectivized_standardLift_proof :
    chart_is_projectivized_standardLift
  crossRatio_uses_standardPairing_proof :
    crossRatio_uses_standardPairing
  tripleProduct_uses_standardPairing_proof :
    tripleProduct_uses_standardPairing
  angularFactor_is_standardBoundaryInvariant_proof :
    angularFactor_is_standardBoundaryInvariant
  contactCarrierEquiv_matches_standardContactVolume_proof :
    contactCarrierEquiv_matches_standardContactVolume
  contactDensity_is_theta_wedge_dtheta_proof :
    contactDensity_is_theta_wedge_dtheta

namespace SelectedHeisenbergContactAngularFormulaInput

/-- Canonical label for the selected Heisenberg chart: the boundary lift is
the standard null lift, hence projectivizes into the null boundary. -/
def chartIsProjectivizedStandardLiftStatement : Prop :=
  ∀ p : HeisenbergBoundaryPoint,
    standardSiegelHermitian (standardHeisenbergLift p)
      (standardHeisenbergLift p) = 0

/-- The standard Heisenberg lift is null and therefore gives the canonical
projectivized standard-lift label. -/
theorem chartIsProjectivizedStandardLift :
    chartIsProjectivizedStandardLiftStatement :=
  standardHeisenbergLift_null

/-- Canonical label that the boundary cross-ratio is built from the standard
Heisenberg Hermitian pairing. -/
def crossRatioUsesStandardPairingStatement : Prop :=
  ∀ a b c d : ULift.{u} HeisenbergBoundaryPoint,
    standardHeisenbergBoundaryCrossRatioULift a b c d =
      standardHeisenbergPairing c.down a.down *
        standardHeisenbergPairing d.down b.down /
          (standardHeisenbergPairing d.down a.down *
            standardHeisenbergPairing c.down b.down)

/-- The universe-lifted standard cross-ratio has the standard-pairing
formula by definition. -/
theorem crossRatioUsesStandardPairing :
    crossRatioUsesStandardPairingStatement := by
  intro a b c d
  rfl

/-- Canonical label that the boundary triple product is built from the
standard Heisenberg Hermitian pairing. -/
def tripleProductUsesStandardPairingStatement : Prop :=
  ∀ a b c : ULift.{u} HeisenbergBoundaryPoint,
    standardHeisenbergBoundaryTripleProductULift a b c =
      - (standardHeisenbergPairing a.down b.down *
          standardHeisenbergPairing b.down c.down *
            standardHeisenbergPairing c.down a.down)

/-- The universe-lifted standard triple product has the standard-pairing
formula by definition. -/
theorem tripleProductUsesStandardPairing :
    tripleProductUsesStandardPairingStatement := by
  intro a b c
  rfl

/-- Canonical label saying the supplied angular-factor predicates are exactly
the invariance gates used by the selected FPL angular carrier. -/
def angularFactorIsStandardBoundaryInvariantStatement
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (angularFactorFromCrossRatio :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop)
    (angularFactorFromTriple :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint ->
          ULift.{u} HeisenbergBoundaryPoint -> Prop) :
    Prop :=
  (∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromCrossRatio ξ η ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart η)) ∧
    (∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
      angularFactorFromTriple ξ η ζ ->
        provenance.standardContactResidue.angularData.factor (chart ξ) =
          provenance.standardContactResidue.angularData.factor (chart ζ))

/-- The selected angular compatibility fields prove the canonical angular
invariant label. -/
theorem angularFactorIsStandardBoundaryInvariant
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (angularFactorFromCrossRatio :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop)
    (angularFactorFromTriple :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint ->
          ULift.{u} HeisenbergBoundaryPoint -> Prop)
    (crossRatio_angularFactor_compatible :
      ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
        angularFactorFromCrossRatio ξ η ->
          provenance.standardContactResidue.angularData.factor (chart ξ) =
            provenance.standardContactResidue.angularData.factor (chart η))
    (triple_angularFactor_compatible :
      ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
        angularFactorFromTriple ξ η ζ ->
          provenance.standardContactResidue.angularData.factor (chart ξ) =
            provenance.standardContactResidue.angularData.factor (chart ζ)) :
    angularFactorIsStandardBoundaryInvariantStatement provenance chart
      angularFactorFromCrossRatio angularFactorFromTriple :=
  ⟨crossRatio_angularFactor_compatible, triple_angularFactor_compatible⟩

/-- Canonical label saying the contact carrier used by the chart is identified
with the stored selected standard contact-volume carrier. -/
def contactCarrierEquivMatchesStandardContactVolumeStatement
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P) :
    Prop :=
  Nonempty
    (provenance.standardContactResidue.angularData.point ≃
      provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)

/-- A supplied carrier equivalence proves the canonical carrier label. -/
theorem contactCarrierEquivMatchesStandardContactVolume
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier) :
    contactCarrierEquivMatchesStandardContactVolumeStatement provenance :=
  ⟨contactCarrierEquiv⟩

/-- Canonical label saying the charted FPL density is the compactified
Heisenberg `theta wedge dtheta` density candidate. -/
def contactDensityIsThetaWedgeDThetaStatement
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ) :
    Prop :=
  ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
    provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
      (contactCarrierEquiv (chart ξ)) =
        standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ

/-- The selected density equality proves the canonical `theta wedge dtheta`
label. -/
theorem contactDensityIsThetaWedgeDTheta
    {P : ReproductionProblem.{u}}
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ) :
    contactDensityIsThetaWedgeDThetaStatement provenance chart
      contactCarrierEquiv infinityDensity :=
  chart_contactVolumeDensity_eq

variable {P : ReproductionProblem.{u}}
  (I : SelectedHeisenbergContactAngularFormulaInput.{u, v} P)

/-- Selected-boundary formula input with canonical qualitative readout labels.

This constructor still requires the real boundary-source data: the chart into
the selected FPL angular carrier, angular-factor compatibility gates, contact
carrier equivalence, and the compactified contact-density equality.  It fixes
the proposition-valued labels to the checked standard Heisenberg lift,
standard pairing readouts, angular compatibility, carrier-equivalence, and
`theta wedge dtheta` density statements. -/
noncomputable def ofCanonicalReadoutLabels
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (chart : ULift.{u} HeisenbergBoundaryPoint ->
      provenance.standardContactResidue.angularData.point)
    (angularFactorFromCrossRatio :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint -> Prop)
    (angularFactorFromTriple :
      ULift.{u} HeisenbergBoundaryPoint ->
        ULift.{u} HeisenbergBoundaryPoint ->
          ULift.{u} HeisenbergBoundaryPoint -> Prop)
    (crossRatio_angularFactor_compatible :
      ∀ ξ η : ULift.{u} HeisenbergBoundaryPoint,
        angularFactorFromCrossRatio ξ η ->
          provenance.standardContactResidue.angularData.factor (chart ξ) =
            provenance.standardContactResidue.angularData.factor (chart η))
    (triple_angularFactor_compatible :
      ∀ ξ η ζ : ULift.{u} HeisenbergBoundaryPoint,
        angularFactorFromTriple ξ η ζ ->
          provenance.standardContactResidue.angularData.factor (chart ξ) =
            provenance.standardContactResidue.angularData.factor (chart ζ))
    (contactCarrierEquiv :
      provenance.standardContactResidue.angularData.point ≃
        provenance.standardContactResidue.storedStandardContactVolumeData.boundaryCarrier)
    (infinityDensity : ℝ)
    (chart_contactVolumeDensity_eq :
      ∀ ξ : ULift.{u} HeisenbergBoundaryPoint,
        provenance.standardContactResidue.storedStandardContactVolumeData.volumeDensity
          (contactCarrierEquiv (chart ξ)) =
            standardHeisenbergContactVolumeDensityCandidate infinityDensity ξ) :
    SelectedHeisenbergContactAngularFormulaInput.{u, v} P where
  provenance := provenance
  chart := chart
  angularFactorFromCrossRatio := angularFactorFromCrossRatio
  angularFactorFromTriple := angularFactorFromTriple
  crossRatio_angularFactor_compatible :=
    crossRatio_angularFactor_compatible
  triple_angularFactor_compatible :=
    triple_angularFactor_compatible
  contactCarrierEquiv := contactCarrierEquiv
  infinityDensity := infinityDensity
  chart_contactVolumeDensity_eq := chart_contactVolumeDensity_eq
  chart_is_projectivized_standardLift :=
    chartIsProjectivizedStandardLiftStatement
  crossRatio_uses_standardPairing :=
    crossRatioUsesStandardPairingStatement.{u}
  tripleProduct_uses_standardPairing :=
    tripleProductUsesStandardPairingStatement.{u}
  angularFactor_is_standardBoundaryInvariant :=
    angularFactorIsStandardBoundaryInvariantStatement provenance chart
      angularFactorFromCrossRatio angularFactorFromTriple
  contactCarrierEquiv_matches_standardContactVolume :=
    contactCarrierEquivMatchesStandardContactVolumeStatement provenance
  contactDensity_is_theta_wedge_dtheta :=
    contactDensityIsThetaWedgeDThetaStatement provenance chart
      contactCarrierEquiv infinityDensity
  chart_is_projectivized_standardLift_proof :=
    chartIsProjectivizedStandardLift
  crossRatio_uses_standardPairing_proof :=
    crossRatioUsesStandardPairing.{u}
  tripleProduct_uses_standardPairing_proof :=
    tripleProductUsesStandardPairing.{u}
  angularFactor_is_standardBoundaryInvariant_proof :=
    angularFactorIsStandardBoundaryInvariant provenance chart
      angularFactorFromCrossRatio angularFactorFromTriple
      crossRatio_angularFactor_compatible triple_angularFactor_compatible
  contactCarrierEquiv_matches_standardContactVolume_proof :=
    contactCarrierEquivMatchesStandardContactVolume provenance contactCarrierEquiv
  contactDensity_is_theta_wedge_dtheta_proof :=
    contactDensityIsThetaWedgeDTheta provenance chart contactCarrierEquiv
      infinityDensity chart_contactVolumeDensity_eq

/-- The selected-boundary formula source fills the strong Heisenberg/contact
source input, with contact residue and bridge supplied by selected FPL
provenance. -/
noncomputable def toHeisenbergContactAngularSourceInput :
    HeisenbergContactAngularSourceInput.{u, v} P where
  contactResidue := I.provenance.standardContactResidue
  bridge := I.provenance.toBoundaryContactSpreadFPLBridge
  bridge_contactResidue := rfl
  chart := I.chart
  angularFactorFromCrossRatio := I.angularFactorFromCrossRatio
  angularFactorFromTriple := I.angularFactorFromTriple
  crossRatio_angularFactor_compatible :=
    I.crossRatio_angularFactor_compatible
  triple_angularFactor_compatible :=
    I.triple_angularFactor_compatible
  contactCarrierEquiv := I.contactCarrierEquiv
  heisenbergContactVolumeDensity :=
    standardHeisenbergContactVolumeDensityCandidate I.infinityDensity
  chart_contactVolumeDensity_eq := I.chart_contactVolumeDensity_eq

/-- The selected-boundary formula source fills the natural boundary source
target without restating selected contact-residue or density-candidate
equalities as hypotheses. -/
noncomputable def toNaturalHeisenbergContactAngularSourceInput :
    NaturalHeisenbergContactAngularSourceInput.{u, v} P where
  source := I.toHeisenbergContactAngularSourceInput
  provenance := I.provenance
  source_contactResidue_eq_selected := rfl
  infinityDensity := I.infinityDensity
  heisenbergContactVolumeDensity_eq_standard := rfl
  chart_is_projectivized_standardLift :=
    I.chart_is_projectivized_standardLift
  crossRatio_uses_standardPairing :=
    I.crossRatio_uses_standardPairing
  tripleProduct_uses_standardPairing :=
    I.tripleProduct_uses_standardPairing
  angularFactor_is_standardBoundaryInvariant :=
    I.angularFactor_is_standardBoundaryInvariant
  contactCarrierEquiv_matches_standardContactVolume :=
    I.contactCarrierEquiv_matches_standardContactVolume
  contactDensity_is_theta_wedge_dtheta :=
    I.contactDensity_is_theta_wedge_dtheta
  chart_is_projectivized_standardLift_proof :=
    I.chart_is_projectivized_standardLift_proof
  crossRatio_uses_standardPairing_proof :=
    I.crossRatio_uses_standardPairing_proof
  tripleProduct_uses_standardPairing_proof :=
    I.tripleProduct_uses_standardPairing_proof
  angularFactor_is_standardBoundaryInvariant_proof :=
    I.angularFactor_is_standardBoundaryInvariant_proof
  contactCarrierEquiv_matches_standardContactVolume_proof :=
    I.contactCarrierEquiv_matches_standardContactVolume_proof
  contactDensity_is_theta_wedge_dtheta_proof :=
    I.contactDensity_is_theta_wedge_dtheta_proof

/-- The selected-boundary formula source uses the selected FPL contact
residue by construction. -/
theorem source_contactResidue_eq_selected :
    I.toHeisenbergContactAngularSourceInput.contactResidue =
      I.provenance.standardContactResidue :=
  rfl

/-- The selected-boundary formula source uses the selected FPL contact bridge
by construction. -/
theorem sourceBridge_contactResidue_eq_selected :
    I.toHeisenbergContactAngularSourceInput.bridge.contactResidue =
      I.provenance.standardContactResidue :=
  rfl

/-- The selected-boundary formula source inherits nonzero selected contact
volume. -/
theorem selectedContactResidue_totalVolume_ne_zero :
    I.toHeisenbergContactAngularSourceInput.contactResidue.storedStandardContactVolumeData.totalVolume ≠ 0 :=
  I.provenance.standardContactResidue_totalVolume_ne_zero

/-- The selected-boundary formula source inherits the nonzero leading contact
volume coefficient. -/
theorem selectedContactResidue_coefficient_ne_zero :
    I.toHeisenbergContactAngularSourceInput.contactResidue.contactVolume.coefficient ≠ 0 :=
  I.provenance.standardContactResidue_coefficient_ne_zero

/-- The selected-boundary formula source uses the compactified standard
Heisenberg density candidate by construction. -/
theorem contactVolumeDensity_eq_standard :
    I.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity =
      standardHeisenbergContactVolumeDensityCandidate I.infinityDensity :=
  rfl

/-- On the finite Heisenberg chart, the selected-boundary formula source has
contact-density coefficient `4`. -/
theorem finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    I.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (some p)) = 4 :=
  rfl

/-- The selected-boundary formula source records the chosen compactification
density at infinity. -/
theorem infinity_contactVolumeDensity_eq :
    I.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (none : HeisenbergBoundaryPoint)) =
        I.infinityDensity :=
  rfl

/-- The selected-boundary formula source exposes that its chart is the
projectivized standard Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    I.chart_is_projectivized_standardLift :=
  I.chart_is_projectivized_standardLift_proof

/-- The selected-boundary formula source exposes that its cross-ratio channel
uses the standard Hermitian pairing. -/
theorem crossRatio_uses_standardPairing_readout :
    I.crossRatio_uses_standardPairing :=
  I.crossRatio_uses_standardPairing_proof

/-- The selected-boundary formula source exposes that its triple-product
channel uses the standard Hermitian pairing. -/
theorem tripleProduct_uses_standardPairing_readout :
    I.tripleProduct_uses_standardPairing :=
  I.tripleProduct_uses_standardPairing_proof

/-- The selected-boundary formula source exposes that its angular factor is
sourced from the standard boundary invariants. -/
theorem angularFactor_is_standardBoundaryInvariant_readout :
    I.angularFactor_is_standardBoundaryInvariant :=
  I.angularFactor_is_standardBoundaryInvariant_proof

/-- The selected-boundary formula source exposes that its contact-carrier
equivalence matches the stored standard contact-volume carrier. -/
theorem contactCarrierEquiv_matches_standardContactVolume_readout :
    I.contactCarrierEquiv_matches_standardContactVolume :=
  I.contactCarrierEquiv_matches_standardContactVolume_proof

/-- The selected-boundary formula source exposes the analytic contact-density
interpretation. -/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    I.contactDensity_is_theta_wedge_dtheta :=
  I.contactDensity_is_theta_wedge_dtheta_proof

/-- The boundary chart produced from the selected-boundary formula source uses
the standard Heisenberg cross-ratio readout. -/
theorem boundaryCrossRatio_eq_standard
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) :
    I.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      a b c d =
        standardHeisenbergBoundaryCrossRatioULift a b c d :=
  rfl

/-- The boundary chart produced from the selected-boundary formula source uses
the standard Heisenberg triple-product readout. -/
theorem boundaryTripleProduct_eq_standard
    (a b c : ULift.{u} HeisenbergBoundaryPoint) :
    I.toHeisenbergContactAngularSourceInput.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      a b c =
        standardHeisenbergBoundaryTripleProductULift a b c :=
  rfl

end SelectedHeisenbergContactAngularFormulaInput

/-- FPL-side target saying how Hermitian pair and triple invariants feed the
stored phase/contrast overlap package. -/
structure HermitianPhaseContrastBridge (P : ReproductionProblem.{u}) where
  overlap : NoFreeParameters.PhaseContrastOverlapData P
  hermitianPairModulusFeedsContrast : Prop
  hermitianTriplePhaseFeedsPhase : Prop
  normalizedOverlap_eq_hermitianReadout : Prop

namespace HermitianPhaseContrastBridge

variable {P : ReproductionProblem.{u}} (B : HermitianPhaseContrastBridge P)

/-- Access the FPL normalized overlap readout used by the Hermitian bridge. -/
def normalizedOverlap : P.Point -> P.Point -> Complex :=
  B.overlap.normalizedOverlap

end HermitianPhaseContrastBridge

/-- Selected-branch data that fills the FPL phase/contrast overlap package from
Hermitian pair and phase readouts.

This is stronger than the lightweight `HermitianPhaseContrastBridge`: it stores
the actual pair-modulus contrast readout, the pair phase readout, a triple-phase
witness type, and the pointwise equality identifying the FPL normalized overlap
with the Hermitian phase times the contrast profile.  The analytic CH2 kernel
proof should instantiate this structure for the selected branch. -/
structure SelectedBranchHermitianPhaseContrastData
    (P : ReproductionProblem.{u}) where
  overlap : NoFreeParameters.PhaseContrastOverlapData P
  hermitianPairModulus : P.Point -> P.Point -> ℝ
  hermitianPairPhase : P.Point -> P.Point -> Complex
  hermitianTriplePhaseWitness : Type u
  hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex
  triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness
  contrast_eq_pairModulus :
    ∀ z w : P.Point, overlap.contrast z w = hermitianPairModulus z w
  phase_eq_pairPhase :
    ∀ z w : P.Point, overlap.phase z w = hermitianPairPhase z w
  normalizedOverlap_eq_hermitianReadout :
    ∀ z w : P.Point,
      overlap.normalizedOverlap z w =
        hermitianPairPhase z w *
          overlap.contrastProfile (hermitianPairModulus z w)
  triplePhaseFeedsPhase : Prop
  triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase

namespace SelectedBranchHermitianPhaseContrastData

variable {P : ReproductionProblem.{u}}
  (D : SelectedBranchHermitianPhaseContrastData P)

/-- The selected-branch data fills the lightweight bridge object. -/
def toHermitianPhaseContrastBridge : HermitianPhaseContrastBridge P where
  overlap := D.overlap
  hermitianPairModulusFeedsContrast :=
    ∀ z w : P.Point, D.overlap.contrast z w = D.hermitianPairModulus z w
  hermitianTriplePhaseFeedsPhase := D.triplePhaseFeedsPhase
  normalizedOverlap_eq_hermitianReadout :=
    ∀ z w : P.Point,
      D.overlap.normalizedOverlap z w =
        D.hermitianPairPhase z w *
          D.overlap.contrastProfile (D.hermitianPairModulus z w)

/-- The filled bridge records that pair modulus supplies contrast. -/
theorem bridge_pairModulusFeedsContrast :
    D.toHermitianPhaseContrastBridge.hermitianPairModulusFeedsContrast :=
  D.contrast_eq_pairModulus

/-- The filled bridge records that triple phase supplies the phase channel. -/
theorem bridge_triplePhaseFeedsPhase :
    D.toHermitianPhaseContrastBridge.hermitianTriplePhaseFeedsPhase :=
  D.triplePhaseFeedsPhase_proof

/-- The filled bridge records the pointwise normalized-overlap equality from
the Hermitian readout. -/
theorem bridge_normalizedOverlap_eq_hermitianReadout :
    D.toHermitianPhaseContrastBridge.normalizedOverlap_eq_hermitianReadout :=
  D.normalizedOverlap_eq_hermitianReadout

/-- The selected branch data is compatible with the FPL phase/contrast
decomposition. -/
theorem phase_contrast_eq_from_hermitianReadout (z w : P.Point) :
    D.overlap.normalizedOverlap z w =
      D.hermitianPairPhase z w *
        D.overlap.contrastProfile (D.hermitianPairModulus z w) :=
  D.normalizedOverlap_eq_hermitianReadout z w

/-- The FPL stored contrast is exactly the Hermitian pair-modulus readout. -/
theorem contrast_eq_pairModulus_readout (z w : P.Point) :
    D.overlap.contrast z w = D.hermitianPairModulus z w :=
  D.contrast_eq_pairModulus z w

/-- The FPL stored phase is exactly the Hermitian pair-phase readout. -/
theorem phase_eq_pairPhase_readout (z w : P.Point) :
    D.overlap.phase z w = D.hermitianPairPhase z w :=
  D.phase_eq_pairPhase z w

/-- Selected-branch Hermitian phase/contrast data supplies the FPL
Euler-cancellation input for any chosen realized-branch predicate. -/
noncomputable def toEulerCancellationData
    (realizedBranch : P.Point -> P.Point -> Prop) :
    NoFreeParameters.EulerCancellationData P :=
  NoFreeParameters.EulerCancellationData.ofPhaseContrastOverlap
    D.overlap realizedBranch

/-- The FPL Euler defect vanishes once the selected Hermitian readout fills the
phase/contrast overlap package. -/
theorem euler_cancellation
    (realizedBranch : P.Point -> P.Point -> Prop) :
    (D.toEulerCancellationData realizedBranch).VanishesOnRealizedBranch :=
  (D.toEulerCancellationData realizedBranch).euler_cancellation

/-- Pointwise Euler cancellation on the realized branch. -/
theorem eulerDefect_eq_zero
    (realizedBranch : P.Point -> P.Point -> Prop)
    {z w : P.Point} (hBranch : realizedBranch z w) :
    (D.toEulerCancellationData realizedBranch).eulerDefect z w = 0 :=
  (D.toEulerCancellationData realizedBranch).eulerDefect_eq_zero hBranch

end SelectedBranchHermitianPhaseContrastData

/-- Closed-form selected-branch input for filling the Hermitian phase/contrast
bridge from the FPL Euclidean-ball Bergman power-law kernel.

The FPL corpus already supplies the closed-form kernel and a normalized-overlap
constructor from its nonzero diagonal.  This structure records the remaining
analytic formulas: the Hermitian pair-modulus readout, the Hermitian pair-phase
readout, the contrast profile, and the equality identifying the closed-form
normalized overlap with phase times contrast. -/
structure ClosedFormSelectedBranchPhaseContrastInput
    (P : ReproductionProblem.{u}) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  hermitianPairModulus : P.Point -> P.Point -> ℝ
  hermitianPairPhase : P.Point -> P.Point -> Complex
  hermitianTriplePhaseWitness : Type u
  hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex
  triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness
  contrastProfile : ℝ -> Complex
  normalizedOverlap_eq_hermitianReadout :
    ∀ z w : P.Point,
      (NoFreeParameters.KernelNormalizedOverlapData.ofClosedFormEuclideanBall
        closedForm).normalizedOverlap z w =
          hermitianPairPhase z w * contrastProfile (hermitianPairModulus z w)
  triplePhaseFeedsPhase : Prop
  triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase

namespace ClosedFormSelectedBranchPhaseContrastInput

variable {P : ReproductionProblem.{u}}
  (I : ClosedFormSelectedBranchPhaseContrastInput P)

/-- The kernel-normalized overlap package supplied by the FPL closed-form
Euclidean ball model. -/
noncomputable def kernelOverlapData :
    NoFreeParameters.KernelNormalizedOverlapData P :=
  NoFreeParameters.KernelNormalizedOverlapData.ofClosedFormEuclideanBall
    I.closedForm

/-- A theorem-facing holomorphic-overlap package using the closed-form
normalized overlap.

The certificate is intentionally only an algebraic placeholder at this stage;
the analytic holomorphy proof belongs to the later selected-kernel instance. -/
noncomputable def holomorphicOverlap :
    NoFreeParameters.HolomorphicNormalizedOverlapData P where
  normalizedOverlap := I.kernelOverlapData.normalizedOverlap
  holomorphicCertificate := P.Point -> P.Point
  certificate := fun z => z

/-- The phase/contrast decomposition determined by the supplied Hermitian
readout formulas. -/
noncomputable def phaseContrastOverlap :
    NoFreeParameters.PhaseContrastOverlapData P where
  holomorphicOverlap := I.holomorphicOverlap
  phase := I.hermitianPairPhase
  contrast := I.hermitianPairModulus
  contrastProfile := I.contrastProfile
  phase_contrast_eq := by
    intro z w
    exact I.normalizedOverlap_eq_hermitianReadout z w

/-- Closed-form selected-kernel data fills the selected-branch Hermitian
phase/contrast bridge. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P where
  overlap := I.phaseContrastOverlap
  hermitianPairModulus := I.hermitianPairModulus
  hermitianPairPhase := I.hermitianPairPhase
  hermitianTriplePhaseWitness := I.hermitianTriplePhaseWitness
  hermitianTriplePhase := I.hermitianTriplePhase
  triplePhaseWitness_nonempty := I.triplePhaseWitness_nonempty
  contrast_eq_pairModulus := by
    intro z w
    rfl
  phase_eq_pairPhase := by
    intro z w
    rfl
  normalizedOverlap_eq_hermitianReadout := by
    intro z w
    exact I.normalizedOverlap_eq_hermitianReadout z w
  triplePhaseFeedsPhase := I.triplePhaseFeedsPhase
  triplePhaseFeedsPhase_proof := I.triplePhaseFeedsPhase_proof

/-- The selected bridge uses the closed-form kernel-normalized overlap. -/
theorem selected_normalizedOverlap_eq_kernelOverlap
    (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.kernelOverlapData.normalizedOverlap z w :=
  rfl

/-- The closed-form normalized overlap used here is the FPL left-diagonal
kernel normalization. -/
theorem kernelOverlap_eq_kernel_div_diag (z w : P.Point) :
    I.kernelOverlapData.normalizedOverlap z w =
      P.Kernel z w / P.Kernel z z := by
  rfl

/-- The closed-form normalized overlap may equivalently be written using the
stored Euclidean model kernel. -/
theorem kernelOverlap_eq_modelKernel_div_diag (z w : P.Point) :
    I.kernelOverlapData.normalizedOverlap z w =
      I.closedForm.modelKernel z w / I.closedForm.modelKernel z z := by
  rw [kernelOverlap_eq_kernel_div_diag I z w]
  rw [I.closedForm.kernel_eq_model]

/-- The closed-form normalized overlap in explicit Euclidean ball coordinates. -/
theorem kernelOverlap_eq_closedFormBall (z w : P.Point) :
    I.kernelOverlapData.normalizedOverlap z w =
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        I.closedForm.dimension I.closedForm.exponent
        (I.closedForm.identify z) (I.closedForm.identify w) /
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        I.closedForm.dimension I.closedForm.exponent
        (I.closedForm.identify z) (I.closedForm.identify z) := by
  rw [kernelOverlap_eq_modelKernel_div_diag I z w]
  rfl

/-- The selected phase/contrast bridge inherits the explicit Euclidean
closed-form normalized-overlap formula. -/
theorem selected_normalizedOverlap_eq_closedFormBall (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        I.closedForm.dimension I.closedForm.exponent
        (I.closedForm.identify z) (I.closedForm.identify w) /
      BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
        I.closedForm.dimension I.closedForm.exponent
        (I.closedForm.identify z) (I.closedForm.identify z) := by
  rw [selected_normalizedOverlap_eq_kernelOverlap I z w]
  exact kernelOverlap_eq_closedFormBall I z w

/-- The closed-form kernel-normalized overlap is normalized on the left at the
Euclidean-ball center. -/
theorem kernelOverlap_center_left (w : P.Point) :
    I.kernelOverlapData.normalizedOverlap I.closedForm.center w = 1 :=
  NoFreeParameters.KernelNormalizedOverlapData.ofClosedFormEuclideanBall_normalizedOverlap_center_left
    I.closedForm w

/-- The selected Hermitian phase/contrast data inherits the center-left
normalization from the FPL closed-form kernel overlap. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.closedForm.center w = 1 :=
  I.kernelOverlap_center_left w

/-- Closed-form selected-kernel input supplies the FPL Euler-cancellation data
through the selected Hermitian phase/contrast bridge. -/
noncomputable def toEulerCancellationData
    (realizedBranch : P.Point -> P.Point -> Prop) :
    NoFreeParameters.EulerCancellationData P :=
  I.toSelectedBranchHermitianPhaseContrastData.toEulerCancellationData
    realizedBranch

/-- The closed-form selected-kernel bridge gives pointwise Euler cancellation
on the realized branch. -/
theorem eulerDefect_eq_zero
    (realizedBranch : P.Point -> P.Point -> Prop)
    {z w : P.Point} (hBranch : realizedBranch z w) :
    (I.toEulerCancellationData realizedBranch).eulerDefect z w = 0 :=
  (I.toSelectedBranchHermitianPhaseContrastData.eulerDefect_eq_zero
    realizedBranch hBranch)

end ClosedFormSelectedBranchPhaseContrastInput

/-- Canonical Hermitian pair base for the selected Euclidean ball model:
`B(z,w) = 1 - <z,w>`. -/
noncomputable def selectedBallHermitianPairBase
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) : Complex :=
  (1 : Complex) -
    BoundaryScalarObstruction.complexEuclideanBallHermitian
      D.dimension (D.identify z) (D.identify w)

/-- Canonical left diagonal base for the selected Euclidean ball model:
`D(z) = B(z,z)`. -/
noncomputable def selectedBallHermitianDiagonalBase
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) : Complex :=
  selectedBallHermitianPairBase D z z

/-- The selected-ball pair base is Hermitian: `B(w,z)=conj(B(z,w))`. -/
theorem selectedBallHermitianPairBase_conj_symm
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    selectedBallHermitianPairBase D w z =
      star (selectedBallHermitianPairBase D z w) := by
  have hPair :
      BoundaryScalarObstruction.complexEuclideanBallHermitian
          D.dimension (D.identify w) (D.identify z) =
        star
          (BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify z) (D.identify w)) :=
    BoundaryScalarObstruction.complexEuclideanBallHermitian_conj_symm
      D.dimension (D.identify z) (D.identify w)
  calc
    selectedBallHermitianPairBase D w z =
        (1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            D.dimension (D.identify w) (D.identify z) := rfl
    _ = (1 : Complex) -
          star
            (BoundaryScalarObstruction.complexEuclideanBallHermitian
              D.dimension (D.identify z) (D.identify w)) := by
      rw [hPair]
    _ = star (selectedBallHermitianPairBase D z w) := by
      simp [selectedBallHermitianPairBase, star_sub]

/-- The selected-ball pair base is normalized to `1` on the left at the
Euclidean closed-form center. -/
theorem selectedBallHermitianPairBase_center_left
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (w : P.Point) :
    selectedBallHermitianPairBase D D.center w = 1 := by
  simp [selectedBallHermitianPairBase]

/-- The selected-ball pair base is normalized to `1` on the right at the
Euclidean closed-form center. -/
theorem selectedBallHermitianPairBase_center_right
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    selectedBallHermitianPairBase D z D.center = 1 := by
  simp [selectedBallHermitianPairBase]

/-- The selected-ball diagonal base is normalized to `1` at the Euclidean
closed-form center. -/
theorem selectedBallHermitianDiagonalBase_center
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallHermitianDiagonalBase D D.center = 1 := by
  simp [selectedBallHermitianDiagonalBase,
    selectedBallHermitianPairBase_center_left]

/-- The selected-ball diagonal base is nonzero on the open Euclidean ball. -/
theorem selectedBallHermitianDiagonalBase_ne_zero
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    selectedBallHermitianDiagonalBase D z ≠ 0 := by
  unfold selectedBallHermitianDiagonalBase
  unfold selectedBallHermitianPairBase
  exact BoundaryScalarObstruction.complexEuclideanBall_one_sub_diag_ne_zero
    D.dimension (D.identify z)

/-- The selected-ball pair base is nonzero on the open Euclidean ball.

This removes one apparent source obligation from the selected-kernel package:
for open-ball points, Cauchy-Schwarz gives `|<z,w>| < 1`, hence
`1 - <z,w> != 0`. -/
theorem selectedBallHermitianPairBase_ne_zero
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    selectedBallHermitianPairBase D z w ≠ 0 := by
  unfold selectedBallHermitianPairBase
  have hle :
      ‖BoundaryScalarObstruction.complexEuclideanBallHermitian
          D.dimension (D.identify z) (D.identify w)‖ ≤
        ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ *
          ‖(D.identify w : Upstream.ComplexEuclideanSpace D.dimension)‖ := by
    simpa [BoundaryScalarObstruction.complexEuclideanBallHermitian,
      Upstream.complexEuclideanBallHermitian] using
      norm_inner_le_norm (𝕜 := Complex)
        (D.identify z : Upstream.ComplexEuclideanSpace D.dimension)
        (D.identify w : Upstream.ComplexEuclideanSpace D.dimension)
  have hz_lt :
      ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ < 1 :=
    (D.identify z).property
  have hw_le :
      ‖(D.identify w : Upstream.ComplexEuclideanSpace D.dimension)‖ ≤ 1 :=
    le_of_lt (D.identify w).property
  have hz_nonneg :
      0 ≤ ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ :=
    norm_nonneg _
  have hmul_lt :
      ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ *
          ‖(D.identify w : Upstream.ComplexEuclideanSpace D.dimension)‖ < 1 := by
    have hmul :
        ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ *
            ‖(D.identify w : Upstream.ComplexEuclideanSpace D.dimension)‖ <
          1 * 1 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        hz_lt hw_le hz_nonneg zero_lt_one
    simpa using hmul
  have hnorm_lt :
      ‖BoundaryScalarObstruction.complexEuclideanBallHermitian
          D.dimension (D.identify z) (D.identify w)‖ < 1 :=
    lt_of_le_of_lt hle hmul_lt
  intro hzero
  have hpair_eq_one :
      BoundaryScalarObstruction.complexEuclideanBallHermitian
          D.dimension (D.identify z) (D.identify w) = 1 :=
    (sub_eq_zero.mp hzero).symm
  rw [hpair_eq_one] at hnorm_lt
  norm_num at hnorm_lt

/-- Canonical real pair-modulus readout for the selected Euclidean ball:
`|B(z,w)|`. -/
noncomputable def selectedBallPairModulus
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) : ℝ :=
  ‖selectedBallHermitianPairBase D z w‖

/-- The canonical selected-ball pair modulus is positive on the selected open
Euclidean ball. -/
theorem selectedBallPairModulus_pos
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    0 < selectedBallPairModulus D z w := by
  unfold selectedBallPairModulus
  exact norm_pos_iff.mpr (selectedBallHermitianPairBase_ne_zero D z w)

/-- The canonical selected-ball pair modulus is nonzero. -/
theorem selectedBallPairModulus_ne_zero
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    selectedBallPairModulus D z w ≠ 0 :=
  ne_of_gt (selectedBallPairModulus_pos D z w)

/-- Canonical real left-radial readout for the selected Euclidean ball:
`|D(z)| = |B(z,z)|`. -/
noncomputable def selectedBallLeftRadialWeight
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) : ℝ :=
  ‖selectedBallHermitianDiagonalBase D z‖

/-- The canonical selected-ball left-radial readout is positive on the
selected open Euclidean ball. -/
theorem selectedBallLeftRadialWeight_pos
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    0 < selectedBallLeftRadialWeight D z := by
  unfold selectedBallLeftRadialWeight
  exact norm_pos_iff.mpr (selectedBallHermitianDiagonalBase_ne_zero D z)

/-- The canonical selected-ball left-radial readout is nonzero. -/
theorem selectedBallLeftRadialWeight_ne_zero
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    selectedBallLeftRadialWeight D z ≠ 0 :=
  ne_of_gt (selectedBallLeftRadialWeight_pos D z)

/-- The selected-ball diagonal base is the complex number associated to the
canonical positive real left-radial weight. -/
theorem selectedBallHermitianDiagonalBase_eq_leftRadialWeight_cast
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    selectedBallHermitianDiagonalBase D z =
      (selectedBallLeftRadialWeight D z : Complex) := by
  have hdiag :
      selectedBallHermitianDiagonalBase D z =
        ((1 -
          ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ ^ 2 : ℝ) :
            Complex) := by
    unfold selectedBallHermitianDiagonalBase
    unfold selectedBallHermitianPairBase
    rw [BoundaryScalarObstruction.complexEuclideanBallHermitian_diag_eq_norm_sq]
    norm_num
  have hnorm_lt :
      ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ < 1 :=
    (D.identify z).property
  have hnorm_nonneg :
      0 ≤ ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ :=
    norm_nonneg _
  have hsq_lt :
      ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ ^ 2 < 1 := by
    have hmul :
        ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ *
            ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ <
          1 * 1 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        hnorm_lt hnorm_lt.le hnorm_nonneg zero_lt_one
    simpa [pow_two] using hmul
  have hnonneg :
      0 ≤
        1 - ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ ^ 2 :=
    le_of_lt (sub_pos.mpr hsq_lt)
  rw [hdiag]
  unfold selectedBallLeftRadialWeight
  rw [hdiag]
  apply congrArg (fun r : ℝ => (r : Complex))
  change
    1 - ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ ^ 2 =
      ‖((1 -
        ‖(D.identify z : Upstream.ComplexEuclideanSpace D.dimension)‖ ^ 2 : ℝ) :
          Complex)‖
  exact (RCLike.norm_of_nonneg (K := Complex) hnonneg).symm

/-- Canonical left-normalized real contrast coordinate for the selected ball:
`|B(z,w)| / |D(z)|`. -/
noncomputable def selectedBallLeftNormalizedContrast
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) : ℝ :=
  selectedBallPairModulus D z w / selectedBallLeftRadialWeight D z

/-- Canonical unit pair-base readout `B(z,w)/|B(z,w)|`. -/
noncomputable def selectedBallUnitPairBase
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) : Complex :=
  selectedBallHermitianPairBase D z w /
    (selectedBallPairModulus D z w : Complex)

/-- Canonical pair-phase candidate: the unit pair-base raised to the selected
power-law exponent. -/
noncomputable def selectedBallPairPhase
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) : Complex :=
  selectedBallUnitPairBase D z w ^ (-(D.exponent : Int))

/-- Canonical power-law contrast profile candidate `r -> r^(-gamma)`. -/
noncomputable def selectedBallPowerContrastProfile
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (r : ℝ) : Complex :=
  (r : Complex) ^ (-(D.exponent : Int))

/-- Canonical Cartan-type triple product built from the selected-ball pair
base. -/
noncomputable def selectedBallCartanTripleProduct
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z₁ z₂ z₃ : P.Point) : Complex :=
  - selectedBallHermitianPairBase D z₁ z₂ *
      selectedBallHermitianPairBase D z₂ z₃ *
        selectedBallHermitianPairBase D z₃ z₁

/-- Reversing a selected-ball Cartan product conjugates it. -/
theorem selectedBallCartanTripleProduct_reverse_eq_star
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z₁ z₂ z₃ : P.Point) :
    selectedBallCartanTripleProduct D z₃ z₂ z₁ =
      star (selectedBallCartanTripleProduct D z₁ z₂ z₃) := by
  unfold selectedBallCartanTripleProduct
  rw [selectedBallHermitianPairBase_conj_symm D z₂ z₃]
  rw [selectedBallHermitianPairBase_conj_symm D z₁ z₂]
  rw [selectedBallHermitianPairBase_conj_symm D z₃ z₁]
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- Canonical left-normalized selected-ball power ratio:
`B(z,w)^(-gamma) / D(z)^(-gamma)`. -/
noncomputable def selectedBallLeftNormalizedPowerRatio
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) : Complex :=
  selectedBallHermitianPairBase D z w ^ (-(D.exponent : Int)) /
    selectedBallHermitianDiagonalBase D z ^ (-(D.exponent : Int))

/-- The natural selected-ball factorization statement attached to the
canonical pair modulus, unit pair phase, left-normalized contrast, and
power-law contrast profile.  This is intentionally a statement rather than a
claimed theorem here: proving it requires the real/complex absolute-value
calculus that the source theorem must supply. -/
def selectedBallNaturalFactorizationStatement
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Prop :=
  ∀ z w : P.Point,
    selectedBallLeftNormalizedPowerRatio D z w =
      selectedBallPairPhase D z w *
        selectedBallPowerContrastProfile D
          (selectedBallLeftNormalizedContrast D z w)

/-- The canonical selected-ball readouts satisfy the left-normalized
phase-times-contrast factorization. -/
theorem selectedBallNaturalFactorization
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallNaturalFactorizationStatement D := by
  intro z w
  unfold selectedBallLeftNormalizedPowerRatio
  unfold selectedBallPairPhase
  unfold selectedBallUnitPairBase
  unfold selectedBallPowerContrastProfile
  unfold selectedBallLeftNormalizedContrast
  rw [selectedBallHermitianDiagonalBase_eq_leftRadialWeight_cast D z]
  rw [Complex.ofReal_div]
  rw [← mul_zpow]
  have hPair :
      ((selectedBallPairModulus D z w : ℝ) : Complex) ≠ 0 := by
    exact_mod_cast selectedBallPairModulus_ne_zero D z w
  have hLeft :
      ((selectedBallLeftRadialWeight D z : ℝ) : Complex) ≠ 0 := by
    exact_mod_cast selectedBallLeftRadialWeight_ne_zero D z
  have hprod :
      selectedBallHermitianPairBase D z w /
          (selectedBallPairModulus D z w : Complex) *
        ((selectedBallPairModulus D z w : Complex) /
          (selectedBallLeftRadialWeight D z : Complex)) =
        selectedBallHermitianPairBase D z w /
          (selectedBallLeftRadialWeight D z : Complex) := by
    field_simp [hPair, hLeft]
  rw [hprod]
  rw [div_zpow]

/-- Readout label: the canonical selected-ball pair modulus is the norm of
the selected-ball pair base. -/
def selectedBallPairModulusIsAbsPairBaseStatement
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Prop :=
  ∀ z w : P.Point,
    selectedBallPairModulus D z w =
      ‖selectedBallHermitianPairBase D z w‖

/-- The canonical selected-ball pair modulus has its intended pair-base norm
readout. -/
theorem selectedBallPairModulusIsAbsPairBase
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallPairModulusIsAbsPairBaseStatement D := by
  intro z w
  rfl

/-- Readout label: the selected left-radial weight is the real positive
diagonal base, viewed in `Complex`. -/
def selectedBallLeftRadialWeightIsDiagonalBaseStatement
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Prop :=
  ∀ z : P.Point,
    selectedBallHermitianDiagonalBase D z =
      (selectedBallLeftRadialWeight D z : Complex)

/-- The canonical selected-ball left-radial weight is the diagonal base. -/
theorem selectedBallLeftRadialWeightIsDiagonalBase
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallLeftRadialWeightIsDiagonalBaseStatement D :=
  selectedBallHermitianDiagonalBase_eq_leftRadialWeight_cast D

/-- Readout label: the selected contrast packages the pair modulus divided by
the left-radial weight. -/
def selectedBallContrastCarriesPairAndLeftRadialStatement
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Prop :=
  ∀ z w : P.Point,
    selectedBallLeftNormalizedContrast D z w =
      selectedBallPairModulus D z w /
        selectedBallLeftRadialWeight D z

/-- The canonical selected-ball contrast has the intended left-normalized
pair/radial readout. -/
theorem selectedBallContrastCarriesPairAndLeftRadial
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallContrastCarriesPairAndLeftRadialStatement D := by
  intro z w
  rfl

/-- Readout label: the canonical selected-ball pair phase is the unit
pair-base raised to the selected power-law exponent. -/
def selectedBallPairPhaseIsUnitPairBasePowerStatement
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Prop :=
  ∀ z w : P.Point,
    selectedBallPairPhase D z w =
      selectedBallUnitPairBase D z w ^ (-(D.exponent : Int))

/-- The canonical selected-ball pair phase has the intended unit-base power
readout. -/
theorem selectedBallPairPhaseIsUnitPairBasePower
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallPairPhaseIsUnitPairBasePowerStatement D := by
  intro z w
  rfl

/-- Readout label: the selected contrast profile is the real contrast raised
to the selected power-law exponent after scalar extension to `Complex`. -/
def selectedBallContrastProfileIsPowerLawStatement
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Prop :=
  ∀ r : ℝ,
    selectedBallPowerContrastProfile D r =
      (r : Complex) ^ (-(D.exponent : Int))

/-- The canonical selected-ball contrast profile has the intended power-law
readout. -/
theorem selectedBallContrastProfileIsPowerLaw
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallContrastProfileIsPowerLawStatement D := by
  intro r
  rfl

/-- Canonical Cartan triple-witness carrier for the selected ball. -/
def selectedBallCartanTripleWitness
    {P : ReproductionProblem.{u}}
    (_D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Type u :=
  P.Point × P.Point × P.Point

/-- Canonical triple-phase readout induced by the selected-ball Cartan
product. -/
noncomputable def selectedBallCartanTriplePhase
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallCartanTripleWitness D -> Complex :=
  fun t => selectedBallCartanTripleProduct D t.1 t.2.1 t.2.2

/-- The canonical Cartan triple-witness carrier is nonempty because the
closed-form Euclidean ball supplies a center point. -/
theorem selectedBallCartanTripleWitness_nonempty
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Nonempty (selectedBallCartanTripleWitness D) :=
  ⟨(D.center, D.center, D.center)⟩

/-- Readout label: the canonical triple phase is the selected-ball Cartan
triple product. -/
def selectedBallTriplePhaseIsCartanProductStatement
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    Prop :=
  ∀ z₁ z₂ z₃ : P.Point,
    selectedBallCartanTriplePhase D (z₁, z₂, z₃) =
      selectedBallCartanTripleProduct D z₁ z₂ z₃

/-- The canonical triple-phase readout is the selected-ball Cartan product. -/
theorem selectedBallTriplePhaseIsCartanProduct
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    selectedBallTriplePhaseIsCartanProductStatement D := by
  intro z₁ z₂ z₃
  rfl

/-- The selected-ball left-normalized power ratio is normalized to `1` on the
diagonal. -/
theorem selectedBallLeftNormalizedPowerRatio_self
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    selectedBallLeftNormalizedPowerRatio D z z = 1 := by
  unfold selectedBallLeftNormalizedPowerRatio
  have hden :
      selectedBallHermitianDiagonalBase D z ^ (-(D.exponent : Int)) ≠ 0 :=
    zpow_ne_zero (-(D.exponent : Int))
      (selectedBallHermitianDiagonalBase_ne_zero D z)
  simpa [selectedBallHermitianDiagonalBase] using
    (div_self hden)

/-- The selected-ball left-normalized power ratio is normalized to `1` on the
left at the Euclidean closed-form center. -/
theorem selectedBallLeftNormalizedPowerRatio_center_left
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (w : P.Point) :
    selectedBallLeftNormalizedPowerRatio D D.center w = 1 := by
  simp [selectedBallLeftNormalizedPowerRatio,
    selectedBallHermitianPairBase_center_left,
    selectedBallHermitianDiagonalBase_center]

/-- The selected closed-form model kernel is the canonical pair base raised to
the selected power-law exponent. -/
theorem selectedBall_modelKernel_eq_pairBase_power
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    D.modelKernel z w =
      selectedBallHermitianPairBase D z w ^ (-(D.exponent : Int)) := by
  unfold BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.modelKernel
  unfold BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
  unfold BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
  rfl

/-- The selected closed-form model diagonal is the canonical diagonal base
raised to the same power-law exponent. -/
theorem selectedBall_modelKernel_diag_eq_diagonalBase_power
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    D.modelKernel z z =
      selectedBallHermitianDiagonalBase D z ^ (-(D.exponent : Int)) := by
  rw [selectedBall_modelKernel_eq_pairBase_power D z z]
  rfl

/-- The FPL closed-form normalized overlap is the canonical selected-ball
left-normalized power ratio. -/
theorem selectedBall_kernelOverlap_eq_leftNormalizedPowerRatio
    {P : ReproductionProblem.{u}}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z w : P.Point) :
    NoFreeParameters.KernelNormalizedOverlapData.normalizedOverlap
      (NoFreeParameters.KernelNormalizedOverlapData.ofClosedFormEuclideanBall D)
      z w =
        selectedBallLeftNormalizedPowerRatio D z w := by
  unfold NoFreeParameters.KernelNormalizedOverlapData.normalizedOverlap
  change P.Kernel z w / P.Kernel z z =
    selectedBallLeftNormalizedPowerRatio D z w
  rw [D.kernel_eq_model]
  rw [selectedBall_modelKernel_eq_pairBase_power D z w]
  rw [selectedBall_modelKernel_diag_eq_diagonalBase_power D z]
  rfl

/-- Hermitian split of the selected Euclidean-ball power-law overlap.

This is the sharper theorem-facing target for the selected-kernel gap.  The FPL
closed-form kernel is already
`(1 - <z,w>)^(-exponent)`; this structure names that Hermitian base factor,
its left-diagonal normalization, and the analytic split of the normalized
power-law ratio into pair phase times a contrast profile of pair modulus. -/
structure HermitianBallKernelSplitInput
    (P : ReproductionProblem.{u}) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  hermitianPairBase : P.Point -> P.Point -> Complex
  hermitianPairBase_eq_ball :
    ∀ z w : P.Point,
      hermitianPairBase z w =
        (1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify w)
  hermitianDiagonalBase : P.Point -> Complex
  hermitianDiagonalBase_eq_pairBase :
    ∀ z : P.Point, hermitianDiagonalBase z = hermitianPairBase z z
  hermitianPairModulus : P.Point -> P.Point -> ℝ
  hermitianPairPhase : P.Point -> P.Point -> Complex
  hermitianTriplePhaseWitness : Type u
  hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex
  triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness
  contrastProfile : ℝ -> Complex
  normalizedPowerLaw_eq_phase_contrast :
    ∀ z w : P.Point,
      hermitianPairBase z w ^ (-(closedForm.exponent : Int)) /
        hermitianDiagonalBase z ^ (-(closedForm.exponent : Int)) =
          hermitianPairPhase z w * contrastProfile (hermitianPairModulus z w)
  triplePhaseFeedsPhase : Prop
  triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase

namespace HermitianBallKernelSplitInput

variable {P : ReproductionProblem.{u}}
  (I : HermitianBallKernelSplitInput P)

/-- The closed-form model kernel is exactly the selected Hermitian base raised
to the FPL power-law exponent. -/
theorem modelKernel_eq_pairBase_power (z w : P.Point) :
    I.closedForm.modelKernel z w =
      I.hermitianPairBase z w ^ (-(I.closedForm.exponent : Int)) := by
  unfold BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.modelKernel
  unfold BoundaryScalarObstruction.pulledBackComplexEuclideanBallPowerLawKernel
  unfold BoundaryScalarObstruction.complexEuclideanBallBergmanPowerLawKernel
  rw [I.hermitianPairBase_eq_ball z w]

/-- The closed-form left diagonal is the Hermitian diagonal base raised to the
same FPL power-law exponent. -/
theorem modelKernel_diag_eq_diagonalBase_power (z : P.Point) :
    I.closedForm.modelKernel z z =
      I.hermitianDiagonalBase z ^ (-(I.closedForm.exponent : Int)) := by
  rw [modelKernel_eq_pairBase_power I z z]
  rw [I.hermitianDiagonalBase_eq_pairBase z]

/-- The FPL closed-form normalized overlap is the Hermitian power-law base
ratio attached to this split input. -/
theorem kernelOverlap_eq_pairBase_powerRatio (z w : P.Point) :
    (NoFreeParameters.KernelNormalizedOverlapData.ofClosedFormEuclideanBall
      I.closedForm).normalizedOverlap z w =
        I.hermitianPairBase z w ^ (-(I.closedForm.exponent : Int)) /
          I.hermitianDiagonalBase z ^ (-(I.closedForm.exponent : Int)) := by
  unfold NoFreeParameters.KernelNormalizedOverlapData.normalizedOverlap
  change P.Kernel z w / P.Kernel z z =
    I.hermitianPairBase z w ^ (-(I.closedForm.exponent : Int)) /
      I.hermitianDiagonalBase z ^ (-(I.closedForm.exponent : Int))
  rw [I.closedForm.kernel_eq_model]
  rw [modelKernel_eq_pairBase_power I z w]
  rw [modelKernel_diag_eq_diagonalBase_power I z]

/-- The Hermitian power-law split supplies the normalized-overlap equality
required by `ClosedFormSelectedBranchPhaseContrastInput`. -/
theorem kernelOverlap_eq_phase_contrast (z w : P.Point) :
    (NoFreeParameters.KernelNormalizedOverlapData.ofClosedFormEuclideanBall
      I.closedForm).normalizedOverlap z w =
        I.hermitianPairPhase z w *
          I.contrastProfile (I.hermitianPairModulus z w) := by
  rw [kernelOverlap_eq_pairBase_powerRatio I z w]
  exact I.normalizedPowerLaw_eq_phase_contrast z w

/-- A Hermitian split of the selected ball kernel fills the existing
closed-form phase/contrast input. -/
noncomputable def toClosedFormSelectedBranchPhaseContrastInput :
    ClosedFormSelectedBranchPhaseContrastInput P where
  closedForm := I.closedForm
  hermitianPairModulus := I.hermitianPairModulus
  hermitianPairPhase := I.hermitianPairPhase
  hermitianTriplePhaseWitness := I.hermitianTriplePhaseWitness
  hermitianTriplePhase := I.hermitianTriplePhase
  triplePhaseWitness_nonempty := I.triplePhaseWitness_nonempty
  contrastProfile := I.contrastProfile
  normalizedOverlap_eq_hermitianReadout := by
    intro z w
    exact kernelOverlap_eq_phase_contrast I z w
  triplePhaseFeedsPhase := I.triplePhaseFeedsPhase
  triplePhaseFeedsPhase_proof := I.triplePhaseFeedsPhase_proof

/-- A Hermitian split of the selected ball kernel directly fills the
selected-branch phase/contrast data. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P :=
  ClosedFormSelectedBranchPhaseContrastInput.toSelectedBranchHermitianPhaseContrastData
    I.toClosedFormSelectedBranchPhaseContrastInput

/-- The selected data produced from the Hermitian split has the same
normalized-overlap power-ratio formula. -/
theorem selected_normalizedOverlap_eq_pairBase_powerRatio (z w : P.Point) :
    (HermitianBallKernelSplitInput.toSelectedBranchHermitianPhaseContrastData
      I).overlap.normalizedOverlap z w =
      I.hermitianPairBase z w ^ (-(I.closedForm.exponent : Int)) /
        I.hermitianDiagonalBase z ^ (-(I.closedForm.exponent : Int)) := by
  exact kernelOverlap_eq_pairBase_powerRatio I z w

/-- The selected data produced from the Hermitian split satisfies the
phase-times-contrast formula. -/
theorem selected_normalizedOverlap_eq_phase_contrast (z w : P.Point) :
    (HermitianBallKernelSplitInput.toSelectedBranchHermitianPhaseContrastData
      I).overlap.normalizedOverlap z w =
      I.hermitianPairPhase z w *
        I.contrastProfile (I.hermitianPairModulus z w) := by
  exact kernelOverlap_eq_phase_contrast I z w

end HermitianBallKernelSplitInput

/-- Left-normalized selected-kernel split target.

The FPL overlap package currently normalizes by the left diagonal
`K z z`.  For the Euclidean-ball power law this produces the ratio
`B(z,w)^(-gamma) / B(z,z)^(-gamma)`.  A symmetric pair modulus alone does not
record the extra left-radial normalization.  This target therefore separates
the genuine pair-modulus readout from a left-radial readout and allows the FPL
single real contrast coordinate to package both.
-/
structure LeftNormalizedHermitianBallKernelSplitInput
    (P : ReproductionProblem.{u}) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  hermitianPairBase : P.Point -> P.Point -> Complex
  hermitianPairBase_eq_ball :
    ∀ z w : P.Point,
      hermitianPairBase z w =
        (1 : Complex) -
          BoundaryScalarObstruction.complexEuclideanBallHermitian
            closedForm.dimension (closedForm.identify z) (closedForm.identify w)
  hermitianDiagonalBase : P.Point -> Complex
  hermitianDiagonalBase_eq_pairBase :
    ∀ z : P.Point, hermitianDiagonalBase z = hermitianPairBase z z
  hermitianPairModulus : P.Point -> P.Point -> ℝ
  leftRadialWeight : P.Point -> ℝ
  selectedContrast : P.Point -> P.Point -> ℝ
  selectedContrastCarriesPairAndLeftRadial : Prop
  selectedContrastCarriesPairAndLeftRadial_proof :
    selectedContrastCarriesPairAndLeftRadial
  hermitianPairPhase : P.Point -> P.Point -> Complex
  hermitianTriplePhaseWitness : Type u
  hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex
  triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness
  contrastProfile : ℝ -> Complex
  normalizedPowerLaw_eq_phase_contrast :
    ∀ z w : P.Point,
      hermitianPairBase z w ^ (-(closedForm.exponent : Int)) /
        hermitianDiagonalBase z ^ (-(closedForm.exponent : Int)) =
          hermitianPairPhase z w * contrastProfile (selectedContrast z w)
  triplePhaseFeedsPhase : Prop
  triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase

namespace LeftNormalizedHermitianBallKernelSplitInput

variable {P : ReproductionProblem.{u}}
  (I : LeftNormalizedHermitianBallKernelSplitInput P)

/-- The selected contrast coordinate is required to carry both the Hermitian
pair modulus and the left-radial normalization introduced by FPL's left
diagonal overlap. -/
theorem selectedContrast_carries_pairAndLeftRadial :
    I.selectedContrastCarriesPairAndLeftRadial :=
  I.selectedContrastCarriesPairAndLeftRadial_proof

/-- Forget the left-radial bookkeeping to the existing Hermitian ball-kernel
split target by using the selected FPL contrast coordinate as the real contrast
argument. -/
noncomputable def toHermitianBallKernelSplitInput :
    HermitianBallKernelSplitInput P where
  closedForm := I.closedForm
  hermitianPairBase := I.hermitianPairBase
  hermitianPairBase_eq_ball := I.hermitianPairBase_eq_ball
  hermitianDiagonalBase := I.hermitianDiagonalBase
  hermitianDiagonalBase_eq_pairBase := I.hermitianDiagonalBase_eq_pairBase
  hermitianPairModulus := I.selectedContrast
  hermitianPairPhase := I.hermitianPairPhase
  hermitianTriplePhaseWitness := I.hermitianTriplePhaseWitness
  hermitianTriplePhase := I.hermitianTriplePhase
  triplePhaseWitness_nonempty := I.triplePhaseWitness_nonempty
  contrastProfile := I.contrastProfile
  normalizedPowerLaw_eq_phase_contrast :=
    I.normalizedPowerLaw_eq_phase_contrast
  triplePhaseFeedsPhase := I.triplePhaseFeedsPhase
  triplePhaseFeedsPhase_proof := I.triplePhaseFeedsPhase_proof

/-- The left-normalized source target fills the closed-form phase/contrast
input used by FPL. -/
noncomputable def toClosedFormSelectedBranchPhaseContrastInput :
    ClosedFormSelectedBranchPhaseContrastInput P :=
  HermitianBallKernelSplitInput.toClosedFormSelectedBranchPhaseContrastInput
    I.toHermitianBallKernelSplitInput

/-- The left-normalized source target fills selected-branch Hermitian
phase/contrast data. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P :=
  HermitianBallKernelSplitInput.toSelectedBranchHermitianPhaseContrastData
    I.toHermitianBallKernelSplitInput

/-- The selected data produced from the left-normalized split satisfies the
phase-times-contrast formula using the selected FPL contrast coordinate. -/
theorem selected_normalizedOverlap_eq_phase_contrast (z w : P.Point) :
    (LeftNormalizedHermitianBallKernelSplitInput.toSelectedBranchHermitianPhaseContrastData
      I).overlap.normalizedOverlap z w =
      I.hermitianPairPhase z w *
        I.contrastProfile (I.selectedContrast z w) :=
  HermitianBallKernelSplitInput.selected_normalizedOverlap_eq_phase_contrast
    I.toHermitianBallKernelSplitInput z w

end LeftNormalizedHermitianBallKernelSplitInput

/-- Formula-level input for the canonical selected-ball left-normalized split.

This source target removes two avoidable choices from
`LeftNormalizedHermitianBallKernelSplitInput`: the pair base is canonically
`1 - <z,w>` and the diagonal base is canonically `B(z,z)`.  The remaining
analytic obligation is exactly the phase-times-contrast factorization of the
canonical left-normalized power ratio, together with the triple-phase and
left-radial bookkeeping data needed by the response bridge. -/
structure SelectedBallLeftNormalizedFormulaInput
    (P : ReproductionProblem.{u}) where
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  hermitianPairModulus : P.Point -> P.Point -> ℝ
  leftRadialWeight : P.Point -> ℝ
  selectedContrast : P.Point -> P.Point -> ℝ
  selectedContrastCarriesPairAndLeftRadial : Prop
  selectedContrastCarriesPairAndLeftRadial_proof :
    selectedContrastCarriesPairAndLeftRadial
  hermitianPairPhase : P.Point -> P.Point -> Complex
  hermitianTriplePhaseWitness : Type u
  hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex
  triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness
  contrastProfile : ℝ -> Complex
  normalizedPowerRatio_eq_phase_contrast :
    ∀ z w : P.Point,
      selectedBallLeftNormalizedPowerRatio closedForm z w =
        hermitianPairPhase z w * contrastProfile (selectedContrast z w)
  triplePhaseFeedsPhase : Prop
  triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase

namespace SelectedBallLeftNormalizedFormulaInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedBallLeftNormalizedFormulaInput P)

/-- Canonical formula-level selected-ball input.

This constructor fixes the pair modulus, left-radial weight, selected contrast,
pair phase, and contrast profile to the checked canonical selected-ball
readouts.  The only remaining parameters are the proposition-valued bookkeeping
fields and the chosen triple-phase witness package. -/
noncomputable def ofCanonicalReadouts
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (selectedContrastCarriesPairAndLeftRadial : Prop)
    (selectedContrastCarriesPairAndLeftRadial_proof :
      selectedContrastCarriesPairAndLeftRadial)
    (hermitianTriplePhaseWitness : Type u)
    (hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex)
    (triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness)
    (triplePhaseFeedsPhase : Prop)
    (triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase) :
    SelectedBallLeftNormalizedFormulaInput P where
  closedForm := closedForm
  hermitianPairModulus := selectedBallPairModulus closedForm
  leftRadialWeight := selectedBallLeftRadialWeight closedForm
  selectedContrast := selectedBallLeftNormalizedContrast closedForm
  selectedContrastCarriesPairAndLeftRadial :=
    selectedContrastCarriesPairAndLeftRadial
  selectedContrastCarriesPairAndLeftRadial_proof :=
    selectedContrastCarriesPairAndLeftRadial_proof
  hermitianPairPhase := selectedBallPairPhase closedForm
  hermitianTriplePhaseWitness := hermitianTriplePhaseWitness
  hermitianTriplePhase := hermitianTriplePhase
  triplePhaseWitness_nonempty := triplePhaseWitness_nonempty
  contrastProfile := selectedBallPowerContrastProfile closedForm
  normalizedPowerRatio_eq_phase_contrast :=
    selectedBallNaturalFactorization closedForm
  triplePhaseFeedsPhase := triplePhaseFeedsPhase
  triplePhaseFeedsPhase_proof := triplePhaseFeedsPhase_proof

/-- Canonical formula-level selected-ball input with the Cartan triple witness
and all canonical proposition-valued labels fixed. -/
noncomputable def ofCanonicalCartanReadouts
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    SelectedBallLeftNormalizedFormulaInput P :=
  ofCanonicalReadouts
    closedForm
    (selectedBallContrastCarriesPairAndLeftRadialStatement closedForm)
    (selectedBallContrastCarriesPairAndLeftRadial closedForm)
    (selectedBallCartanTripleWitness closedForm)
    (selectedBallCartanTriplePhase closedForm)
    (selectedBallCartanTripleWitness_nonempty closedForm)
    (selectedBallTriplePhaseIsCartanProductStatement closedForm)
    (selectedBallTriplePhaseIsCartanProduct closedForm)

/-- Formula-level selected-ball input fills the full left-normalized kernel
source target. -/
noncomputable def toLeftNormalizedHermitianBallKernelSplitInput :
    LeftNormalizedHermitianBallKernelSplitInput P where
  closedForm := I.closedForm
  hermitianPairBase := selectedBallHermitianPairBase I.closedForm
  hermitianPairBase_eq_ball := by
    intro z w
    rfl
  hermitianDiagonalBase := selectedBallHermitianDiagonalBase I.closedForm
  hermitianDiagonalBase_eq_pairBase := by
    intro z
    rfl
  hermitianPairModulus := I.hermitianPairModulus
  leftRadialWeight := I.leftRadialWeight
  selectedContrast := I.selectedContrast
  selectedContrastCarriesPairAndLeftRadial :=
    I.selectedContrastCarriesPairAndLeftRadial
  selectedContrastCarriesPairAndLeftRadial_proof :=
    I.selectedContrastCarriesPairAndLeftRadial_proof
  hermitianPairPhase := I.hermitianPairPhase
  hermitianTriplePhaseWitness := I.hermitianTriplePhaseWitness
  hermitianTriplePhase := I.hermitianTriplePhase
  triplePhaseWitness_nonempty := I.triplePhaseWitness_nonempty
  contrastProfile := I.contrastProfile
  normalizedPowerLaw_eq_phase_contrast := by
    intro z w
    exact I.normalizedPowerRatio_eq_phase_contrast z w
  triplePhaseFeedsPhase := I.triplePhaseFeedsPhase
  triplePhaseFeedsPhase_proof := I.triplePhaseFeedsPhase_proof

/-- Formula-level selected-ball input fills selected-branch Hermitian
phase/contrast data. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P :=
  LeftNormalizedHermitianBallKernelSplitInput.toSelectedBranchHermitianPhaseContrastData
    I.toLeftNormalizedHermitianBallKernelSplitInput

/-- The selected phase/contrast data produced from the canonical formula input
uses the canonical left-normalized selected-ball power ratio. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    (SelectedBallLeftNormalizedFormulaInput.toSelectedBranchHermitianPhaseContrastData
      I).overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio I.closedForm z w := by
  exact HermitianBallKernelSplitInput.selected_normalizedOverlap_eq_pairBase_powerRatio
    (LeftNormalizedHermitianBallKernelSplitInput.toHermitianBallKernelSplitInput
      I.toLeftNormalizedHermitianBallKernelSplitInput) z w

/-- The selected phase/contrast normalized overlap is `1` on the diagonal. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    (SelectedBallLeftNormalizedFormulaInput.toSelectedBranchHermitianPhaseContrastData
      I).overlap.normalizedOverlap z z = 1 := by
  rw [selected_normalizedOverlap_eq_leftNormalizedPowerRatio I z z]
  exact selectedBallLeftNormalizedPowerRatio_self I.closedForm z

/-- The selected phase/contrast normalized overlap is `1` on the left at the
Euclidean closed-form center. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    (SelectedBallLeftNormalizedFormulaInput.toSelectedBranchHermitianPhaseContrastData
      I).overlap.normalizedOverlap I.closedForm.center w = 1 := by
  rw [selected_normalizedOverlap_eq_leftNormalizedPowerRatio I I.closedForm.center w]
  exact selectedBallLeftNormalizedPowerRatio_center_left I.closedForm w

/-- The selected phase/contrast data produced from the canonical formula input
satisfies the supplied phase-times-contrast factorization. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    (SelectedBallLeftNormalizedFormulaInput.toSelectedBranchHermitianPhaseContrastData
      I).overlap.normalizedOverlap z w =
      I.hermitianPairPhase z w *
        I.contrastProfile (I.selectedContrast z w) := by
  exact LeftNormalizedHermitianBallKernelSplitInput.selected_normalizedOverlap_eq_phase_contrast
    I.toLeftNormalizedHermitianBallKernelSplitInput z w

end SelectedBallLeftNormalizedFormulaInput

/-- Natural-source constraints for the selected-ball left-normalized split.

`SelectedBallLeftNormalizedFormulaInput` is the algebraic constructor target.
This wrapper records the intended analytic interpretation of that constructor:
the pair-modulus, left-radial, selected-contrast, pair-phase, contrast-profile,
and triple-phase fields are the natural ones coming from the selected ball
base `B(z,w)=1-<z,w>` and its left diagonal `D(z)=B(z,z)`.

The constraints are proposition-valued because the present algebraic file does
not import a real absolute-value/argument calculus for the complex ball.  They
prevent the source theorem from being silently replaced by a degenerate
factorization whose "phase" is just the entire normalized overlap. -/
structure NaturalSelectedBallLeftNormalizedSourceInput
    (P : ReproductionProblem.{u}) where
  formula : SelectedBallLeftNormalizedFormulaInput P
  pairModulus_is_abs_pairBase : Prop
  leftRadialWeight_is_diagonalBase : Prop
  selectedContrast_is_pairModulus_div_leftRadial : Prop
  pairPhase_is_unitPairBase_power : Prop
  contrastProfile_is_powerLaw : Prop
  triplePhase_is_cartanProduct : Prop
  naturalFactorizationUsesTheseReadouts : Prop
  pairModulus_is_abs_pairBase_proof :
    pairModulus_is_abs_pairBase
  leftRadialWeight_is_diagonalBase_proof :
    leftRadialWeight_is_diagonalBase
  selectedContrast_is_pairModulus_div_leftRadial_proof :
    selectedContrast_is_pairModulus_div_leftRadial
  pairPhase_is_unitPairBase_power_proof :
    pairPhase_is_unitPairBase_power
  contrastProfile_is_powerLaw_proof :
    contrastProfile_is_powerLaw
  triplePhase_is_cartanProduct_proof :
    triplePhase_is_cartanProduct
  naturalFactorizationUsesTheseReadouts_proof :
    naturalFactorizationUsesTheseReadouts

namespace NaturalSelectedBallLeftNormalizedSourceInput

variable {P : ReproductionProblem.{u}}
  (I : NaturalSelectedBallLeftNormalizedSourceInput P)

/-- Forget natural-source constraints to the formula-level constructor target. -/
def toSelectedBallLeftNormalizedFormulaInput :
    SelectedBallLeftNormalizedFormulaInput P :=
  I.formula

/-- Natural-source constraints fill the full left-normalized kernel split via
the formula-level constructor. -/
noncomputable def toLeftNormalizedHermitianBallKernelSplitInput :
    LeftNormalizedHermitianBallKernelSplitInput P :=
  I.formula.toLeftNormalizedHermitianBallKernelSplitInput

/-- Natural-source constraints still expose selected-branch phase/contrast
data. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P :=
  I.formula.toSelectedBranchHermitianPhaseContrastData

/-- The natural source uses nonzero selected-ball pair bases. -/
theorem pairBase_ne_zero (z w : P.Point) :
    selectedBallHermitianPairBase I.formula.closedForm z w ≠ 0 :=
  selectedBallHermitianPairBase_ne_zero I.formula.closedForm z w

/-- The natural source uses nonzero selected-ball diagonal bases. -/
theorem diagonalBase_ne_zero (z : P.Point) :
    selectedBallHermitianDiagonalBase I.formula.closedForm z ≠ 0 :=
  selectedBallHermitianDiagonalBase_ne_zero I.formula.closedForm z

/-- The natural source explicitly identifies pair modulus with the modulus of
the selected-ball pair base. -/
theorem pairModulus_is_abs_pairBase_readout :
    I.pairModulus_is_abs_pairBase :=
  I.pairModulus_is_abs_pairBase_proof

/-- The natural source explicitly identifies the left radial weight with the
selected-ball diagonal base. -/
theorem leftRadialWeight_is_diagonalBase_readout :
    I.leftRadialWeight_is_diagonalBase :=
  I.leftRadialWeight_is_diagonalBase_proof

/-- The natural source explicitly identifies selected contrast with the
pair-modulus divided by the left radial weight. -/
theorem selectedContrast_is_pairModulus_div_leftRadial_readout :
    I.selectedContrast_is_pairModulus_div_leftRadial :=
  I.selectedContrast_is_pairModulus_div_leftRadial_proof

/-- The natural source explicitly identifies pair phase with the unit pair-base
power. -/
theorem pairPhase_is_unitPairBase_power_readout :
    I.pairPhase_is_unitPairBase_power :=
  I.pairPhase_is_unitPairBase_power_proof

/-- The natural source explicitly identifies the contrast profile with the
selected power-law profile. -/
theorem contrastProfile_is_powerLaw_readout :
    I.contrastProfile_is_powerLaw :=
  I.contrastProfile_is_powerLaw_proof

/-- The natural source explicitly identifies triple phase with the Cartan-type
selected-ball triple product. -/
theorem triplePhase_is_cartanProduct_readout :
    I.triplePhase_is_cartanProduct :=
  I.triplePhase_is_cartanProduct_proof

/-- The natural source records that the factorization uses the named natural
readouts rather than an opaque replacement split. -/
theorem naturalFactorizationUsesTheseReadouts_readout :
    I.naturalFactorizationUsesTheseReadouts :=
  I.naturalFactorizationUsesTheseReadouts_proof

/-- Natural selected-kernel data exposes the canonical left-normalized
power-ratio formula. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio I.formula.closedForm z w :=
  I.formula.selected_normalizedOverlap_eq_leftNormalizedPowerRatio z w

/-- Natural selected-kernel data has diagonal normalized overlap `1`. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z z = 1 :=
  I.formula.selected_normalizedOverlap_self z

/-- Natural selected-kernel data has normalized overlap `1` on the left at the
Euclidean closed-form center. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.formula.closedForm.center w = 1 :=
  I.formula.selected_normalizedOverlap_center_left w

/-- The natural source gives the same phase-times-contrast equality as the
underlying formula input. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.formula.hermitianPairPhase z w *
        I.formula.contrastProfile (I.formula.selectedContrast z w) :=
  I.formula.selected_normalizedOverlap_eq_phase_contrast z w

end NaturalSelectedBallLeftNormalizedSourceInput

/-- Provenance-aware selected-ball kernel source.

`NaturalSelectedBallLeftNormalizedSourceInput` prevents degenerate
phase/contrast readouts.  This wrapper adds the selected-branch requirement:
the closed-form Euclidean-ball model used by that natural source must be the
same kernel branch selected by the FPL boundary/global Bergman power-law
provenance. -/
structure ProvenancedSelectedBallLeftNormalizedSourceInput
    (P : ReproductionProblem.{u}) where
  naturalSource : NaturalSelectedBallLeftNormalizedSourceInput P
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  closedForm_modelKernel_eq_boundaryPowerLaw :
    naturalSource.formula.closedForm.modelKernel =
      provenance.boundaryModel.powerLaw.modelKernel
  closedForm_exponent_eq_boundaryPowerLaw :
    naturalSource.formula.closedForm.exponent =
      provenance.boundaryModel.powerLaw.exponent
  closedForm_dimension_eq_selectedComplexDimension :
    naturalSource.formula.closedForm.dimension =
      provenance.canonical.globalIdentification.curvature.complexDimension

namespace ProvenancedSelectedBallLeftNormalizedSourceInput

variable {P : ReproductionProblem.{u}}
  (I : ProvenancedSelectedBallLeftNormalizedSourceInput.{u, v} P)

/-- Extensionality for FPL boundary power-law kernel packages, ignoring proof
fields by proof irrelevance once the exponent and model kernel agree. -/
theorem boundaryPowerLawKernelData_ext
    {D E : BoundaryScalarObstruction.BoundaryPowerLawKernelData P}
    (hExponent : D.exponent = E.exponent)
    (hModelKernel : D.modelKernel = E.modelKernel) :
    D = E := by
  cases D with
  | mk exponent exponent_ne_zero modelKernel kernel_eq_model =>
    cases E with
    | mk exponent' exponent_ne_zero' modelKernel' kernel_eq_model' =>
      cases hExponent
      cases hModelKernel
      simp

/-- Forget selected-branch provenance to the natural selected-kernel source. -/
def toNaturalSelectedBallLeftNormalizedSourceInput :
    NaturalSelectedBallLeftNormalizedSourceInput P :=
  I.naturalSource

/-- Forget selected-branch provenance to the formula-level selected-kernel
source. -/
def toSelectedBallLeftNormalizedFormulaInput :
    SelectedBallLeftNormalizedFormulaInput P :=
  I.naturalSource.toSelectedBallLeftNormalizedFormulaInput

/-- Provenance-aware selected-kernel data still fills the left-normalized
kernel split target. -/
noncomputable def toLeftNormalizedHermitianBallKernelSplitInput :
    LeftNormalizedHermitianBallKernelSplitInput P :=
  I.naturalSource.toLeftNormalizedHermitianBallKernelSplitInput

/-- Provenance-aware selected-kernel data still exposes selected-branch
phase/contrast data. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P :=
  I.naturalSource.toSelectedBranchHermitianPhaseContrastData

/-- The closed-form model kernel used by the natural selected-kernel source is
the selected FPL boundary power-law model kernel. -/
theorem closedForm_modelKernel_matches_boundaryPowerLaw :
    I.naturalSource.formula.closedForm.modelKernel =
      I.provenance.boundaryModel.powerLaw.modelKernel :=
  I.closedForm_modelKernel_eq_boundaryPowerLaw

/-- The closed-form exponent used by the natural selected-kernel source is the
selected FPL boundary power-law exponent. -/
theorem closedForm_exponent_matches_boundaryPowerLaw :
    I.naturalSource.formula.closedForm.exponent =
      I.provenance.boundaryModel.powerLaw.exponent :=
  I.closedForm_exponent_eq_boundaryPowerLaw

/-- The closed-form Euclidean ball dimension used by the natural
selected-kernel source is the selected FPL branch's canonical complex
dimension. -/
theorem closedForm_dimension_matches_selectedComplexDimension :
    I.naturalSource.formula.closedForm.dimension =
      I.provenance.canonical.globalIdentification.curvature.complexDimension :=
  I.closedForm_dimension_eq_selectedComplexDimension

/-- The closed-form Euclidean ball used by the natural selected-kernel source
has complex dimension two. -/
theorem closedForm_dimension_eq_two :
    I.naturalSource.formula.closedForm.dimension = 2 := by
  rw [I.closedForm_dimension_matches_selectedComplexDimension]
  exact FPLSelectedCH2BranchProvenance.canonical_complexDimension_eq_two
    I.provenance

/-- The closed-form model kernel used by the natural selected-kernel source is
also the selected global Bergman power-law model kernel. -/
theorem closedForm_modelKernel_matches_globalPowerLaw :
    I.naturalSource.formula.closedForm.modelKernel =
      (FPLSelectedCH2BranchProvenance.globalPowerLaw I.provenance).powerLaw.modelKernel := by
  calc
    I.naturalSource.formula.closedForm.modelKernel =
        I.provenance.boundaryModel.powerLaw.modelKernel :=
      I.closedForm_modelKernel_eq_boundaryPowerLaw
    _ = (FPLSelectedCH2BranchProvenance.globalPowerLaw I.provenance).powerLaw.modelKernel :=
      FPLSelectedCH2BranchProvenance.boundaryPowerLaw_modelKernel_eq_globalPowerLaw_modelKernel
        I.provenance

/-- The provenance-aware source inherits the selected boundary power-law
kernel equality with the reproduction kernel. -/
theorem selectedBoundaryPowerLaw_kernel_eq :
    P.Kernel = I.provenance.boundaryModel.powerLaw.modelKernel :=
  FPLSelectedCH2BranchProvenance.boundaryPowerLaw_kernel_eq
    I.provenance

/-- The provenanced selected-kernel source packages its closed-form Euclidean
ball kernel data as exactly the selected FPL boundary power-law package. -/
theorem closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw :
    I.naturalSource.formula.closedForm.toBoundaryPowerLawKernelData =
      I.provenance.boundaryModel.powerLaw := by
  exact boundaryPowerLawKernelData_ext
    I.closedForm_exponent_eq_boundaryPowerLaw
    I.closedForm_modelKernel_eq_boundaryPowerLaw

/-- The closed-form kernel in the natural selected-kernel source agrees with
the reproduction kernel. -/
theorem closedForm_kernel_eq_model :
    P.Kernel = I.naturalSource.formula.closedForm.modelKernel :=
  I.naturalSource.formula.closedForm.kernel_eq_model

/-- The provenance-aware source exposes the nonzero selected closed-form
exponent. -/
theorem closedForm_exponent_ne_zero :
    I.naturalSource.formula.closedForm.exponent ≠ 0 :=
  I.naturalSource.formula.closedForm.exponent_ne_zero

/-- The provenance-aware source exposes the nonzero selected boundary
power-law exponent. -/
theorem boundaryPowerLaw_exponent_ne_zero :
    I.provenance.boundaryModel.powerLaw.exponent ≠ 0 :=
  FPLSelectedCH2BranchProvenance.boundaryPowerLaw_exponent_ne_zero
    I.provenance

/-- Provenance-aware selected-kernel data gives the same phase-times-contrast
equality as its natural source. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.naturalSource.formula.hermitianPairPhase z w *
        I.naturalSource.formula.contrastProfile
          (I.naturalSource.formula.selectedContrast z w) :=
  I.naturalSource.selected_normalizedOverlap_eq_phase_contrast z w

/-- Provenance-aware selected-kernel data exposes the canonical
left-normalized power-ratio formula. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio I.naturalSource.formula.closedForm z w :=
  I.naturalSource.selected_normalizedOverlap_eq_leftNormalizedPowerRatio z w

/-- Provenance-aware selected-kernel data has diagonal normalized overlap `1`.
-/
theorem selected_normalizedOverlap_self (z : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z z = 1 :=
  I.naturalSource.selected_normalizedOverlap_self z

/-- Provenance-aware selected-kernel data has normalized overlap `1` on the
left at the Euclidean closed-form center. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.naturalSource.formula.closedForm.center w = 1 :=
  I.naturalSource.selected_normalizedOverlap_center_left w

end ProvenancedSelectedBallLeftNormalizedSourceInput

/-- Branch-level selected-ball kernel formula source.

This is the preferred source-theorem shape for the selected-kernel side.  It
takes one selected FPL branch provenance, a closed-form Euclidean ball kernel,
the canonical left-normalized phase/contrast readouts, and the natural-readout
identifications.  It then constructs the already checked natural and
provenance-aware selected-kernel source packages.

The diagonal and pair-base nonvanishing requirements are filled automatically from the
selected Euclidean-ball open-unit condition and Cauchy-Schwarz. -/
structure SelectedBallLeftNormalizedBranchFormulaInput
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  closedForm :
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P
  closedForm_modelKernel_eq_boundaryPowerLaw :
    closedForm.modelKernel =
      provenance.boundaryModel.powerLaw.modelKernel
  closedForm_exponent_eq_boundaryPowerLaw :
    closedForm.exponent =
      provenance.boundaryModel.powerLaw.exponent
  closedForm_dimension_eq_selectedComplexDimension :
    closedForm.dimension =
      provenance.canonical.globalIdentification.curvature.complexDimension
  hermitianPairModulus : P.Point -> P.Point -> ℝ
  leftRadialWeight : P.Point -> ℝ
  selectedContrast : P.Point -> P.Point -> ℝ
  selectedContrastCarriesPairAndLeftRadial : Prop
  selectedContrastCarriesPairAndLeftRadial_proof :
    selectedContrastCarriesPairAndLeftRadial
  hermitianPairPhase : P.Point -> P.Point -> Complex
  hermitianTriplePhaseWitness : Type u
  hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex
  triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness
  contrastProfile : ℝ -> Complex
  normalizedPowerRatio_eq_phase_contrast :
    ∀ z w : P.Point,
      selectedBallLeftNormalizedPowerRatio closedForm z w =
        hermitianPairPhase z w * contrastProfile (selectedContrast z w)
  triplePhaseFeedsPhase : Prop
  triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase
  pairModulus_is_abs_pairBase : Prop
  leftRadialWeight_is_diagonalBase : Prop
  selectedContrast_is_pairModulus_div_leftRadial : Prop
  pairPhase_is_unitPairBase_power : Prop
  contrastProfile_is_powerLaw : Prop
  triplePhase_is_cartanProduct : Prop
  naturalFactorizationUsesTheseReadouts : Prop
  pairModulus_is_abs_pairBase_proof :
    pairModulus_is_abs_pairBase
  leftRadialWeight_is_diagonalBase_proof :
    leftRadialWeight_is_diagonalBase
  selectedContrast_is_pairModulus_div_leftRadial_proof :
    selectedContrast_is_pairModulus_div_leftRadial
  pairPhase_is_unitPairBase_power_proof :
    pairPhase_is_unitPairBase_power
  contrastProfile_is_powerLaw_proof :
    contrastProfile_is_powerLaw
  triplePhase_is_cartanProduct_proof :
    triplePhase_is_cartanProduct
  naturalFactorizationUsesTheseReadouts_proof :
    naturalFactorizationUsesTheseReadouts

namespace SelectedBallLeftNormalizedBranchFormulaInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P)

/-- Branch-level selected-kernel source with canonical selected-ball readouts.

This constructor fixes the branch-level pair modulus, left-radial weight,
selected contrast, pair phase, contrast profile, and natural factorization to
the checked canonical selected-ball formulas.  The remaining inputs are the
selected FPL provenance equalities, the proposition-valued natural-readout
labels, and the chosen triple-phase witness package. -/
noncomputable def ofCanonicalReadouts
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_modelKernel_eq_boundaryPowerLaw :
      closedForm.modelKernel =
        provenance.boundaryModel.powerLaw.modelKernel)
    (closedForm_exponent_eq_boundaryPowerLaw :
      closedForm.exponent =
        provenance.boundaryModel.powerLaw.exponent)
    (closedForm_dimension_eq_selectedComplexDimension :
      closedForm.dimension =
        provenance.canonical.globalIdentification.curvature.complexDimension)
    (selectedContrastCarriesPairAndLeftRadial : Prop)
    (selectedContrastCarriesPairAndLeftRadial_proof :
      selectedContrastCarriesPairAndLeftRadial)
    (hermitianTriplePhaseWitness : Type u)
    (hermitianTriplePhase : hermitianTriplePhaseWitness -> Complex)
    (triplePhaseWitness_nonempty : Nonempty hermitianTriplePhaseWitness)
    (triplePhaseFeedsPhase : Prop)
    (triplePhaseFeedsPhase_proof : triplePhaseFeedsPhase)
    (pairModulus_is_abs_pairBase : Prop)
    (leftRadialWeight_is_diagonalBase : Prop)
    (selectedContrast_is_pairModulus_div_leftRadial : Prop)
    (pairPhase_is_unitPairBase_power : Prop)
    (contrastProfile_is_powerLaw : Prop)
    (triplePhase_is_cartanProduct : Prop)
    (naturalFactorizationUsesTheseReadouts : Prop)
    (pairModulus_is_abs_pairBase_proof :
      pairModulus_is_abs_pairBase)
    (leftRadialWeight_is_diagonalBase_proof :
      leftRadialWeight_is_diagonalBase)
    (selectedContrast_is_pairModulus_div_leftRadial_proof :
      selectedContrast_is_pairModulus_div_leftRadial)
    (pairPhase_is_unitPairBase_power_proof :
      pairPhase_is_unitPairBase_power)
    (contrastProfile_is_powerLaw_proof :
      contrastProfile_is_powerLaw)
    (triplePhase_is_cartanProduct_proof :
      triplePhase_is_cartanProduct)
    (naturalFactorizationUsesTheseReadouts_proof :
      naturalFactorizationUsesTheseReadouts) :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P where
  provenance := provenance
  closedForm := closedForm
  closedForm_modelKernel_eq_boundaryPowerLaw :=
    closedForm_modelKernel_eq_boundaryPowerLaw
  closedForm_exponent_eq_boundaryPowerLaw :=
    closedForm_exponent_eq_boundaryPowerLaw
  closedForm_dimension_eq_selectedComplexDimension :=
    closedForm_dimension_eq_selectedComplexDimension
  hermitianPairModulus := selectedBallPairModulus closedForm
  leftRadialWeight := selectedBallLeftRadialWeight closedForm
  selectedContrast := selectedBallLeftNormalizedContrast closedForm
  selectedContrastCarriesPairAndLeftRadial :=
    selectedContrastCarriesPairAndLeftRadial
  selectedContrastCarriesPairAndLeftRadial_proof :=
    selectedContrastCarriesPairAndLeftRadial_proof
  hermitianPairPhase := selectedBallPairPhase closedForm
  hermitianTriplePhaseWitness := hermitianTriplePhaseWitness
  hermitianTriplePhase := hermitianTriplePhase
  triplePhaseWitness_nonempty := triplePhaseWitness_nonempty
  contrastProfile := selectedBallPowerContrastProfile closedForm
  normalizedPowerRatio_eq_phase_contrast :=
    selectedBallNaturalFactorization closedForm
  triplePhaseFeedsPhase := triplePhaseFeedsPhase
  triplePhaseFeedsPhase_proof := triplePhaseFeedsPhase_proof
  pairModulus_is_abs_pairBase := pairModulus_is_abs_pairBase
  leftRadialWeight_is_diagonalBase := leftRadialWeight_is_diagonalBase
  selectedContrast_is_pairModulus_div_leftRadial :=
    selectedContrast_is_pairModulus_div_leftRadial
  pairPhase_is_unitPairBase_power := pairPhase_is_unitPairBase_power
  contrastProfile_is_powerLaw := contrastProfile_is_powerLaw
  triplePhase_is_cartanProduct := triplePhase_is_cartanProduct
  naturalFactorizationUsesTheseReadouts :=
    naturalFactorizationUsesTheseReadouts
  pairModulus_is_abs_pairBase_proof :=
    pairModulus_is_abs_pairBase_proof
  leftRadialWeight_is_diagonalBase_proof :=
    leftRadialWeight_is_diagonalBase_proof
  selectedContrast_is_pairModulus_div_leftRadial_proof :=
    selectedContrast_is_pairModulus_div_leftRadial_proof
  pairPhase_is_unitPairBase_power_proof :=
    pairPhase_is_unitPairBase_power_proof
  contrastProfile_is_powerLaw_proof :=
    contrastProfile_is_powerLaw_proof
  triplePhase_is_cartanProduct_proof :=
    triplePhase_is_cartanProduct_proof
  naturalFactorizationUsesTheseReadouts_proof :=
    naturalFactorizationUsesTheseReadouts_proof

/-- Branch-level selected-kernel source with canonical readout labels and the
canonical Cartan triple witness fixed.

After this constructor, the selected-kernel source theorem only has to supply
the selected FPL provenance object and the three equalities identifying the
closed-form Euclidean-ball kernel, exponent, and dimension with that selected
branch. -/
noncomputable def ofCanonicalCartanReadouts
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_modelKernel_eq_boundaryPowerLaw :
      closedForm.modelKernel =
        provenance.boundaryModel.powerLaw.modelKernel)
    (closedForm_exponent_eq_boundaryPowerLaw :
      closedForm.exponent =
        provenance.boundaryModel.powerLaw.exponent)
    (closedForm_dimension_eq_selectedComplexDimension :
      closedForm.dimension =
        provenance.canonical.globalIdentification.curvature.complexDimension) :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P :=
  ofCanonicalReadouts
    provenance
    closedForm
    closedForm_modelKernel_eq_boundaryPowerLaw
    closedForm_exponent_eq_boundaryPowerLaw
    closedForm_dimension_eq_selectedComplexDimension
    (selectedBallContrastCarriesPairAndLeftRadialStatement closedForm)
    (selectedBallContrastCarriesPairAndLeftRadial closedForm)
    (selectedBallCartanTripleWitness closedForm)
    (selectedBallCartanTriplePhase closedForm)
    (selectedBallCartanTripleWitness_nonempty closedForm)
    (selectedBallTriplePhaseIsCartanProductStatement closedForm)
    (selectedBallTriplePhaseIsCartanProduct closedForm)
    (selectedBallPairModulusIsAbsPairBaseStatement closedForm)
    (selectedBallLeftRadialWeightIsDiagonalBaseStatement closedForm)
    (selectedBallContrastCarriesPairAndLeftRadialStatement closedForm)
    (selectedBallPairPhaseIsUnitPairBasePowerStatement closedForm)
    (selectedBallContrastProfileIsPowerLawStatement closedForm)
    (selectedBallTriplePhaseIsCartanProductStatement closedForm)
    (selectedBallNaturalFactorizationStatement closedForm)
    (selectedBallPairModulusIsAbsPairBase closedForm)
    (selectedBallLeftRadialWeightIsDiagonalBase closedForm)
    (selectedBallContrastCarriesPairAndLeftRadial closedForm)
    (selectedBallPairPhaseIsUnitPairBasePower closedForm)
    (selectedBallContrastProfileIsPowerLaw closedForm)
    (selectedBallTriplePhaseIsCartanProduct closedForm)
    (selectedBallNaturalFactorization closedForm)

/-- If a closed-form Euclidean ball package produces the selected FPL boundary
Bergman model, then its model kernel is the selected boundary power-law model
kernel. -/
theorem closedForm_modelKernel_eq_boundaryPowerLaw_of_boundaryModel_eq
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_boundaryModel_eq_selected :
      closedForm.toBoundaryBergmanPowerLawModel
        provenance.boundaryModel.standardContactResidue
        provenance.boundaryModel.standardContactResidue_standard
        provenance.boundaryModel.deformationConstant =
          provenance.boundaryModel) :
    closedForm.modelKernel =
      provenance.boundaryModel.powerLaw.modelKernel := by
  rw [← closedForm_boundaryModel_eq_selected]
  rfl

/-- If a closed-form Euclidean ball package produces the selected FPL boundary
Bergman model, then its exponent is the selected boundary power-law exponent. -/
theorem closedForm_exponent_eq_boundaryPowerLaw_of_boundaryModel_eq
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_boundaryModel_eq_selected :
      closedForm.toBoundaryBergmanPowerLawModel
        provenance.boundaryModel.standardContactResidue
        provenance.boundaryModel.standardContactResidue_standard
        provenance.boundaryModel.deformationConstant =
          provenance.boundaryModel) :
    closedForm.exponent =
      provenance.boundaryModel.powerLaw.exponent := by
  rw [← closedForm_boundaryModel_eq_selected]
  rfl

/-- A closed-form Euclidean ball of dimension two has the selected FPL branch's
canonical complex dimension. -/
theorem closedForm_dimension_eq_selectedComplexDimension_of_dimension_eq_two
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_dimension_eq_two : closedForm.dimension = 2) :
    closedForm.dimension =
      provenance.canonical.globalIdentification.curvature.complexDimension := by
  rw [closedForm_dimension_eq_two]
  rw [FPLSelectedCH2BranchProvenance.canonical_complexDimension_eq_two
    provenance]

/-- If a closed-form Euclidean ball package has the selected FPL boundary
power-law kernel data, then its model kernel is the selected boundary
power-law model kernel. -/
theorem closedForm_modelKernel_eq_boundaryPowerLaw_of_powerLaw_eq
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_powerLaw_eq_selected :
      closedForm.toBoundaryPowerLawKernelData =
        provenance.boundaryModel.powerLaw) :
    closedForm.modelKernel =
      provenance.boundaryModel.powerLaw.modelKernel := by
  rw [← closedForm_powerLaw_eq_selected]
  rfl

/-- If a closed-form Euclidean ball package has the selected FPL boundary
power-law kernel data, then its exponent is the selected boundary power-law
exponent. -/
theorem closedForm_exponent_eq_boundaryPowerLaw_of_powerLaw_eq
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_powerLaw_eq_selected :
      closedForm.toBoundaryPowerLawKernelData =
        provenance.boundaryModel.powerLaw) :
    closedForm.exponent =
      provenance.boundaryModel.powerLaw.exponent := by
  rw [← closedForm_powerLaw_eq_selected]
  rfl

/-- Branch-level selected-kernel source from a closed-form Euclidean ball whose
boundary power-law kernel package is already identified with the selected FPL
boundary power-law kernel package.

Compared with `ofCanonicalCartanBoundaryModel`, this avoids asking the kernel
source to prove equality of the full boundary model, including contact residue
and deformation-constant fields.  The boundary/contact source owns those
fields; the selected-kernel source only needs the power-law kernel package and
the dimension-two fact. -/
noncomputable def ofCanonicalCartanBoundaryPowerLaw
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_powerLaw_eq_selected :
      closedForm.toBoundaryPowerLawKernelData =
        provenance.boundaryModel.powerLaw)
    (closedForm_dimension_eq_two : closedForm.dimension = 2) :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P :=
  ofCanonicalCartanReadouts
    provenance
    closedForm
    (closedForm_modelKernel_eq_boundaryPowerLaw_of_powerLaw_eq
      provenance closedForm closedForm_powerLaw_eq_selected)
    (closedForm_exponent_eq_boundaryPowerLaw_of_powerLaw_eq
      provenance closedForm closedForm_powerLaw_eq_selected)
    (closedForm_dimension_eq_selectedComplexDimension_of_dimension_eq_two
      provenance closedForm closedForm_dimension_eq_two)

/-- Branch-level selected-kernel source from a closed-form Euclidean ball that
is already identified with the selected FPL boundary model.

This is the most compact selected-kernel constructor currently checked: the
source theorem must provide the selected FPL provenance, closed-form
Euclidean-ball data, equality between its induced boundary model and the
selected boundary model, and the fact that the closed-form ball is
two-dimensional. -/
noncomputable def ofCanonicalCartanBoundaryModel
    (provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P)
    (closedForm :
      BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (closedForm_boundaryModel_eq_selected :
      closedForm.toBoundaryBergmanPowerLawModel
        provenance.boundaryModel.standardContactResidue
        provenance.boundaryModel.standardContactResidue_standard
        provenance.boundaryModel.deformationConstant =
          provenance.boundaryModel)
    (closedForm_dimension_eq_two : closedForm.dimension = 2) :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P :=
  ofCanonicalCartanReadouts
    provenance
    closedForm
    (closedForm_modelKernel_eq_boundaryPowerLaw_of_boundaryModel_eq
      provenance closedForm closedForm_boundaryModel_eq_selected)
    (closedForm_exponent_eq_boundaryPowerLaw_of_boundaryModel_eq
      provenance closedForm closedForm_boundaryModel_eq_selected)
    (closedForm_dimension_eq_selectedComplexDimension_of_dimension_eq_two
      provenance closedForm closedForm_dimension_eq_two)

/-- Forget branch-level selected-kernel source data to the canonical
selected-ball formula input. -/
noncomputable def toSelectedBallLeftNormalizedFormulaInput :
    SelectedBallLeftNormalizedFormulaInput P where
  closedForm := I.closedForm
  hermitianPairModulus := I.hermitianPairModulus
  leftRadialWeight := I.leftRadialWeight
  selectedContrast := I.selectedContrast
  selectedContrastCarriesPairAndLeftRadial :=
    I.selectedContrastCarriesPairAndLeftRadial
  selectedContrastCarriesPairAndLeftRadial_proof :=
    I.selectedContrastCarriesPairAndLeftRadial_proof
  hermitianPairPhase := I.hermitianPairPhase
  hermitianTriplePhaseWitness := I.hermitianTriplePhaseWitness
  hermitianTriplePhase := I.hermitianTriplePhase
  triplePhaseWitness_nonempty := I.triplePhaseWitness_nonempty
  contrastProfile := I.contrastProfile
  normalizedPowerRatio_eq_phase_contrast :=
    I.normalizedPowerRatio_eq_phase_contrast
  triplePhaseFeedsPhase := I.triplePhaseFeedsPhase
  triplePhaseFeedsPhase_proof := I.triplePhaseFeedsPhase_proof

/-- Branch-level selected-kernel source data fills the natural selected-kernel
source target. -/
noncomputable def toNaturalSelectedBallLeftNormalizedSourceInput :
    NaturalSelectedBallLeftNormalizedSourceInput P where
  formula := I.toSelectedBallLeftNormalizedFormulaInput
  pairModulus_is_abs_pairBase := I.pairModulus_is_abs_pairBase
  leftRadialWeight_is_diagonalBase := I.leftRadialWeight_is_diagonalBase
  selectedContrast_is_pairModulus_div_leftRadial :=
    I.selectedContrast_is_pairModulus_div_leftRadial
  pairPhase_is_unitPairBase_power := I.pairPhase_is_unitPairBase_power
  contrastProfile_is_powerLaw := I.contrastProfile_is_powerLaw
  triplePhase_is_cartanProduct := I.triplePhase_is_cartanProduct
  naturalFactorizationUsesTheseReadouts :=
    I.naturalFactorizationUsesTheseReadouts
  pairModulus_is_abs_pairBase_proof :=
    I.pairModulus_is_abs_pairBase_proof
  leftRadialWeight_is_diagonalBase_proof :=
    I.leftRadialWeight_is_diagonalBase_proof
  selectedContrast_is_pairModulus_div_leftRadial_proof :=
    I.selectedContrast_is_pairModulus_div_leftRadial_proof
  pairPhase_is_unitPairBase_power_proof :=
    I.pairPhase_is_unitPairBase_power_proof
  contrastProfile_is_powerLaw_proof :=
    I.contrastProfile_is_powerLaw_proof
  triplePhase_is_cartanProduct_proof :=
    I.triplePhase_is_cartanProduct_proof
  naturalFactorizationUsesTheseReadouts_proof :=
    I.naturalFactorizationUsesTheseReadouts_proof

/-- Branch-level selected-kernel source data fills the provenance-aware
selected-kernel source target. -/
noncomputable def toProvenancedSelectedBallLeftNormalizedSourceInput :
    ProvenancedSelectedBallLeftNormalizedSourceInput.{u, v} P where
  naturalSource := I.toNaturalSelectedBallLeftNormalizedSourceInput
  provenance := I.provenance
  closedForm_modelKernel_eq_boundaryPowerLaw :=
    I.closedForm_modelKernel_eq_boundaryPowerLaw
  closedForm_exponent_eq_boundaryPowerLaw :=
    I.closedForm_exponent_eq_boundaryPowerLaw
  closedForm_dimension_eq_selectedComplexDimension :=
    I.closedForm_dimension_eq_selectedComplexDimension

/-- Branch-level selected-kernel data fills the left-normalized kernel split
target. -/
noncomputable def toLeftNormalizedHermitianBallKernelSplitInput :
    LeftNormalizedHermitianBallKernelSplitInput P :=
  I.toProvenancedSelectedBallLeftNormalizedSourceInput.toLeftNormalizedHermitianBallKernelSplitInput

/-- Branch-level selected-kernel data exposes selected-branch phase/contrast
data. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P :=
  I.toProvenancedSelectedBallLeftNormalizedSourceInput.toSelectedBranchHermitianPhaseContrastData

/-- The branch-level source automatically supplies nonzero selected-ball
pair bases. -/
theorem pairBase_ne_zero (z w : P.Point) :
    selectedBallHermitianPairBase I.closedForm z w ≠ 0 :=
  selectedBallHermitianPairBase_ne_zero I.closedForm z w

/-- The branch-level source automatically supplies nonzero selected-ball
diagonal bases. -/
theorem diagonalBase_ne_zero (z : P.Point) :
    selectedBallHermitianDiagonalBase I.closedForm z ≠ 0 :=
  selectedBallHermitianDiagonalBase_ne_zero I.closedForm z

/-- The branch-level source exposes that the reproduction kernel is the
selected Euclidean closed-form model kernel. -/
theorem closedForm_kernel_eq_model :
    P.Kernel = I.closedForm.modelKernel :=
  I.closedForm.kernel_eq_model

/-- The selected Euclidean closed-form model kernel is Hermitian. -/
theorem closedForm_modelKernel_hermitian (z w : P.Point) :
    I.closedForm.modelKernel w z =
      star (I.closedForm.modelKernel z w) :=
  I.closedForm.modelKernel_hermitian z w

/-- The selected Euclidean closed-form model kernel is left-normalized at the
center. -/
theorem closedForm_modelKernel_center_left (w : P.Point) :
    I.closedForm.modelKernel I.closedForm.center w = 1 :=
  I.closedForm.modelKernel_center_left w

/-- The selected Euclidean closed-form model kernel is right-normalized at the
center. -/
theorem closedForm_modelKernel_center_right (z : P.Point) :
    I.closedForm.modelKernel z I.closedForm.center = 1 :=
  I.closedForm.modelKernel_center_right z

/-- The selected Euclidean closed-form model kernel has nonzero diagonal. -/
theorem closedForm_modelKernel_diag_ne_zero (z : P.Point) :
    I.closedForm.modelKernel z z ≠ 0 :=
  I.closedForm.modelKernel_diag_ne_zero z

/-- The reproduction kernel is left-normalized at the selected Euclidean
closed-form center. -/
theorem closedForm_kernel_center_left (w : P.Point) :
    P.Kernel I.closedForm.center w = 1 :=
  I.closedForm.kernel_center_left w

/-- The reproduction kernel is right-normalized at the selected Euclidean
closed-form center. -/
theorem closedForm_kernel_center_right (z : P.Point) :
    P.Kernel z I.closedForm.center = 1 :=
  I.closedForm.kernel_center_right z

/-- The selected Euclidean closed-form model kernel is the selected-ball pair
base raised to the power-law exponent. -/
theorem closedForm_modelKernel_eq_pairBase_power (z w : P.Point) :
    I.closedForm.modelKernel z w =
      selectedBallHermitianPairBase I.closedForm z w ^
        (-(I.closedForm.exponent : Int)) :=
  selectedBall_modelKernel_eq_pairBase_power I.closedForm z w

/-- The selected Euclidean closed-form model diagonal is the selected-ball
diagonal base raised to the power-law exponent. -/
theorem closedForm_modelKernel_diag_eq_diagonalBase_power (z : P.Point) :
    I.closedForm.modelKernel z z =
      selectedBallHermitianDiagonalBase I.closedForm z ^
        (-(I.closedForm.exponent : Int)) :=
  selectedBall_modelKernel_diag_eq_diagonalBase_power I.closedForm z

/-- Branch-level selected-kernel data explicitly identifies pair modulus with
the modulus of the selected-ball pair base. -/
theorem pairModulus_is_abs_pairBase_readout :
    I.pairModulus_is_abs_pairBase :=
  I.pairModulus_is_abs_pairBase_proof

/-- Branch-level selected-kernel data explicitly identifies the left radial
weight with the selected-ball diagonal base. -/
theorem leftRadialWeight_is_diagonalBase_readout :
    I.leftRadialWeight_is_diagonalBase :=
  I.leftRadialWeight_is_diagonalBase_proof

/-- Branch-level selected-kernel data explicitly identifies selected contrast
with the pair-modulus divided by the left radial weight. -/
theorem selectedContrast_is_pairModulus_div_leftRadial_readout :
    I.selectedContrast_is_pairModulus_div_leftRadial :=
  I.selectedContrast_is_pairModulus_div_leftRadial_proof

/-- Branch-level selected-kernel data explicitly identifies pair phase with
the unit pair-base power. -/
theorem pairPhase_is_unitPairBase_power_readout :
    I.pairPhase_is_unitPairBase_power :=
  I.pairPhase_is_unitPairBase_power_proof

/-- Branch-level selected-kernel data explicitly identifies the contrast
profile with the selected power-law profile. -/
theorem contrastProfile_is_powerLaw_readout :
    I.contrastProfile_is_powerLaw :=
  I.contrastProfile_is_powerLaw_proof

/-- Branch-level selected-kernel data explicitly identifies triple phase with
the Cartan-type selected-ball triple product. -/
theorem triplePhase_is_cartanProduct_readout :
    I.triplePhase_is_cartanProduct :=
  I.triplePhase_is_cartanProduct_proof

/-- Branch-level selected-kernel data records that the factorization uses the
named natural readouts rather than an opaque replacement split. -/
theorem naturalFactorizationUsesTheseReadouts_readout :
    I.naturalFactorizationUsesTheseReadouts :=
  I.naturalFactorizationUsesTheseReadouts_proof

/-- The selected-kernel closed form is the selected FPL boundary power-law
model kernel. -/
theorem closedForm_modelKernel_matches_boundaryPowerLaw :
    I.closedForm.modelKernel =
      I.provenance.boundaryModel.powerLaw.modelKernel :=
  I.closedForm_modelKernel_eq_boundaryPowerLaw

/-- The selected-kernel closed-form exponent is the selected FPL boundary
power-law exponent. -/
theorem closedForm_exponent_matches_boundaryPowerLaw :
    I.closedForm.exponent =
      I.provenance.boundaryModel.powerLaw.exponent :=
  I.closedForm_exponent_eq_boundaryPowerLaw

/-- The branch-level selected-kernel closed-form Euclidean ball dimension is
the selected FPL branch's canonical complex dimension. -/
theorem closedForm_dimension_matches_selectedComplexDimension :
    I.closedForm.dimension =
      I.provenance.canonical.globalIdentification.curvature.complexDimension :=
  I.closedForm_dimension_eq_selectedComplexDimension

/-- The branch-level selected-kernel closed-form Euclidean ball is
two-dimensional, as required for `CH2`. -/
theorem closedForm_dimension_eq_two :
    I.closedForm.dimension = 2 := by
  rw [I.closedForm_dimension_matches_selectedComplexDimension]
  exact FPLSelectedCH2BranchProvenance.canonical_complexDimension_eq_two
    I.provenance

/-- The selected-kernel closed form is also the selected global Bergman
power-law model kernel. -/
theorem closedForm_modelKernel_matches_globalPowerLaw :
    I.closedForm.modelKernel =
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        I.provenance).powerLaw.modelKernel :=
  I.toProvenancedSelectedBallLeftNormalizedSourceInput.closedForm_modelKernel_matches_globalPowerLaw

/-- Branch-level selected-kernel data packages its closed-form Euclidean ball
kernel data as exactly the selected FPL boundary power-law package. -/
theorem closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw :
    I.closedForm.toBoundaryPowerLawKernelData =
      I.provenance.boundaryModel.powerLaw :=
  I.toProvenancedSelectedBallLeftNormalizedSourceInput.closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw

/-- Branch-level selected-kernel data gives the same phase-times-contrast
factorization as the constructed provenanced source. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.hermitianPairPhase z w *
        I.contrastProfile (I.selectedContrast z w) :=
  I.toProvenancedSelectedBallLeftNormalizedSourceInput.selected_normalizedOverlap_eq_phase_contrast
    z w

/-- Branch-level selected-kernel data exposes the canonical left-normalized
power-ratio formula. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio I.closedForm z w := by
  simpa [
    SelectedBallLeftNormalizedBranchFormulaInput.toSelectedBranchHermitianPhaseContrastData,
    SelectedBallLeftNormalizedBranchFormulaInput.toProvenancedSelectedBallLeftNormalizedSourceInput,
    ProvenancedSelectedBallLeftNormalizedSourceInput.toSelectedBranchHermitianPhaseContrastData,
    ProvenancedSelectedBallLeftNormalizedSourceInput.toNaturalSelectedBallLeftNormalizedSourceInput,
    NaturalSelectedBallLeftNormalizedSourceInput.toSelectedBranchHermitianPhaseContrastData,
    SelectedBallLeftNormalizedBranchFormulaInput.toNaturalSelectedBallLeftNormalizedSourceInput]
    using
      SelectedBallLeftNormalizedFormulaInput.selected_normalizedOverlap_eq_leftNormalizedPowerRatio
        I.toSelectedBallLeftNormalizedFormulaInput z w

/-- Branch-level selected-kernel data has diagonal normalized overlap `1`. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z z = 1 := by
  rw [selected_normalizedOverlap_eq_leftNormalizedPowerRatio I z z]
  exact selectedBallLeftNormalizedPowerRatio_self I.closedForm z

/-- Branch-level selected-kernel data has normalized overlap `1` on the left at
the Euclidean closed-form center. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.closedForm.center w = 1 := by
  rw [selected_normalizedOverlap_eq_leftNormalizedPowerRatio I I.closedForm.center w]
  exact selectedBallLeftNormalizedPowerRatio_center_left I.closedForm w

end SelectedBallLeftNormalizedBranchFormulaInput

/-- Decoder data for the left-normalized FPL contrast coordinate.

`LeftNormalizedHermitianBallKernelSplitInput` records, propositionally, that
the selected real contrast coordinate packages both pair modulus and the
left-radial normalization introduced by the denominator `K z z`.  This
stronger optional target makes that packaging explicit by supplying recovery
maps from the selected contrast coordinate back to the Hermitian pair modulus
and the left radial weight. -/
structure LeftNormalizedContrastCoordinateData
    (P : ReproductionProblem.{u}) where
  split : LeftNormalizedHermitianBallKernelSplitInput P
  recoverPairModulus : ℝ -> ℝ
  recoverLeftRadialWeight : ℝ -> ℝ
  recoverPairModulus_eq :
    ∀ z w : P.Point,
      recoverPairModulus (split.selectedContrast z w) =
        split.hermitianPairModulus z w
  recoverLeftRadialWeight_eq :
    ∀ z w : P.Point,
      recoverLeftRadialWeight (split.selectedContrast z w) =
        split.leftRadialWeight z

namespace LeftNormalizedContrastCoordinateData

variable {P : ReproductionProblem.{u}}
  (D : LeftNormalizedContrastCoordinateData P)

/-- Forget decoder data to the left-normalized selected-kernel split target. -/
def toLeftNormalizedHermitianBallKernelSplitInput :
    LeftNormalizedHermitianBallKernelSplitInput P :=
  D.split

/-- The decoder recovers the Hermitian pair-modulus coordinate. -/
theorem recoverPairModulus_selectedContrast
    (z w : P.Point) :
    D.recoverPairModulus (D.split.selectedContrast z w) =
      D.split.hermitianPairModulus z w :=
  D.recoverPairModulus_eq z w

/-- The decoder recovers the left-radial normalization coordinate. -/
theorem recoverLeftRadialWeight_selectedContrast
    (z w : P.Point) :
    D.recoverLeftRadialWeight (D.split.selectedContrast z w) =
      D.split.leftRadialWeight z :=
  D.recoverLeftRadialWeight_eq z w

/-- Decoder data still exposes the selected phase/contrast data produced by
the underlying left-normalized split. -/
noncomputable def toSelectedBranchHermitianPhaseContrastData :
    SelectedBranchHermitianPhaseContrastData P :=
  D.split.toSelectedBranchHermitianPhaseContrastData

/-- Decoder data still gives the selected phase-times-contrast equality. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    D.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      D.split.hermitianPairPhase z w *
        D.split.contrastProfile (D.split.selectedContrast z w) :=
  D.split.selected_normalizedOverlap_eq_phase_contrast z w

end LeftNormalizedContrastCoordinateData

/-- Standard response-direction assignment used by the Hermitian `CH2`
calculus when it is read through the generalized-forces vocabulary. -/
structure HermitianCH2ResponseDirectionAssignment where
  configuration : GeneralizedForces.ResponseDirection
  transport : GeneralizedForces.ResponseDirection
  phaseConnection : GeneralizedForces.ResponseDirection
  radialContrast : GeneralizedForces.ResponseDirection
  configuration_eq_q :
    configuration = GeneralizedForces.ResponseDirection.q
  transport_eq_u :
    transport = GeneralizedForces.ResponseDirection.u
  phaseConnection_eq_A :
    phaseConnection = GeneralizedForces.ResponseDirection.A
  radialContrast_eq_Theta :
    radialContrast = GeneralizedForces.ResponseDirection.Theta

/-- The canonical `q,u,A,Theta` assignment for the selected Hermitian `CH2`
response calculus. -/
def standardHermitianCH2ResponseDirectionAssignment :
    HermitianCH2ResponseDirectionAssignment where
  configuration := GeneralizedForces.ResponseDirection.q
  transport := GeneralizedForces.ResponseDirection.u
  phaseConnection := GeneralizedForces.ResponseDirection.A
  radialContrast := GeneralizedForces.ResponseDirection.Theta
  configuration_eq_q := rfl
  transport_eq_u := rfl
  phaseConnection_eq_A := rfl
  radialContrast_eq_Theta := rfl

namespace HermitianCH2ResponseDirectionAssignment

/-- In the standard assignment, configuration data uses the `q` direction. -/
theorem standard_configuration_eq_q :
    standardHermitianCH2ResponseDirectionAssignment.configuration =
      GeneralizedForces.ResponseDirection.q :=
  rfl

/-- In the standard assignment, transport data uses the `u` direction. -/
theorem standard_transport_eq_u :
    standardHermitianCH2ResponseDirectionAssignment.transport =
      GeneralizedForces.ResponseDirection.u :=
  rfl

/-- In the standard assignment, triple/phase data uses the `A` direction. -/
theorem standard_phaseConnection_eq_A :
    standardHermitianCH2ResponseDirectionAssignment.phaseConnection =
      GeneralizedForces.ResponseDirection.A :=
  rfl

/-- In the standard assignment, radial/contrast data uses the `Theta`
direction. -/
theorem standard_radialContrast_eq_Theta :
    standardHermitianCH2ResponseDirectionAssignment.radialContrast =
      GeneralizedForces.ResponseDirection.Theta :=
  rfl

end HermitianCH2ResponseDirectionAssignment

/-- Canonical response-channel label: the selected Hermitian pair modulus is
the FPL contrast coordinate and therefore supplies the radial/contrast
response direction. -/
def hermitianPairModulusFeedsRadialContrastStatement
    {P : ReproductionProblem.{u}}
    (phaseContrast : SelectedBranchHermitianPhaseContrastData P)
    (directionAssignment : HermitianCH2ResponseDirectionAssignment) :
    Prop :=
  phaseContrast.toHermitianPhaseContrastBridge.hermitianPairModulusFeedsContrast ∧
    directionAssignment.radialContrast =
      GeneralizedForces.ResponseDirection.Theta

/-- The selected phase/contrast bridge proves the canonical pair-modulus to
radial/contrast response-channel label. -/
theorem hermitianPairModulusFeedsRadialContrast
    {P : ReproductionProblem.{u}}
    (phaseContrast : SelectedBranchHermitianPhaseContrastData P)
    (directionAssignment : HermitianCH2ResponseDirectionAssignment) :
    hermitianPairModulusFeedsRadialContrastStatement phaseContrast
      directionAssignment :=
  ⟨phaseContrast.bridge_pairModulusFeedsContrast,
    directionAssignment.radialContrast_eq_Theta⟩

/-- Canonical response-channel label: the selected Hermitian triple phase
supplies the phase/connection response direction. -/
def hermitianTriplePhaseFeedsAResponseStatement
    {P : ReproductionProblem.{u}}
    (phaseContrast : SelectedBranchHermitianPhaseContrastData P)
    (directionAssignment : HermitianCH2ResponseDirectionAssignment) :
    Prop :=
  phaseContrast.toHermitianPhaseContrastBridge.hermitianTriplePhaseFeedsPhase ∧
    directionAssignment.phaseConnection =
      GeneralizedForces.ResponseDirection.A

/-- The selected phase/contrast bridge proves the canonical triple-phase to
`A` response-channel label. -/
theorem hermitianTriplePhaseFeedsAResponse
    {P : ReproductionProblem.{u}}
    (phaseContrast : SelectedBranchHermitianPhaseContrastData P)
    (directionAssignment : HermitianCH2ResponseDirectionAssignment) :
    hermitianTriplePhaseFeedsAResponseStatement phaseContrast
      directionAssignment :=
  ⟨phaseContrast.bridge_triplePhaseFeedsPhase,
    directionAssignment.phaseConnection_eq_A⟩

/-- Canonical response-channel label: the selected Heisenberg/contact boundary
chart carries the FPL contact residue and therefore supplies the
transport/contact response direction. -/
def heisenbergBoundaryContactFeedsResidueResponseStatement
    {P : ReproductionProblem.{u}}
    (boundaryChart : BoundaryChartToFPL.{u, v} P)
    (directionAssignment : HermitianCH2ResponseDirectionAssignment) :
    Prop :=
  boundaryChart.toBridge.contactResidue = boundaryChart.contactResidue ∧
    boundaryChart.toBridge.contactResidue.HasStandardContactVolume ∧
      directionAssignment.transport = GeneralizedForces.ResponseDirection.u

/-- The boundary chart bridge proves the canonical contact-residue response
channel label. -/
theorem heisenbergBoundaryContactFeedsResidueResponse
    {P : ReproductionProblem.{u}}
    (boundaryChart : BoundaryChartToFPL.{u, v} P)
    (directionAssignment : HermitianCH2ResponseDirectionAssignment) :
    heisenbergBoundaryContactFeedsResidueResponseStatement boundaryChart
      directionAssignment :=
  ⟨boundaryChart.bridge_contactResidue,
    boundaryChart.bridge_has_standard_contact_volume,
    directionAssignment.transport_eq_u⟩

/-- FPL-side response package consumed by the Hermitian calculus.

This keeps the algebraic source of the response blocks explicit: pair modulus
goes to radial/contrast data, triple phase goes to the `A` direction, and the
boundary contact spread goes to the contact-residue response channel. -/
structure HermitianResponseBridge where
  hierarchy : GeneralizedForces.ExactClosureResponseHierarchy.{u}
  blocks : GeneralizedForces.PhaseRadialResponseBlocks hierarchy
  sectorPullThrough : GeneralizedForces.SectorPullThroughTarget hierarchy
  pairModulusFeedsRadialContrast : Prop
  triplePhaseFeedsAResponse : Prop
  boundaryContactFeedsResidueResponse : Prop
  hAThetaAvailable : blocks.hAThetaAvailable
  tUAThetaAvailable : blocks.tUAThetaAvailable

namespace HermitianResponseBridge

variable (B : HermitianResponseBridge.{u})

/-- The bridge carries the generalized-forces phase/radial mixed Hessian
availability flag. -/
theorem has_hATheta : B.blocks.hAThetaAvailable :=
  B.hAThetaAvailable

/-- The bridge carries the generalized-forces transported phase/radial third
response availability flag. -/
theorem has_tUATheta : B.blocks.tUAThetaAvailable :=
  B.tUAThetaAvailable

end HermitianResponseBridge

/-- Source-level response theorem data for the Hermitian `CH2` calculus.

This structure is the response-side analogue of the selected-branch
phase/contrast and boundary-chart data: it records that the pair modulus,
triple phase, and boundary contact spread really feed the stored generalized
forces bridge, and that the sector pull-through targets from the generalized
forces intake have been supplied. -/
structure SelectedHermitianResponseTheoremData
    (P : ReproductionProblem.{u}) where
  phaseContrast : SelectedBranchHermitianPhaseContrastData P
  boundaryChart : BoundaryChartToFPL.{u, v} P
  response : HermitianResponseBridge.{u}
  pairModulusFeedsRadialContrast_proof :
    response.pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse_proof :
    response.triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse_proof :
    response.boundaryContactFeedsResidueResponse
  connectionDirectionSplits_proof :
    response.sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    response.sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    response.sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    response.sectorPullThrough.tUAThetaPullsThrough

namespace SelectedHermitianResponseTheoremData

variable {P : ReproductionProblem.{u}}
  (D : SelectedHermitianResponseTheoremData.{u, v} P)

/-- The selected response theorem data exposes the Hermitian response bridge. -/
def toHermitianResponseBridge : HermitianResponseBridge.{u} :=
  D.response

/-- Pair modulus feeds the radial/contrast response channel. -/
theorem pairModulusFeedsRadialContrast :
    D.response.pairModulusFeedsRadialContrast :=
  D.pairModulusFeedsRadialContrast_proof

/-- Triple phase feeds the `A` response channel. -/
theorem triplePhaseFeedsAResponse :
    D.response.triplePhaseFeedsAResponse :=
  D.triplePhaseFeedsAResponse_proof

/-- Boundary contact spread feeds the contact-residue response channel. -/
theorem boundaryContactFeedsResidueResponse :
    D.response.boundaryContactFeedsResidueResponse :=
  D.boundaryContactFeedsResidueResponse_proof

/-- The connection direction is split into the carrier/local-frame/scalar
sectors required by the generalized-forces intake. -/
theorem connectionDirectionSplits :
    D.response.sectorPullThrough.connectionDirectionSplits :=
  D.connectionDirectionSplits_proof

/-- First responses pull through the sector split. -/
theorem firstResponsePullsThrough :
    D.response.sectorPullThrough.firstResponsePullsThrough :=
  D.firstResponsePullsThrough_proof

/-- The `H_ATheta` block pulls through the sector split. -/
theorem hAThetaPullsThrough :
    D.response.sectorPullThrough.hAThetaPullsThrough :=
  D.hAThetaPullsThrough_proof

/-- The `T_uATheta` block pulls through the sector split. -/
theorem tUAThetaPullsThrough :
    D.response.sectorPullThrough.tUAThetaPullsThrough :=
  D.tUAThetaPullsThrough_proof

/-- The selected response theorem data carries the `H_ATheta` availability
flag. -/
theorem hAThetaAvailable :
    D.response.blocks.hAThetaAvailable :=
  D.response.has_hATheta

/-- The selected response theorem data carries the `T_uATheta` availability
flag. -/
theorem tUAThetaAvailable :
    D.response.blocks.tUAThetaAvailable :=
  D.response.has_tUATheta

/-- The response theorem data retains the selected-branch phase/contrast
bridge. -/
def phaseContrastBridge : HermitianPhaseContrastBridge P :=
  D.phaseContrast.toHermitianPhaseContrastBridge

/-- The response theorem data retains the FPL boundary-contact bridge. -/
def boundaryContactBridge : BoundaryContactSpreadFPLBridge.{u, v} P :=
  D.boundaryChart.toBridge

end SelectedHermitianResponseTheoremData

/-- Optional local pointwise source target for reading the selected Hermitian
response theorem data through the stronger generalized-forces stretching API.

This is not a fluid regularity theorem.  It records the additional local
generalized-forces gates needed to build the FPL pointwise formula-shape,
four-term audit, and source-proof queue objects from the same selected `CH2`
response data. -/
structure HermitianForcesLocalPointwiseSourceInput
    (P : ReproductionProblem.{u}) where
  responseData : SelectedHermitianResponseTheoremData.{u, v} P
  hqqAvailable_proof :
    responseData.response.blocks.hqqAvailable
  hUThetaAvailable_proof :
    responseData.response.blocks.hUThetaAvailable
  tAThetaThetaAvailable_proof :
    responseData.response.blocks.tAThetaThetaAvailable
  hqqCandidateForStrainProjection : Prop
  mixedBlocksCandidateForResidualControl : Prop
  downstreamStretchingTheoremStillRequired : Prop
  hqqIsSecondConfigurationHessian : Prop
  mixedBlocksBuildResidual : Prop
  localStretchingDensityDecompositionTarget : Prop
  projectedHqqPenaltyHasDampingSign : Prop
  fluxTargetIdentifiedBeforeIntegration : Prop
  excludesFirstResponseReplacement : Prop
  excludesThermodynamicHessianReplacement : Prop
  noContinuationCriterionUsedLocally : Prop
  pointwiseEqualityProvedAtSource : Prop
  hqqCandidateForStrainProjection_proof :
    hqqCandidateForStrainProjection
  mixedBlocksCandidateForResidualControl_proof :
    mixedBlocksCandidateForResidualControl
  downstreamStretchingTheoremStillRequired_proof :
    downstreamStretchingTheoremStillRequired
  hqqIsSecondConfigurationHessian_proof :
    hqqIsSecondConfigurationHessian
  mixedBlocksBuildResidual_proof :
    mixedBlocksBuildResidual
  localStretchingDensityDecompositionTarget_proof :
    localStretchingDensityDecompositionTarget
  projectedHqqPenaltyHasDampingSign_proof :
    projectedHqqPenaltyHasDampingSign
  fluxTargetIdentifiedBeforeIntegration_proof :
    fluxTargetIdentifiedBeforeIntegration
  excludesFirstResponseReplacement_proof :
    excludesFirstResponseReplacement
  excludesThermodynamicHessianReplacement_proof :
    excludesThermodynamicHessianReplacement
  noContinuationCriterionUsedLocally_proof :
    noContinuationCriterionUsedLocally
  pointwiseEqualityProvedAtSource_proof :
    pointwiseEqualityProvedAtSource

namespace HermitianForcesLocalPointwiseSourceInput

variable {P : ReproductionProblem.{u}}
  (I : HermitianForcesLocalPointwiseSourceInput.{u, v} P)

/-- The local pointwise source input fills the FPL stretching-intake target
using the response blocks already carried by the selected Hermitian response
data. -/
def toForcesStretchingInput :
    GeneralizedForces.ForcesStretchingInput
      I.responseData.response.hierarchy where
  blocks := I.responseData.response.blocks
  hqqCandidateForStrainProjection :=
    I.hqqCandidateForStrainProjection
  mixedBlocksCandidateForResidualControl :=
    I.mixedBlocksCandidateForResidualControl
  downstreamStretchingTheoremStillRequired :=
    I.downstreamStretchingTheoremStillRequired

/-- The local pointwise source input fills the FPL local stretching identity
target from the same selected Hermitian response blocks. -/
def toForcesLocalStretchingIdentityTarget :
    GeneralizedForces.ForcesLocalStretchingIdentityTarget
      I.responseData.response.hierarchy where
  blocks := I.responseData.response.blocks
  hqqIsSecondConfigurationHessian :=
    I.hqqIsSecondConfigurationHessian
  mixedBlocksBuildResidual := I.mixedBlocksBuildResidual
  localStretchingDensityDecompositionTarget :=
    I.localStretchingDensityDecompositionTarget
  projectedHqqPenaltyHasDampingSign :=
    I.projectedHqqPenaltyHasDampingSign
  fluxTargetIdentifiedBeforeIntegration :=
    I.fluxTargetIdentifiedBeforeIntegration
  excludesFirstResponseReplacement :=
    I.excludesFirstResponseReplacement
  excludesThermodynamicHessianReplacement :=
    I.excludesThermodynamicHessianReplacement
  noContinuationCriterionUsedLocally :=
    I.noContinuationCriterionUsedLocally

/-- The FPL formula-shape object generated from the local stretching target. -/
def toForcesLocalPointwiseFormulaShape :
    GeneralizedForces.ForcesLocalPointwiseFormulaShape
      I.toForcesLocalStretchingIdentityTarget :=
  GeneralizedForces.forcesLocalPointwiseFormulaShapeOfTarget
    I.toForcesLocalStretchingIdentityTarget

/-- The FPL pointwise identity source-theorem target generated from the local
stretching target and the named source equality gate. -/
def toForcesLocalPointwiseIdentitySourceTheorem :
    GeneralizedForces.ForcesLocalPointwiseIdentitySourceTheorem
      I.toForcesLocalStretchingIdentityTarget :=
  GeneralizedForces.forcesLocalPointwiseIdentitySourceTheoremOfTarget
    I.toForcesLocalStretchingIdentityTarget
    I.pointwiseEqualityProvedAtSource

/-- The FPL four-term audit generated from the pointwise source theorem
target. -/
def toForcesLocalPointwiseFourTermEqualityAudit :
    GeneralizedForces.ForcesLocalPointwiseFourTermEqualityAudit
      I.toForcesLocalPointwiseIdentitySourceTheorem :=
  GeneralizedForces.forcesLocalPointwiseFourTermEqualityAuditOfTheorem
    I.toForcesLocalPointwiseIdentitySourceTheorem

/-- The FPL ordered source proof queue generated from the pointwise source
theorem target. -/
def toForcesLocalPointwiseIdentitySourceProofQueue :
    GeneralizedForces.ForcesLocalPointwiseIdentitySourceProofQueue
      I.toForcesLocalPointwiseIdentitySourceTheorem :=
  GeneralizedForces.forcesLocalPointwiseIdentitySourceProofQueueOfTheorem
    I.toForcesLocalPointwiseIdentitySourceTheorem

/-- The stretching-intake target uses exactly the selected response blocks. -/
theorem stretchingInput_blocks_eq_response :
    I.toForcesStretchingInput.blocks =
      I.responseData.response.blocks :=
  rfl

/-- The local identity target uses exactly the selected response blocks. -/
theorem localTarget_blocks_eq_response :
    I.toForcesLocalStretchingIdentityTarget.blocks =
      I.responseData.response.blocks :=
  rfl

/-- The local formula-shape object has all five phase/radial block gates:
`H_qq`, `H_uTheta`, `H_ATheta`, `T_uATheta`, and `T_AThetaTheta`. -/
theorem formulaShape_usesSamePhaseRadialBlocks :
    I.toForcesLocalPointwiseFormulaShape.usesSamePhaseRadialBlocks := by
  exact ⟨I.hqqAvailable_proof,
    I.hUThetaAvailable_proof,
    I.responseData.hAThetaAvailable,
    I.responseData.tUAThetaAvailable,
    I.tAThetaThetaAvailable_proof⟩

/-- The generated source theorem target exposes the pointwise source equality
gate supplied by the generalized-forces source. -/
theorem sourceTheorem_pointwiseEqualityProvedAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.pointwiseEqualityProvedAtSource :=
  I.pointwiseEqualityProvedAtSource_proof

/-- The generated source theorem target uses the same phase/radial blocks as
the selected Hermitian response data. -/
theorem sourceTheorem_equalityUsesSamePhaseRadialBlocks :
    I.toForcesLocalPointwiseIdentitySourceTheorem.equalityUsesSamePhaseRadialBlocks :=
  I.formulaShape_usesSamePhaseRadialBlocks

/-- The generated source theorem target keeps the exact mixed-block residual
slot. -/
theorem sourceTheorem_mixedResidualIsBuiltFromExactBlocks :
    I.toForcesLocalPointwiseIdentitySourceTheorem.mixedResidualIsBuiltFromExactBlocks :=
  I.mixedBlocksBuildResidual_proof

/-- The generated source theorem target keeps the projected `H_qq`
damping-sign penalty slot. -/
theorem sourceTheorem_projectedHqqPenaltyHasDampingSignAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.projectedHqqPenaltyHasDampingSignAtSource :=
  ⟨I.hqqIsSecondConfigurationHessian_proof,
    I.projectedHqqPenaltyHasDampingSign_proof⟩

/-- The generated source theorem target keeps the divergence-flux slot before
integration. -/
theorem sourceTheorem_divergenceFluxBeforeIntegrationAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.divergenceFluxBeforeIntegrationAtSource :=
  I.fluxTargetIdentifiedBeforeIntegration_proof

/-- The generated source theorem target keeps the residual-minus-penalty-plus
flux sign convention. -/
theorem sourceTheorem_residualMinusPenaltyPlusFluxSignConvention :
    I.toForcesLocalPointwiseIdentitySourceTheorem.residualMinusPenaltyPlusFluxSignConvention :=
  ⟨I.localStretchingDensityDecompositionTarget_proof,
    I.projectedHqqPenaltyHasDampingSign_proof,
    I.localStretchingDensityDecompositionTarget_proof,
    I.projectedHqqPenaltyHasDampingSign_proof⟩

/-- The generated source theorem target explicitly excludes first-response or
thermodynamic-Hessian replacement. -/
theorem sourceTheorem_noFirstResponseOrThermodynamicReplacementAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.noFirstResponseOrThermodynamicReplacementAtSource :=
  ⟨I.excludesFirstResponseReplacement_proof,
    I.excludesThermodynamicHessianReplacement_proof⟩

/-- The generated source theorem target is pointwise-before-integration and
does not use periodic cancellation. -/
theorem sourceTheorem_noPeriodicCancellationUsedInPointwiseProof :
    I.toForcesLocalPointwiseIdentitySourceTheorem.noPeriodicCancellationUsedInPointwiseProof :=
  ⟨⟨I.localStretchingDensityDecompositionTarget_proof,
      I.fluxTargetIdentifiedBeforeIntegration_proof,
      I.noContinuationCriterionUsedLocally_proof⟩,
    I.fluxTargetIdentifiedBeforeIntegration_proof⟩

/-- The generated source theorem target carries the no-continuation-criterion
gate. -/
theorem sourceTheorem_noContinuationCriterionUsedInPointwiseProof :
    I.toForcesLocalPointwiseIdentitySourceTheorem.noContinuationCriterionUsedInPointwiseProof :=
  I.noContinuationCriterionUsedLocally_proof

/-- The generated source proof queue confirms that the pointwise equality is
after all local source gates. -/
theorem sourceProofQueue_sourceEqualityAfterAllLocalGates :
    I.toForcesLocalPointwiseIdentitySourceProofQueue.sourceEqualityAfterAllLocalGates := by
  exact ⟨I.sourceTheorem_pointwiseEqualityProvedAtSource,
    I.sourceTheorem_equalityUsesSamePhaseRadialBlocks,
    I.sourceTheorem_mixedResidualIsBuiltFromExactBlocks,
    I.sourceTheorem_projectedHqqPenaltyHasDampingSignAtSource,
    I.sourceTheorem_divergenceFluxBeforeIntegrationAtSource,
    I.sourceTheorem_residualMinusPenaltyPlusFluxSignConvention,
    I.sourceTheorem_noFirstResponseOrThermodynamicReplacementAtSource,
    I.sourceTheorem_noPeriodicCancellationUsedInPointwiseProof,
    I.sourceTheorem_noContinuationCriterionUsedInPointwiseProof⟩

end HermitianForcesLocalPointwiseSourceInput

/-- Checked constructor input that fills the selected Hermitian response target
from the generalized-forces intake.

The generalized-forces paper still owns the source proofs.  This structure
records exactly which source propositions have to be supplied: the intake
availability gates, the phase/radial block availability gates, the sector
pull-through target, and the three Hermitian provenance assertions saying that
pair modulus, triple phase, and boundary contact data feed the corresponding
response channels. -/
structure GeneralizedForcesHermitianResponseInput
    (P : ReproductionProblem.{u}) where
  phaseContrast : SelectedBranchHermitianPhaseContrastData P
  boundaryChart : BoundaryChartToFPL.{u, v} P
  intake : GeneralizedForces.GeneralizedForcesIntake.{u}
  sectorPullThrough :
    GeneralizedForces.SectorPullThroughTarget intake.hierarchy
  pairModulusFeedsRadialContrast : Prop
  triplePhaseFeedsAResponse : Prop
  boundaryContactFeedsResidueResponse : Prop
  sectorVocabularyAvailable_proof :
    intake.sectorVocabularyAvailable
  responseCalculusAvailable_proof :
    intake.responseCalculusAvailable
  noFluidRegularityTheoremClaimed_proof :
    intake.noFluidRegularityTheoremClaimed
  hAThetaAvailable_proof :
    intake.phaseRadialBlocks.hAThetaAvailable
  tUAThetaAvailable_proof :
    intake.phaseRadialBlocks.tUAThetaAvailable
  pairModulusFeedsRadialContrast_proof :
    pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse_proof :
    triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse_proof :
    boundaryContactFeedsResidueResponse
  connectionDirectionSplits_proof :
    sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    sectorPullThrough.tUAThetaPullsThrough

namespace GeneralizedForcesHermitianResponseInput

variable {P : ReproductionProblem.{u}}
  (I : GeneralizedForcesHermitianResponseInput.{u, v} P)

/-- The source input exposes the generalized-forces intake it is filling. -/
def toGeneralizedForcesIntake :
    GeneralizedForces.GeneralizedForcesIntake.{u} :=
  I.intake

/-- The source input fills the Hermitian response bridge from the
generalized-forces hierarchy, phase/radial blocks, and sector pull-through
target. -/
def toHermitianResponseBridge : HermitianResponseBridge.{u} where
  hierarchy := I.intake.hierarchy
  blocks := I.intake.phaseRadialBlocks
  sectorPullThrough := I.sectorPullThrough
  pairModulusFeedsRadialContrast :=
    I.pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse :=
    I.triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse :=
    I.boundaryContactFeedsResidueResponse
  hAThetaAvailable := I.hAThetaAvailable_proof
  tUAThetaAvailable := I.tUAThetaAvailable_proof

/-- The filled response bridge uses exactly the intake hierarchy. -/
theorem response_hierarchy_eq_intake :
    I.toHermitianResponseBridge.hierarchy = I.intake.hierarchy :=
  rfl

/-- The filled response bridge uses exactly the intake phase/radial blocks. -/
theorem response_blocks_eq_intake :
    I.toHermitianResponseBridge.blocks = I.intake.phaseRadialBlocks :=
  rfl

/-- The filled response bridge uses exactly the supplied sector pull-through
target. -/
theorem response_sectorPullThrough_eq :
    I.toHermitianResponseBridge.sectorPullThrough =
      I.sectorPullThrough :=
  rfl

/-- The generalized-forces intake supplies the response vocabulary gate. -/
theorem sectorVocabularyAvailable :
    I.intake.sectorVocabularyAvailable :=
  I.sectorVocabularyAvailable_proof

/-- The generalized-forces intake supplies the response-calculus gate. -/
theorem responseCalculusAvailable :
    I.intake.responseCalculusAvailable :=
  I.responseCalculusAvailable_proof

/-- The bridge records that it is not claiming a fluid regularity theorem. -/
theorem noFluidRegularityTheoremClaimed :
    I.intake.noFluidRegularityTheoremClaimed :=
  I.noFluidRegularityTheoremClaimed_proof

/-- A generalized-forces source input fills the selected Hermitian response
theorem data target. -/
def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P where
  phaseContrast := I.phaseContrast
  boundaryChart := I.boundaryChart
  response := I.toHermitianResponseBridge
  pairModulusFeedsRadialContrast_proof :=
    I.pairModulusFeedsRadialContrast_proof
  triplePhaseFeedsAResponse_proof :=
    I.triplePhaseFeedsAResponse_proof
  boundaryContactFeedsResidueResponse_proof :=
    I.boundaryContactFeedsResidueResponse_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- The selected theorem data produced from the source input retains the
source phase/contrast data. -/
theorem selected_phaseContrast_eq :
    I.toSelectedHermitianResponseTheoremData.phaseContrast =
      I.phaseContrast :=
  rfl

/-- The selected theorem data produced from the source input retains the
source boundary chart. -/
theorem selected_boundaryChart_eq :
    I.toSelectedHermitianResponseTheoremData.boundaryChart =
      I.boundaryChart :=
  rfl

/-- The selected theorem data produced from the source input carries the
source response bridge. -/
theorem selected_response_eq :
    I.toSelectedHermitianResponseTheoremData.response =
      I.toHermitianResponseBridge :=
  rfl

/-- The source input proves that pair modulus feeds the radial/contrast
response channel in the selected theorem data. -/
theorem selected_pairModulusFeedsRadialContrast :
    (I.toSelectedHermitianResponseTheoremData.response).pairModulusFeedsRadialContrast :=
  I.pairModulusFeedsRadialContrast_proof

/-- The source input proves that triple phase feeds the `A` response channel in
the selected theorem data. -/
theorem selected_triplePhaseFeedsAResponse :
    (I.toSelectedHermitianResponseTheoremData.response).triplePhaseFeedsAResponse :=
  I.triplePhaseFeedsAResponse_proof

/-- The source input proves that boundary contact data feeds the residue
response channel in the selected theorem data. -/
theorem selected_boundaryContactFeedsResidueResponse :
    (I.toSelectedHermitianResponseTheoremData.response).boundaryContactFeedsResidueResponse :=
  I.boundaryContactFeedsResidueResponse_proof

/-- The selected theorem data inherits the generalized-forces `H_ATheta`
availability gate. -/
theorem selected_hAThetaAvailable :
    (I.toSelectedHermitianResponseTheoremData.response.blocks).hAThetaAvailable :=
  I.hAThetaAvailable_proof

/-- The selected theorem data inherits the generalized-forces `T_uATheta`
availability gate. -/
theorem selected_tUAThetaAvailable :
    (I.toSelectedHermitianResponseTheoremData.response.blocks).tUAThetaAvailable :=
  I.tUAThetaAvailable_proof

end GeneralizedForcesHermitianResponseInput

/-- Formula-level generalized-forces source target for the selected Hermitian
`CH2` calculus.

This is a provenance-oriented wrapper around
`GeneralizedForcesHermitianResponseInput`.  It fixes the response-direction
assignment used by the calculus and keeps the three source assertions
separate: pair modulus feeds the radial/contrast channel, triple phase feeds
the `A` channel, and boundary contact data feeds the contact-residue response
channel. -/
structure GeneralizedForcesCH2ResponseFormulaInput
    (P : ReproductionProblem.{u}) where
  phaseContrast : SelectedBranchHermitianPhaseContrastData P
  boundaryChart : BoundaryChartToFPL.{u, v} P
  intake : GeneralizedForces.GeneralizedForcesIntake.{u}
  sectorPullThrough :
    GeneralizedForces.SectorPullThroughTarget intake.hierarchy
  directionAssignment : HermitianCH2ResponseDirectionAssignment
  directionAssignment_is_standard :
    directionAssignment = standardHermitianCH2ResponseDirectionAssignment
  pairModulusFeedsRadialContrast : Prop
  triplePhaseFeedsAResponse : Prop
  boundaryContactFeedsResidueResponse : Prop
  sectorVocabularyAvailable_proof :
    intake.sectorVocabularyAvailable
  responseCalculusAvailable_proof :
    intake.responseCalculusAvailable
  noFluidRegularityTheoremClaimed_proof :
    intake.noFluidRegularityTheoremClaimed
  hAThetaAvailable_proof :
    intake.phaseRadialBlocks.hAThetaAvailable
  tUAThetaAvailable_proof :
    intake.phaseRadialBlocks.tUAThetaAvailable
  pairModulusFeedsRadialContrast_proof :
    pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse_proof :
    triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse_proof :
    boundaryContactFeedsResidueResponse
  connectionDirectionSplits_proof :
    sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    sectorPullThrough.tUAThetaPullsThrough

namespace GeneralizedForcesCH2ResponseFormulaInput

variable {P : ReproductionProblem.{u}}
  (I : GeneralizedForcesCH2ResponseFormulaInput.{u, v} P)

/-- Build formula-level generalized-forces response source data with the
standard `q,u,A,Theta` direction assignment filled by construction. -/
def ofStandardDirection
    (phaseContrast : SelectedBranchHermitianPhaseContrastData P)
    (boundaryChart : BoundaryChartToFPL.{u, v} P)
    (intake : GeneralizedForces.GeneralizedForcesIntake.{u})
    (sectorPullThrough :
      GeneralizedForces.SectorPullThroughTarget intake.hierarchy)
    (pairModulusFeedsRadialContrast : Prop)
    (triplePhaseFeedsAResponse : Prop)
    (boundaryContactFeedsResidueResponse : Prop)
    (sectorVocabularyAvailable_proof :
      intake.sectorVocabularyAvailable)
    (responseCalculusAvailable_proof :
      intake.responseCalculusAvailable)
    (noFluidRegularityTheoremClaimed_proof :
      intake.noFluidRegularityTheoremClaimed)
    (hAThetaAvailable_proof :
      intake.phaseRadialBlocks.hAThetaAvailable)
    (tUAThetaAvailable_proof :
      intake.phaseRadialBlocks.tUAThetaAvailable)
    (pairModulusFeedsRadialContrast_proof :
      pairModulusFeedsRadialContrast)
    (triplePhaseFeedsAResponse_proof :
      triplePhaseFeedsAResponse)
    (boundaryContactFeedsResidueResponse_proof :
      boundaryContactFeedsResidueResponse)
    (connectionDirectionSplits_proof :
      sectorPullThrough.connectionDirectionSplits)
    (firstResponsePullsThrough_proof :
      sectorPullThrough.firstResponsePullsThrough)
    (hAThetaPullsThrough_proof :
      sectorPullThrough.hAThetaPullsThrough)
    (tUAThetaPullsThrough_proof :
      sectorPullThrough.tUAThetaPullsThrough) :
    GeneralizedForcesCH2ResponseFormulaInput.{u, v} P where
  phaseContrast := phaseContrast
  boundaryChart := boundaryChart
  intake := intake
  sectorPullThrough := sectorPullThrough
  directionAssignment := standardHermitianCH2ResponseDirectionAssignment
  directionAssignment_is_standard := rfl
  pairModulusFeedsRadialContrast :=
    pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse := triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse :=
    boundaryContactFeedsResidueResponse
  sectorVocabularyAvailable_proof :=
    sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := hAThetaAvailable_proof
  tUAThetaAvailable_proof := tUAThetaAvailable_proof
  pairModulusFeedsRadialContrast_proof :=
    pairModulusFeedsRadialContrast_proof
  triplePhaseFeedsAResponse_proof :=
    triplePhaseFeedsAResponse_proof
  boundaryContactFeedsResidueResponse_proof :=
    boundaryContactFeedsResidueResponse_proof
  connectionDirectionSplits_proof :=
    connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    tUAThetaPullsThrough_proof

/-- Build formula-level generalized-forces response source data with the
standard `q,u,A,Theta` assignment and the three Hermitian response-channel
labels fixed by the checked phase/contrast and boundary-chart bridges.

The remaining inputs are the generalized-forces intake and pull-through gates.
-/
def ofCanonicalResponseChannels
    (phaseContrast : SelectedBranchHermitianPhaseContrastData P)
    (boundaryChart : BoundaryChartToFPL.{u, v} P)
    (intake : GeneralizedForces.GeneralizedForcesIntake.{u})
    (sectorPullThrough :
      GeneralizedForces.SectorPullThroughTarget intake.hierarchy)
    (sectorVocabularyAvailable_proof :
      intake.sectorVocabularyAvailable)
    (responseCalculusAvailable_proof :
      intake.responseCalculusAvailable)
    (noFluidRegularityTheoremClaimed_proof :
      intake.noFluidRegularityTheoremClaimed)
    (hAThetaAvailable_proof :
      intake.phaseRadialBlocks.hAThetaAvailable)
    (tUAThetaAvailable_proof :
      intake.phaseRadialBlocks.tUAThetaAvailable)
    (connectionDirectionSplits_proof :
      sectorPullThrough.connectionDirectionSplits)
    (firstResponsePullsThrough_proof :
      sectorPullThrough.firstResponsePullsThrough)
    (hAThetaPullsThrough_proof :
      sectorPullThrough.hAThetaPullsThrough)
    (tUAThetaPullsThrough_proof :
      sectorPullThrough.tUAThetaPullsThrough) :
    GeneralizedForcesCH2ResponseFormulaInput.{u, v} P :=
  ofStandardDirection
    phaseContrast
    boundaryChart
    intake
    sectorPullThrough
    (hermitianPairModulusFeedsRadialContrastStatement phaseContrast
      standardHermitianCH2ResponseDirectionAssignment)
    (hermitianTriplePhaseFeedsAResponseStatement phaseContrast
      standardHermitianCH2ResponseDirectionAssignment)
    (heisenbergBoundaryContactFeedsResidueResponseStatement boundaryChart
      standardHermitianCH2ResponseDirectionAssignment)
    sectorVocabularyAvailable_proof
    responseCalculusAvailable_proof
    noFluidRegularityTheoremClaimed_proof
    hAThetaAvailable_proof
    tUAThetaAvailable_proof
    (hermitianPairModulusFeedsRadialContrast phaseContrast
      standardHermitianCH2ResponseDirectionAssignment)
    (hermitianTriplePhaseFeedsAResponse phaseContrast
      standardHermitianCH2ResponseDirectionAssignment)
    (heisenbergBoundaryContactFeedsResidueResponse boundaryChart
      standardHermitianCH2ResponseDirectionAssignment)
    connectionDirectionSplits_proof
    firstResponsePullsThrough_proof
    hAThetaPullsThrough_proof
    tUAThetaPullsThrough_proof

/-- Formula-level CH2 response source input fills the checked generalized
forces Hermitian response input. -/
def toGeneralizedForcesHermitianResponseInput :
    GeneralizedForcesHermitianResponseInput.{u, v} P where
  phaseContrast := I.phaseContrast
  boundaryChart := I.boundaryChart
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  pairModulusFeedsRadialContrast := I.pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse := I.triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse :=
    I.boundaryContactFeedsResidueResponse
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  pairModulusFeedsRadialContrast_proof :=
    I.pairModulusFeedsRadialContrast_proof
  triplePhaseFeedsAResponse_proof :=
    I.triplePhaseFeedsAResponse_proof
  boundaryContactFeedsResidueResponse_proof :=
    I.boundaryContactFeedsResidueResponse_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- Formula-level CH2 response source input fills selected Hermitian response
theorem data. -/
def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  GeneralizedForcesHermitianResponseInput.toSelectedHermitianResponseTheoremData
    I.toGeneralizedForcesHermitianResponseInput

/-- The formula-level response source uses the standard `q,u,A,Theta`
assignment. -/
theorem responseDirectionAssignment_standard :
    I.directionAssignment = standardHermitianCH2ResponseDirectionAssignment :=
  I.directionAssignment_is_standard

/-- The formula-level response source exposes the generalized-forces sector
vocabulary gate. -/
theorem sectorVocabularyAvailable :
    I.intake.sectorVocabularyAvailable :=
  I.sectorVocabularyAvailable_proof

/-- The formula-level response source exposes the generalized-forces response
calculus gate. -/
theorem responseCalculusAvailable :
    I.intake.responseCalculusAvailable :=
  I.responseCalculusAvailable_proof

/-- The formula-level response source records that no fluid-regularity theorem
is claimed at this stage. -/
theorem noFluidRegularityTheoremClaimed :
    I.intake.noFluidRegularityTheoremClaimed :=
  I.noFluidRegularityTheoremClaimed_proof

/-- The formula-level response source proves that pair modulus feeds the
radial/contrast response channel. -/
theorem pairModulusFeedsRadialContrast_readout :
    I.pairModulusFeedsRadialContrast :=
  I.pairModulusFeedsRadialContrast_proof

/-- The formula-level response source proves that triple phase feeds the
`A` response channel. -/
theorem triplePhaseFeedsAResponse_readout :
    I.triplePhaseFeedsAResponse :=
  I.triplePhaseFeedsAResponse_proof

/-- The formula-level response source proves that boundary contact data feeds
the contact-residue response channel. -/
theorem boundaryContactFeedsResidueResponse_readout :
    I.boundaryContactFeedsResidueResponse :=
  I.boundaryContactFeedsResidueResponse_proof

/-- The formula-level response source exposes the connection-direction split
gate. -/
theorem connectionDirectionSplits :
    I.sectorPullThrough.connectionDirectionSplits :=
  I.connectionDirectionSplits_proof

/-- The formula-level response source exposes first-response pull-through. -/
theorem firstResponsePullsThrough :
    I.sectorPullThrough.firstResponsePullsThrough :=
  I.firstResponsePullsThrough_proof

/-- The formula-level response source exposes `H_ATheta` pull-through. -/
theorem hAThetaPullsThrough :
    I.sectorPullThrough.hAThetaPullsThrough :=
  I.hAThetaPullsThrough_proof

/-- The formula-level response source exposes `T_uATheta` pull-through. -/
theorem tUAThetaPullsThrough :
    I.sectorPullThrough.tUAThetaPullsThrough :=
  I.tUAThetaPullsThrough_proof

/-- The selected theorem data produced from the formula source retains the
pair-modulus radial/contrast provenance assertion. -/
theorem selected_pairModulusFeedsRadialContrast :
    (I.toSelectedHermitianResponseTheoremData.response).pairModulusFeedsRadialContrast :=
  I.pairModulusFeedsRadialContrast_proof

/-- The selected theorem data produced from the formula source retains the
triple-phase `A`-response provenance assertion. -/
theorem selected_triplePhaseFeedsAResponse :
    (I.toSelectedHermitianResponseTheoremData.response).triplePhaseFeedsAResponse :=
  I.triplePhaseFeedsAResponse_proof

/-- The selected theorem data produced from the formula source retains the
boundary-contact residue-response provenance assertion. -/
theorem selected_boundaryContactFeedsResidueResponse :
    (I.toSelectedHermitianResponseTheoremData.response).boundaryContactFeedsResidueResponse :=
  I.boundaryContactFeedsResidueResponse_proof

/-- The formula-level response source exposes the selected `H_ATheta`
availability gate. -/
theorem selected_hAThetaAvailable :
    (GeneralizedForcesCH2ResponseFormulaInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.hAThetaAvailable :=
  I.hAThetaAvailable_proof

/-- The formula-level response source exposes the selected `T_uATheta`
availability gate. -/
theorem selected_tUAThetaAvailable :
    (GeneralizedForcesCH2ResponseFormulaInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.tUAThetaAvailable :=
  I.tUAThetaAvailable_proof

end GeneralizedForcesCH2ResponseFormulaInput

/-- Branch-level generalized-forces response source.

This wrapper removes the final assembly ambiguity about which boundary chart
and phase/contrast data the generalized-forces response source is using.  The
response phase/contrast data is definitionally the one produced by the
selected-kernel branch source, and the response boundary chart is
definitionally the one produced by the selected-boundary formula source. -/
structure SelectedCH2BranchResponseFormulaInput
    (P : ReproductionProblem.{u}) where
  boundaryFormulaSource :
    SelectedHeisenbergContactAngularFormulaInput.{u, v} P
  kernelFormulaSource :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P
  intake : GeneralizedForces.GeneralizedForcesIntake.{u}
  sectorPullThrough :
    GeneralizedForces.SectorPullThroughTarget intake.hierarchy
  directionAssignment : HermitianCH2ResponseDirectionAssignment
  directionAssignment_is_standard :
    directionAssignment = standardHermitianCH2ResponseDirectionAssignment
  pairModulusFeedsRadialContrast : Prop
  triplePhaseFeedsAResponse : Prop
  boundaryContactFeedsResidueResponse : Prop
  sectorVocabularyAvailable_proof :
    intake.sectorVocabularyAvailable
  responseCalculusAvailable_proof :
    intake.responseCalculusAvailable
  noFluidRegularityTheoremClaimed_proof :
    intake.noFluidRegularityTheoremClaimed
  hAThetaAvailable_proof :
    intake.phaseRadialBlocks.hAThetaAvailable
  tUAThetaAvailable_proof :
    intake.phaseRadialBlocks.tUAThetaAvailable
  pairModulusFeedsRadialContrast_proof :
    pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse_proof :
    triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse_proof :
    boundaryContactFeedsResidueResponse
  connectionDirectionSplits_proof :
    sectorPullThrough.connectionDirectionSplits
  firstResponsePullsThrough_proof :
    sectorPullThrough.firstResponsePullsThrough
  hAThetaPullsThrough_proof :
    sectorPullThrough.hAThetaPullsThrough
  tUAThetaPullsThrough_proof :
    sectorPullThrough.tUAThetaPullsThrough

namespace SelectedCH2BranchResponseFormulaInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2BranchResponseFormulaInput.{u, v} P)

/-- Build branch-level generalized-forces response source data with the
standard `q,u,A,Theta` direction assignment filled by construction. -/
def ofStandardDirection
    (boundaryFormulaSource :
      SelectedHeisenbergContactAngularFormulaInput.{u, v} P)
    (kernelFormulaSource :
      SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P)
    (intake : GeneralizedForces.GeneralizedForcesIntake.{u})
    (sectorPullThrough :
      GeneralizedForces.SectorPullThroughTarget intake.hierarchy)
    (pairModulusFeedsRadialContrast : Prop)
    (triplePhaseFeedsAResponse : Prop)
    (boundaryContactFeedsResidueResponse : Prop)
    (sectorVocabularyAvailable_proof :
      intake.sectorVocabularyAvailable)
    (responseCalculusAvailable_proof :
      intake.responseCalculusAvailable)
    (noFluidRegularityTheoremClaimed_proof :
      intake.noFluidRegularityTheoremClaimed)
    (hAThetaAvailable_proof :
      intake.phaseRadialBlocks.hAThetaAvailable)
    (tUAThetaAvailable_proof :
      intake.phaseRadialBlocks.tUAThetaAvailable)
    (pairModulusFeedsRadialContrast_proof :
      pairModulusFeedsRadialContrast)
    (triplePhaseFeedsAResponse_proof :
      triplePhaseFeedsAResponse)
    (boundaryContactFeedsResidueResponse_proof :
      boundaryContactFeedsResidueResponse)
    (connectionDirectionSplits_proof :
      sectorPullThrough.connectionDirectionSplits)
    (firstResponsePullsThrough_proof :
      sectorPullThrough.firstResponsePullsThrough)
    (hAThetaPullsThrough_proof :
      sectorPullThrough.hAThetaPullsThrough)
    (tUAThetaPullsThrough_proof :
      sectorPullThrough.tUAThetaPullsThrough) :
    SelectedCH2BranchResponseFormulaInput.{u, v} P where
  boundaryFormulaSource := boundaryFormulaSource
  kernelFormulaSource := kernelFormulaSource
  intake := intake
  sectorPullThrough := sectorPullThrough
  directionAssignment := standardHermitianCH2ResponseDirectionAssignment
  directionAssignment_is_standard := rfl
  pairModulusFeedsRadialContrast :=
    pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse := triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse :=
    boundaryContactFeedsResidueResponse
  sectorVocabularyAvailable_proof :=
    sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := hAThetaAvailable_proof
  tUAThetaAvailable_proof := tUAThetaAvailable_proof
  pairModulusFeedsRadialContrast_proof :=
    pairModulusFeedsRadialContrast_proof
  triplePhaseFeedsAResponse_proof :=
    triplePhaseFeedsAResponse_proof
  boundaryContactFeedsResidueResponse_proof :=
    boundaryContactFeedsResidueResponse_proof
  connectionDirectionSplits_proof :=
    connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    tUAThetaPullsThrough_proof

/-- Build branch-level response source data with the standard direction
assignment and canonical response-channel labels induced by the embedded
selected-kernel and selected-boundary formula sources.

The remaining inputs are exactly the generalized-forces intake and
sector-pull-through gates. -/
noncomputable def ofCanonicalResponseChannels
    (boundaryFormulaSource :
      SelectedHeisenbergContactAngularFormulaInput.{u, v} P)
    (kernelFormulaSource :
      SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P)
    (intake : GeneralizedForces.GeneralizedForcesIntake.{u})
    (sectorPullThrough :
      GeneralizedForces.SectorPullThroughTarget intake.hierarchy)
    (sectorVocabularyAvailable_proof :
      intake.sectorVocabularyAvailable)
    (responseCalculusAvailable_proof :
      intake.responseCalculusAvailable)
    (noFluidRegularityTheoremClaimed_proof :
      intake.noFluidRegularityTheoremClaimed)
    (hAThetaAvailable_proof :
      intake.phaseRadialBlocks.hAThetaAvailable)
    (tUAThetaAvailable_proof :
      intake.phaseRadialBlocks.tUAThetaAvailable)
    (connectionDirectionSplits_proof :
      sectorPullThrough.connectionDirectionSplits)
    (firstResponsePullsThrough_proof :
      sectorPullThrough.firstResponsePullsThrough)
    (hAThetaPullsThrough_proof :
      sectorPullThrough.hAThetaPullsThrough)
    (tUAThetaPullsThrough_proof :
      sectorPullThrough.tUAThetaPullsThrough) :
    SelectedCH2BranchResponseFormulaInput.{u, v} P :=
  ofStandardDirection
    boundaryFormulaSource
    kernelFormulaSource
    intake
    sectorPullThrough
    (hermitianPairModulusFeedsRadialContrastStatement
      kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData
      standardHermitianCH2ResponseDirectionAssignment)
    (hermitianTriplePhaseFeedsAResponseStatement
      kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData
      standardHermitianCH2ResponseDirectionAssignment)
    (heisenbergBoundaryContactFeedsResidueResponseStatement
      (boundaryFormulaSource.toNaturalHeisenbergContactAngularSourceInput).toBoundaryChartToFPL
      standardHermitianCH2ResponseDirectionAssignment)
    sectorVocabularyAvailable_proof
    responseCalculusAvailable_proof
    noFluidRegularityTheoremClaimed_proof
    hAThetaAvailable_proof
    tUAThetaAvailable_proof
    (hermitianPairModulusFeedsRadialContrast
      kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData
      standardHermitianCH2ResponseDirectionAssignment)
    (hermitianTriplePhaseFeedsAResponse
      kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData
      standardHermitianCH2ResponseDirectionAssignment)
    (heisenbergBoundaryContactFeedsResidueResponse
      (boundaryFormulaSource.toNaturalHeisenbergContactAngularSourceInput).toBoundaryChartToFPL
      standardHermitianCH2ResponseDirectionAssignment)
    connectionDirectionSplits_proof
    firstResponsePullsThrough_proof
    hAThetaPullsThrough_proof
    tUAThetaPullsThrough_proof

/-- The selected phase/contrast data used by this response source is produced
by the selected-kernel branch formula source. -/
noncomputable def phaseContrast :
    SelectedBranchHermitianPhaseContrastData P :=
  I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData

/-- The selected boundary chart used by this response source is produced by
the selected-boundary formula source. -/
noncomputable def boundaryChart : BoundaryChartToFPL.{u, v} P :=
  (I.boundaryFormulaSource.toNaturalHeisenbergContactAngularSourceInput).toBoundaryChartToFPL

/-- The branch-level response source fills the formula-level generalized-forces
response input with its phase/contrast and boundary chart fixed by the branch
sources. -/
noncomputable def toGeneralizedForcesCH2ResponseFormulaInput :
    GeneralizedForcesCH2ResponseFormulaInput.{u, v} P where
  phaseContrast := I.phaseContrast
  boundaryChart := I.boundaryChart
  intake := I.intake
  sectorPullThrough := I.sectorPullThrough
  directionAssignment := I.directionAssignment
  directionAssignment_is_standard := I.directionAssignment_is_standard
  pairModulusFeedsRadialContrast :=
    I.pairModulusFeedsRadialContrast
  triplePhaseFeedsAResponse := I.triplePhaseFeedsAResponse
  boundaryContactFeedsResidueResponse :=
    I.boundaryContactFeedsResidueResponse
  sectorVocabularyAvailable_proof :=
    I.sectorVocabularyAvailable_proof
  responseCalculusAvailable_proof :=
    I.responseCalculusAvailable_proof
  noFluidRegularityTheoremClaimed_proof :=
    I.noFluidRegularityTheoremClaimed_proof
  hAThetaAvailable_proof := I.hAThetaAvailable_proof
  tUAThetaAvailable_proof := I.tUAThetaAvailable_proof
  pairModulusFeedsRadialContrast_proof :=
    I.pairModulusFeedsRadialContrast_proof
  triplePhaseFeedsAResponse_proof :=
    I.triplePhaseFeedsAResponse_proof
  boundaryContactFeedsResidueResponse_proof :=
    I.boundaryContactFeedsResidueResponse_proof
  connectionDirectionSplits_proof :=
    I.connectionDirectionSplits_proof
  firstResponsePullsThrough_proof :=
    I.firstResponsePullsThrough_proof
  hAThetaPullsThrough_proof :=
    I.hAThetaPullsThrough_proof
  tUAThetaPullsThrough_proof :=
    I.tUAThetaPullsThrough_proof

/-- The branch-level response source fills selected Hermitian response theorem
data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  I.toGeneralizedForcesCH2ResponseFormulaInput.toSelectedHermitianResponseTheoremData

/-- The produced formula-level response source uses the selected-kernel
phase/contrast data by construction. -/
theorem response_phaseContrast_eq_kernel :
    I.toGeneralizedForcesCH2ResponseFormulaInput.phaseContrast =
      I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData :=
  rfl

/-- The produced formula-level response source uses the selected-boundary
chart by construction. -/
theorem response_boundaryChart_eq_boundary :
    I.toGeneralizedForcesCH2ResponseFormulaInput.boundaryChart =
      (I.boundaryFormulaSource.toNaturalHeisenbergContactAngularSourceInput).toBoundaryChartToFPL :=
  rfl

/-- The branch-level response source uses the standard `q,u,A,Theta`
assignment. -/
theorem responseDirectionAssignment_standard :
    I.directionAssignment = standardHermitianCH2ResponseDirectionAssignment :=
  I.directionAssignment_is_standard

/-- The branch-level response source exposes the generalized-forces sector
vocabulary gate. -/
theorem sectorVocabularyAvailable :
    I.intake.sectorVocabularyAvailable :=
  I.sectorVocabularyAvailable_proof

/-- The branch-level response source exposes the generalized-forces response
calculus gate. -/
theorem responseCalculusAvailable :
    I.intake.responseCalculusAvailable :=
  I.responseCalculusAvailable_proof

/-- The branch-level response source records that no fluid-regularity theorem is
claimed at this stage. -/
theorem noFluidRegularityTheoremClaimed :
    I.intake.noFluidRegularityTheoremClaimed :=
  I.noFluidRegularityTheoremClaimed_proof

/-- The branch-level response source exposes the connection-direction split
gate. -/
theorem connectionDirectionSplits :
    I.sectorPullThrough.connectionDirectionSplits :=
  I.connectionDirectionSplits_proof

/-- The branch-level response source exposes first-response pull-through. -/
theorem firstResponsePullsThrough :
    I.sectorPullThrough.firstResponsePullsThrough :=
  I.firstResponsePullsThrough_proof

/-- The branch-level response source exposes `H_ATheta` pull-through. -/
theorem hAThetaPullsThrough :
    I.sectorPullThrough.hAThetaPullsThrough :=
  I.hAThetaPullsThrough_proof

/-- The branch-level response source exposes `T_uATheta` pull-through. -/
theorem tUAThetaPullsThrough :
    I.sectorPullThrough.tUAThetaPullsThrough :=
  I.tUAThetaPullsThrough_proof

/-- The selected theorem data produced from the branch source retains the
pair-modulus radial/contrast provenance assertion. -/
theorem selected_pairModulusFeedsRadialContrast :
    (I.toSelectedHermitianResponseTheoremData.response).pairModulusFeedsRadialContrast :=
  I.pairModulusFeedsRadialContrast_proof

/-- The selected theorem data produced from the branch source retains the
triple-phase `A`-response provenance assertion. -/
theorem selected_triplePhaseFeedsAResponse :
    (I.toSelectedHermitianResponseTheoremData.response).triplePhaseFeedsAResponse :=
  I.triplePhaseFeedsAResponse_proof

/-- The selected theorem data produced from the branch source retains the
boundary-contact residue-response provenance assertion. -/
theorem selected_boundaryContactFeedsResidueResponse :
    (I.toSelectedHermitianResponseTheoremData.response).boundaryContactFeedsResidueResponse :=
  I.boundaryContactFeedsResidueResponse_proof

/-- Branch-level response data inherits the `H_ATheta` availability gate. -/
theorem selected_hAThetaAvailable :
    (I.toSelectedHermitianResponseTheoremData.response.blocks).hAThetaAvailable :=
  I.hAThetaAvailable_proof

/-- Branch-level response data inherits the `T_uATheta` availability gate. -/
theorem selected_tUAThetaAvailable :
    (I.toSelectedHermitianResponseTheoremData.response.blocks).tUAThetaAvailable :=
  I.tUAThetaAvailable_proof

/-- Branch-level response data records that pair modulus feeds the
radial/contrast response channel. -/
theorem pairModulusFeedsRadialContrast_readout :
    I.pairModulusFeedsRadialContrast :=
  I.pairModulusFeedsRadialContrast_proof

/-- Branch-level response data records that triple phase feeds the `A`
response channel. -/
theorem triplePhaseFeedsAResponse_readout :
    I.triplePhaseFeedsAResponse :=
  I.triplePhaseFeedsAResponse_proof

/-- Branch-level response data records that boundary contact data feeds the
contact-residue response channel. -/
theorem boundaryContactFeedsResidueResponse_readout :
    I.boundaryContactFeedsResidueResponse :=
  I.boundaryContactFeedsResidueResponse_proof

end SelectedCH2BranchResponseFormulaInput

/-- Final source assembly target for the selected `CH2` closure calculus.

This object is intentionally still an input target: it does not manufacture the
analytic boundary chart, the selected-kernel split, or the generalized-forces
source theorem.  Instead it states the exact compatibility needed among those
three source packages.  Once filled, it gives one checked route from the
Hermitian boundary/contact source, the left-normalized selected-kernel source,
and the generalized-forces source input to the selected response theorem data.
-/
structure SelectedCH2ClosureCalculusSourceInput
    (P : ReproductionProblem.{u}) where
  boundarySource : HeisenbergContactAngularSourceInput.{u, v} P
  kernelSource : LeftNormalizedHermitianBallKernelSplitInput P
  responseSource : GeneralizedForcesHermitianResponseInput.{u, v} P
  response_phaseContrast_eq_kernel :
    responseSource.phaseContrast =
      LeftNormalizedHermitianBallKernelSplitInput.toSelectedBranchHermitianPhaseContrastData
        kernelSource
  response_boundaryChart_eq_boundary :
    responseSource.boundaryChart =
      HeisenbergContactAngularSourceInput.toBoundaryChartToFPL boundarySource

namespace SelectedCH2ClosureCalculusSourceInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2ClosureCalculusSourceInput.{u, v} P)

/-- The assembled source input exposes the selected boundary chart. -/
noncomputable def boundaryChart : BoundaryChartToFPL.{u, v} P :=
  I.boundarySource.toBoundaryChartToFPL

/-- The assembled source input exposes the selected phase/contrast data. -/
noncomputable def phaseContrast :
    SelectedBranchHermitianPhaseContrastData P :=
  I.kernelSource.toSelectedBranchHermitianPhaseContrastData

/-- The assembled source input exposes the selected response theorem data. -/
def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  I.responseSource.toSelectedHermitianResponseTheoremData

/-- The assembled response theorem data uses the phase/contrast data produced
by the selected-kernel source input. -/
theorem response_phaseContrast_matches_kernel :
    I.toSelectedHermitianResponseTheoremData.phaseContrast =
      I.phaseContrast := by
  calc
    I.toSelectedHermitianResponseTheoremData.phaseContrast =
        I.responseSource.phaseContrast := rfl
    _ = I.phaseContrast := I.response_phaseContrast_eq_kernel

/-- The assembled response theorem data uses the boundary chart produced by
the Heisenberg/contact source input. -/
theorem response_boundaryChart_matches_boundary :
    I.toSelectedHermitianResponseTheoremData.boundaryChart =
      I.boundaryChart := by
  calc
    I.toSelectedHermitianResponseTheoremData.boundaryChart =
        I.responseSource.boundaryChart := rfl
    _ = I.boundaryChart := I.response_boundaryChart_eq_boundary

/-- The assembled source input supplies the FPL boundary/contact bridge. -/
noncomputable def boundaryContactBridge :
    BoundaryContactSpreadFPLBridge.{u, v} P :=
  I.boundaryChart.toBridge

/-- The assembled source input supplies FPL Euler-cancellation data from the
selected-kernel phase/contrast source. -/
noncomputable def toEulerCancellationData
    (realizedBranch : P.Point -> P.Point -> Prop) :
    NoFreeParameters.EulerCancellationData P :=
  I.phaseContrast.toEulerCancellationData realizedBranch

/-- The assembled selected-kernel source gives pointwise Euler cancellation on
the chosen realized branch. -/
theorem eulerDefect_eq_zero
    (realizedBranch : P.Point -> P.Point -> Prop)
    {z w : P.Point} (hBranch : realizedBranch z w) :
    (I.toEulerCancellationData realizedBranch).eulerDefect z w = 0 :=
  I.phaseContrast.eulerDefect_eq_zero realizedBranch hBranch

/-- The assembled source input inherits the `H_ATheta` availability gate from
the generalized-forces source package. -/
theorem hAThetaAvailable :
    I.toSelectedHermitianResponseTheoremData.response.blocks.hAThetaAvailable :=
  I.responseSource.selected_hAThetaAvailable

/-- The assembled source input inherits the `T_uATheta` availability gate from
the generalized-forces source package. -/
theorem tUAThetaAvailable :
    I.toSelectedHermitianResponseTheoremData.response.blocks.tUAThetaAvailable :=
  I.responseSource.selected_tUAThetaAvailable

end SelectedCH2ClosureCalculusSourceInput

/-- Formula-level final source assembly target.

This wrapper consumes the sharper source packages introduced for the selected
kernel and generalized-forces response.  Its constructor produces the earlier
`SelectedCH2ClosureCalculusSourceInput`, so all checked assembly consequences
remain available. -/
structure SelectedCH2ClosureCalculusFormulaSourceInput
    (P : ReproductionProblem.{u}) where
  boundarySource : HeisenbergContactAngularSourceInput.{u, v} P
  kernelFormulaSource : SelectedBallLeftNormalizedFormulaInput P
  responseFormulaSource :
    GeneralizedForcesCH2ResponseFormulaInput.{u, v} P
  response_phaseContrast_eq_kernel :
    responseFormulaSource.phaseContrast =
      SelectedBallLeftNormalizedFormulaInput.toSelectedBranchHermitianPhaseContrastData
        kernelFormulaSource
  response_boundaryChart_eq_boundary :
    responseFormulaSource.boundaryChart =
      HeisenbergContactAngularSourceInput.toBoundaryChartToFPL boundarySource

namespace SelectedCH2ClosureCalculusFormulaSourceInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2ClosureCalculusFormulaSourceInput.{u, v} P)

/-- The formula-level source assembly fills the checked lower-level assembly
target. -/
noncomputable def toSelectedCH2ClosureCalculusSourceInput :
    SelectedCH2ClosureCalculusSourceInput.{u, v} P where
  boundarySource := I.boundarySource
  kernelSource :=
    I.kernelFormulaSource.toLeftNormalizedHermitianBallKernelSplitInput
  responseSource :=
    I.responseFormulaSource.toGeneralizedForcesHermitianResponseInput
  response_phaseContrast_eq_kernel :=
    I.response_phaseContrast_eq_kernel
  response_boundaryChart_eq_boundary :=
    I.response_boundaryChart_eq_boundary

/-- Formula-level assembly exposes selected response theorem data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  SelectedCH2ClosureCalculusSourceInput.toSelectedHermitianResponseTheoremData
    I.toSelectedCH2ClosureCalculusSourceInput

/-- Formula-level assembly inherits the `H_ATheta` availability gate. -/
theorem hAThetaAvailable :
    (SelectedCH2ClosureCalculusFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.hAThetaAvailable :=
  SelectedCH2ClosureCalculusSourceInput.hAThetaAvailable
    I.toSelectedCH2ClosureCalculusSourceInput

/-- Formula-level assembly inherits the `T_uATheta` availability gate. -/
theorem tUAThetaAvailable :
    (SelectedCH2ClosureCalculusFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.tUAThetaAvailable :=
  SelectedCH2ClosureCalculusSourceInput.tUAThetaAvailable
    I.toSelectedCH2ClosureCalculusSourceInput

end SelectedCH2ClosureCalculusFormulaSourceInput

/-- Natural formula-level final source assembly target.

This is the sharper end-to-end source package: the boundary side must satisfy
the natural Heisenberg/contact constraints, the kernel side must satisfy the
natural selected-ball left-normalized constraints, and the generalized-forces
source must use exactly those two resulting packages. -/
structure SelectedCH2ClosureCalculusNaturalFormulaSourceInput
    (P : ReproductionProblem.{u}) where
  boundaryNaturalSource : NaturalHeisenbergContactAngularSourceInput.{u, v} P
  kernelNaturalSource : NaturalSelectedBallLeftNormalizedSourceInput P
  responseFormulaSource :
    GeneralizedForcesCH2ResponseFormulaInput.{u, v} P
  response_phaseContrast_eq_kernel :
    responseFormulaSource.phaseContrast =
      NaturalSelectedBallLeftNormalizedSourceInput.toSelectedBranchHermitianPhaseContrastData
        kernelNaturalSource
  response_boundaryChart_eq_boundary :
    responseFormulaSource.boundaryChart =
      NaturalHeisenbergContactAngularSourceInput.toBoundaryChartToFPL
        boundaryNaturalSource

namespace SelectedCH2ClosureCalculusNaturalFormulaSourceInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2ClosureCalculusNaturalFormulaSourceInput.{u, v} P)

/-- The natural formula-level source assembly forgets to the formula-level
assembly target. -/
noncomputable def toSelectedCH2ClosureCalculusFormulaSourceInput :
    SelectedCH2ClosureCalculusFormulaSourceInput.{u, v} P where
  boundarySource :=
    I.boundaryNaturalSource.toHeisenbergContactAngularSourceInput
  kernelFormulaSource :=
    I.kernelNaturalSource.toSelectedBallLeftNormalizedFormulaInput
  responseFormulaSource := I.responseFormulaSource
  response_phaseContrast_eq_kernel :=
    I.response_phaseContrast_eq_kernel
  response_boundaryChart_eq_boundary :=
    I.response_boundaryChart_eq_boundary

/-- Natural formula-level assembly exposes selected response theorem data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  SelectedCH2ClosureCalculusFormulaSourceInput.toSelectedHermitianResponseTheoremData
    I.toSelectedCH2ClosureCalculusFormulaSourceInput

/-- Natural formula-level assembly inherits the `H_ATheta` availability gate. -/
theorem hAThetaAvailable :
    (SelectedCH2ClosureCalculusNaturalFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.hAThetaAvailable :=
  SelectedCH2ClosureCalculusFormulaSourceInput.hAThetaAvailable
    I.toSelectedCH2ClosureCalculusFormulaSourceInput

/-- Natural formula-level assembly inherits the `T_uATheta` availability gate. -/
theorem tUAThetaAvailable :
    (SelectedCH2ClosureCalculusNaturalFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.tUAThetaAvailable :=
  SelectedCH2ClosureCalculusFormulaSourceInput.tUAThetaAvailable
    I.toSelectedCH2ClosureCalculusFormulaSourceInput

/-- Natural formula-level assembly exposes the finite-chart Heisenberg contact
density normalization. -/
theorem finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    I.boundaryNaturalSource.source.heisenbergContactVolumeDensity
      (ULift.up (some p)) = 4 :=
  I.boundaryNaturalSource.finite_contactVolumeDensity_eq_four p

/-- Natural formula-level assembly exposes that the selected-boundary chart is
the projectivized standard Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    I.boundaryNaturalSource.chart_is_projectivized_standardLift :=
  I.boundaryNaturalSource.chart_is_projectivized_standardLift_readout

/-- Natural formula-level assembly exposes the analytic contact-density
interpretation. -/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    I.boundaryNaturalSource.contactDensity_is_theta_wedge_dtheta :=
  I.boundaryNaturalSource.contactDensity_is_theta_wedge_dtheta_readout

/-- Natural formula-level assembly exposes the canonical left-normalized
power-ratio formula behind the selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    I.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio I.kernelNaturalSource.formula.closedForm z w :=
  I.kernelNaturalSource.selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    z w

/-- Natural formula-level assembly exposes diagonal normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    I.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z z =
      1 :=
  I.kernelNaturalSource.selected_normalizedOverlap_self z

/-- Natural formula-level assembly exposes center-left normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.kernelNaturalSource.formula.closedForm.center w = 1 :=
  I.kernelNaturalSource.selected_normalizedOverlap_center_left w

/-- Natural formula-level assembly exposes the selected-kernel normalized
overlap factorization. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    I.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.kernelNaturalSource.formula.hermitianPairPhase z w *
        I.kernelNaturalSource.formula.contrastProfile
          (I.kernelNaturalSource.formula.selectedContrast z w) :=
  I.kernelNaturalSource.selected_normalizedOverlap_eq_phase_contrast z w

end SelectedCH2ClosureCalculusNaturalFormulaSourceInput

/-- Provenance-aware final source assembly target.

This is the preferred final source gate for the selected `CH2` calculus.  It
combines the natural Heisenberg/contact source, the provenance-aware
selected-ball kernel source, and the formula-level generalized-forces response
source, while requiring the boundary and kernel packages to use the same
selected FPL branch provenance. -/
structure SelectedCH2ClosureCalculusProvenancedFormulaSourceInput
    (P : ReproductionProblem.{u}) where
  boundaryNaturalSource : NaturalHeisenbergContactAngularSourceInput.{u, v} P
  kernelProvenancedSource :
    ProvenancedSelectedBallLeftNormalizedSourceInput.{u, v} P
  responseFormulaSource :
    GeneralizedForcesCH2ResponseFormulaInput.{u, v} P
  boundary_provenance_eq_kernel :
    boundaryNaturalSource.provenance = kernelProvenancedSource.provenance
  response_phaseContrast_eq_kernel :
    responseFormulaSource.phaseContrast =
      ProvenancedSelectedBallLeftNormalizedSourceInput.toSelectedBranchHermitianPhaseContrastData
        kernelProvenancedSource
  response_boundaryChart_eq_boundary :
    responseFormulaSource.boundaryChart =
      NaturalHeisenbergContactAngularSourceInput.toBoundaryChartToFPL
        boundaryNaturalSource

namespace SelectedCH2ClosureCalculusProvenancedFormulaSourceInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.{u, v} P)

/-- Forget selected-branch provenance to the natural formula-level final
assembly target. -/
noncomputable def toSelectedCH2ClosureCalculusNaturalFormulaSourceInput :
    SelectedCH2ClosureCalculusNaturalFormulaSourceInput.{u, v} P where
  boundaryNaturalSource := I.boundaryNaturalSource
  kernelNaturalSource :=
    I.kernelProvenancedSource.toNaturalSelectedBallLeftNormalizedSourceInput
  responseFormulaSource := I.responseFormulaSource
  response_phaseContrast_eq_kernel := by
    simpa [ProvenancedSelectedBallLeftNormalizedSourceInput.toSelectedBranchHermitianPhaseContrastData,
      ProvenancedSelectedBallLeftNormalizedSourceInput.toNaturalSelectedBallLeftNormalizedSourceInput]
      using I.response_phaseContrast_eq_kernel
  response_boundaryChart_eq_boundary :=
    I.response_boundaryChart_eq_boundary

/-- Provenanced final assembly exposes selected response theorem data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  SelectedCH2ClosureCalculusNaturalFormulaSourceInput.toSelectedHermitianResponseTheoremData
    I.toSelectedCH2ClosureCalculusNaturalFormulaSourceInput

/-- The boundary and selected-kernel packages use the same FPL-selected branch
provenance. -/
theorem boundaryProvenance_eq_kernelProvenance :
    I.boundaryNaturalSource.provenance =
      I.kernelProvenancedSource.provenance :=
  I.boundary_provenance_eq_kernel

/-- The boundary contact residue is the standard residue of the same selected
FPL branch used by the kernel source. -/
theorem boundaryContactResidue_eq_kernelSelectedResidue :
    I.boundaryNaturalSource.source.contactResidue =
      I.kernelProvenancedSource.provenance.standardContactResidue := by
  calc
    I.boundaryNaturalSource.source.contactResidue =
        I.boundaryNaturalSource.provenance.standardContactResidue :=
      I.boundaryNaturalSource.contactResidue_eq_selected
    _ = I.kernelProvenancedSource.provenance.standardContactResidue := by
      rw [I.boundary_provenance_eq_kernel]

/-- The boundary bridge contact residue is also the standard residue of the
same selected FPL branch used by the kernel source. -/
theorem boundaryBridgeContactResidue_eq_kernelSelectedResidue :
    I.boundaryNaturalSource.source.bridge.contactResidue =
      I.kernelProvenancedSource.provenance.standardContactResidue := by
  calc
    I.boundaryNaturalSource.source.bridge.contactResidue =
        I.boundaryNaturalSource.provenance.standardContactResidue :=
      I.boundaryNaturalSource.sourceBridge_contactResidue_eq_selected
    _ = I.kernelProvenancedSource.provenance.standardContactResidue := by
      rw [I.boundary_provenance_eq_kernel]

/-- Provenanced final assembly inherits the `H_ATheta` availability gate. -/
theorem hAThetaAvailable :
    (SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.hAThetaAvailable :=
  SelectedCH2ClosureCalculusNaturalFormulaSourceInput.hAThetaAvailable
    I.toSelectedCH2ClosureCalculusNaturalFormulaSourceInput

/-- Provenanced final assembly inherits the `T_uATheta` availability gate. -/
theorem tUAThetaAvailable :
    (SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.tUAThetaAvailable :=
  SelectedCH2ClosureCalculusNaturalFormulaSourceInput.tUAThetaAvailable
    I.toSelectedCH2ClosureCalculusNaturalFormulaSourceInput

/-- Provenanced final assembly exposes the finite-chart Heisenberg contact
density normalization. -/
theorem finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    I.boundaryNaturalSource.source.heisenbergContactVolumeDensity
      (ULift.up (some p)) = 4 :=
  I.boundaryNaturalSource.finite_contactVolumeDensity_eq_four p

/-- Provenanced final assembly exposes that the selected-boundary chart is the
projectivized standard Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    I.boundaryNaturalSource.chart_is_projectivized_standardLift :=
  I.boundaryNaturalSource.chart_is_projectivized_standardLift_readout

/-- Provenanced final assembly exposes the analytic contact-density
interpretation. -/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    I.boundaryNaturalSource.contactDensity_is_theta_wedge_dtheta :=
  I.boundaryNaturalSource.contactDensity_is_theta_wedge_dtheta_readout

/-- Provenanced final assembly exposes the canonical left-normalized
power-ratio formula behind the selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    I.kernelProvenancedSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio
        I.kernelProvenancedSource.naturalSource.formula.closedForm z w :=
  I.kernelProvenancedSource.selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    z w

/-- Provenanced final assembly exposes diagonal normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    I.kernelProvenancedSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z z =
      1 :=
  I.kernelProvenancedSource.selected_normalizedOverlap_self z

/-- Provenanced final assembly exposes center-left normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.kernelProvenancedSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.kernelProvenancedSource.naturalSource.formula.closedForm.center w = 1 :=
  I.kernelProvenancedSource.selected_normalizedOverlap_center_left w

/-- Provenanced final assembly exposes the selected-kernel normalized-overlap
factorization. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    I.kernelProvenancedSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.kernelProvenancedSource.naturalSource.formula.hermitianPairPhase z w *
        I.kernelProvenancedSource.naturalSource.formula.contrastProfile
          (I.kernelProvenancedSource.naturalSource.formula.selectedContrast z w) :=
  I.kernelProvenancedSource.selected_normalizedOverlap_eq_phase_contrast z w

/-- The selected-kernel closed form in the final assembly is the selected FPL
boundary power-law model kernel. -/
theorem closedForm_modelKernel_matches_boundaryPowerLaw :
    I.kernelProvenancedSource.naturalSource.formula.closedForm.modelKernel =
      I.kernelProvenancedSource.provenance.boundaryModel.powerLaw.modelKernel :=
  I.kernelProvenancedSource.closedForm_modelKernel_matches_boundaryPowerLaw

/-- The selected-kernel closed-form exponent in the final assembly is the
selected FPL boundary power-law exponent. -/
theorem closedForm_exponent_matches_boundaryPowerLaw :
    I.kernelProvenancedSource.naturalSource.formula.closedForm.exponent =
      I.kernelProvenancedSource.provenance.boundaryModel.powerLaw.exponent :=
  I.kernelProvenancedSource.closedForm_exponent_matches_boundaryPowerLaw

/-- The selected-kernel closed form in the final assembly is also the selected
global Bergman power-law model kernel. -/
theorem closedForm_modelKernel_matches_globalPowerLaw :
    I.kernelProvenancedSource.naturalSource.formula.closedForm.modelKernel =
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        I.kernelProvenancedSource.provenance).powerLaw.modelKernel :=
  I.kernelProvenancedSource.closedForm_modelKernel_matches_globalPowerLaw

end SelectedCH2ClosureCalculusProvenancedFormulaSourceInput

/-- Branch-level final source assembly target.

This is the narrowest checked final source gate: the boundary source is the
selected-branch Heisenberg/contact formula input, the kernel source is the
branch-level selected-ball formula input, and the response source is the
formula-level generalized-forces input.  It forgets to
`SelectedCH2ClosureCalculusProvenancedFormulaSourceInput` after checking that
the boundary and kernel sources use the same selected FPL branch. -/
structure SelectedCH2ClosureCalculusBranchFormulaSourceInput
    (P : ReproductionProblem.{u}) where
  boundaryFormulaSource :
    SelectedHeisenbergContactAngularFormulaInput.{u, v} P
  kernelFormulaSource :
    SelectedBallLeftNormalizedBranchFormulaInput.{u, v} P
  responseFormulaSource :
    GeneralizedForcesCH2ResponseFormulaInput.{u, v} P
  boundary_provenance_eq_kernel :
    boundaryFormulaSource.provenance = kernelFormulaSource.provenance
  response_phaseContrast_eq_kernel :
    responseFormulaSource.phaseContrast =
      SelectedBallLeftNormalizedBranchFormulaInput.toSelectedBranchHermitianPhaseContrastData
        kernelFormulaSource
  response_boundaryChart_eq_boundary :
    responseFormulaSource.boundaryChart =
      NaturalHeisenbergContactAngularSourceInput.toBoundaryChartToFPL
        (SelectedHeisenbergContactAngularFormulaInput.toNaturalHeisenbergContactAngularSourceInput
          boundaryFormulaSource)

namespace SelectedCH2ClosureCalculusBranchFormulaSourceInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2ClosureCalculusBranchFormulaSourceInput.{u, v} P)

/-- Forget the branch-level source assembly to the provenance-aware final
source target. -/
noncomputable def toSelectedCH2ClosureCalculusProvenancedFormulaSourceInput :
    SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.{u, v} P where
  boundaryNaturalSource :=
    I.boundaryFormulaSource.toNaturalHeisenbergContactAngularSourceInput
  kernelProvenancedSource :=
    I.kernelFormulaSource.toProvenancedSelectedBallLeftNormalizedSourceInput
  responseFormulaSource := I.responseFormulaSource
  boundary_provenance_eq_kernel :=
    I.boundary_provenance_eq_kernel
  response_phaseContrast_eq_kernel := by
    simpa [SelectedBallLeftNormalizedBranchFormulaInput.toProvenancedSelectedBallLeftNormalizedSourceInput,
      SelectedBallLeftNormalizedBranchFormulaInput.toSelectedBranchHermitianPhaseContrastData]
      using
    I.response_phaseContrast_eq_kernel
  response_boundaryChart_eq_boundary :=
    I.response_boundaryChart_eq_boundary

/-- Branch-level assembly exposes selected response theorem data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.toSelectedHermitianResponseTheoremData
    I.toSelectedCH2ClosureCalculusProvenancedFormulaSourceInput

/-- The boundary and selected-kernel packages use the same selected FPL branch
provenance. -/
theorem boundaryProvenance_eq_kernelProvenance :
    I.boundaryFormulaSource.provenance =
      I.kernelFormulaSource.provenance :=
  I.boundary_provenance_eq_kernel

/-- Branch-level assembly inherits the `H_ATheta` availability gate. -/
theorem hAThetaAvailable :
    (SelectedCH2ClosureCalculusBranchFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.hAThetaAvailable :=
  SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.hAThetaAvailable
    I.toSelectedCH2ClosureCalculusProvenancedFormulaSourceInput

/-- Branch-level assembly inherits the `T_uATheta` availability gate. -/
theorem tUAThetaAvailable :
    (SelectedCH2ClosureCalculusBranchFormulaSourceInput.toSelectedHermitianResponseTheoremData
      I).response.blocks.tUAThetaAvailable :=
  SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.tUAThetaAvailable
    I.toSelectedCH2ClosureCalculusProvenancedFormulaSourceInput

/-- Branch-level assembly exposes finite-chart Heisenberg contact-density
normalization from the selected boundary formula source. -/
theorem finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.heisenbergContactVolumeDensity
      (ULift.up (some p)) = 4 :=
  I.boundaryFormulaSource.finite_contactVolumeDensity_eq_four p

/-- Branch-level assembly exposes that the selected-boundary chart is the
projectivized standard Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    I.boundaryFormulaSource.chart_is_projectivized_standardLift :=
  I.boundaryFormulaSource.chart_is_projectivized_standardLift_readout

/-- Branch-level assembly exposes the analytic contact-density interpretation.
-/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    I.boundaryFormulaSource.contactDensity_is_theta_wedge_dtheta :=
  I.boundaryFormulaSource.contactDensity_is_theta_wedge_dtheta_readout

/-- The boundary contact residue is the standard residue of the same selected
FPL branch used by the kernel source. -/
theorem boundaryContactResidue_eq_kernelSelectedResidue :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.contactResidue =
      I.kernelFormulaSource.provenance.standardContactResidue := by
  calc
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.contactResidue =
        I.boundaryFormulaSource.provenance.standardContactResidue :=
      I.boundaryFormulaSource.source_contactResidue_eq_selected
    _ = I.kernelFormulaSource.provenance.standardContactResidue := by
      rw [I.boundary_provenance_eq_kernel]

/-- The boundary contact bridge is the selected bridge of the same FPL branch
used by the kernel source. -/
theorem boundaryBridgeContactResidue_eq_kernelSelectedResidue :
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.bridge.contactResidue =
      I.kernelFormulaSource.provenance.standardContactResidue := by
  calc
    I.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.bridge.contactResidue =
        I.boundaryFormulaSource.provenance.standardContactResidue :=
      I.boundaryFormulaSource.sourceBridge_contactResidue_eq_selected
    _ = I.kernelFormulaSource.provenance.standardContactResidue := by
      rw [I.boundary_provenance_eq_kernel]

/-- Branch-level assembly exposes the selected-kernel normalized-overlap
factorization. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      I.kernelFormulaSource.hermitianPairPhase z w *
        I.kernelFormulaSource.contrastProfile
          (I.kernelFormulaSource.selectedContrast z w) :=
  I.kernelFormulaSource.selected_normalizedOverlap_eq_phase_contrast z w

/-- Branch-level assembly exposes the canonical left-normalized power-ratio
formula behind the selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio I.kernelFormulaSource.closedForm z w :=
  I.kernelFormulaSource.selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    z w

/-- Branch-level assembly exposes diagonal normalization of the selected-kernel
normalized overlap. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z z =
      1 :=
  I.kernelFormulaSource.selected_normalizedOverlap_self z

/-- Branch-level assembly exposes center-left normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    I.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      I.kernelFormulaSource.closedForm.center w = 1 :=
  I.kernelFormulaSource.selected_normalizedOverlap_center_left w

/-- Branch-level assembly exposes the selected FPL boundary power-law kernel
identification for the selected closed form. -/
theorem closedForm_modelKernel_matches_boundaryPowerLaw :
    I.kernelFormulaSource.closedForm.modelKernel =
      I.kernelFormulaSource.provenance.boundaryModel.powerLaw.modelKernel :=
  I.kernelFormulaSource.closedForm_modelKernel_matches_boundaryPowerLaw

/-- Branch-level assembly exposes the selected FPL boundary power-law exponent
identification for the selected closed form. -/
theorem closedForm_exponent_matches_boundaryPowerLaw :
    I.kernelFormulaSource.closedForm.exponent =
      I.kernelFormulaSource.provenance.boundaryModel.powerLaw.exponent :=
  I.kernelFormulaSource.closedForm_exponent_matches_boundaryPowerLaw

/-- Branch-level assembly exposes the selected global Bergman power-law kernel
identification for the selected closed form. -/
theorem closedForm_modelKernel_matches_globalPowerLaw :
    I.kernelFormulaSource.closedForm.modelKernel =
      (FPLSelectedCH2BranchProvenance.globalPowerLaw
        I.kernelFormulaSource.provenance).powerLaw.modelKernel :=
  I.kernelFormulaSource.closedForm_modelKernel_matches_globalPowerLaw

/-- Build branch-level final assembly from the integrated branch response
source.  The response phase/contrast and boundary-chart compatibility fields
are filled definitionally; only boundary/kernel selected-branch agreement
remains as a final compatibility proof. -/
noncomputable def ofBranchResponseFormulaInput
    (R : SelectedCH2BranchResponseFormulaInput.{u, v} P)
    (hBranch :
      R.boundaryFormulaSource.provenance =
        R.kernelFormulaSource.provenance) :
    SelectedCH2ClosureCalculusBranchFormulaSourceInput.{u, v} P where
  boundaryFormulaSource := R.boundaryFormulaSource
  kernelFormulaSource := R.kernelFormulaSource
  responseFormulaSource := R.toGeneralizedForcesCH2ResponseFormulaInput
  boundary_provenance_eq_kernel := hBranch
  response_phaseContrast_eq_kernel :=
    R.response_phaseContrast_eq_kernel
  response_boundaryChart_eq_boundary :=
    R.response_boundaryChart_eq_boundary

end SelectedCH2ClosureCalculusBranchFormulaSourceInput

/-- Theorem-facing package produced once the natural/formula-level source
obligations have been filled.

The source structures above are deliberately obligation-shaped.  This wrapper
is the theorem-shaped endpoint: it contains a filled natural source assembly
and exposes the response theorem data, boundary chart, phase/contrast data,
Euler cancellation, contact-density normalization, and response availability
gates from that single filled source. -/
structure SelectedCH2ClosureCalculusTheoremData
    (P : ReproductionProblem.{u}) where
  naturalSource :
    SelectedCH2ClosureCalculusNaturalFormulaSourceInput.{u, v} P

namespace SelectedCH2ClosureCalculusTheoremData

variable {P : ReproductionProblem.{u}}
  (T : SelectedCH2ClosureCalculusTheoremData.{u, v} P)

/-- Build theorem-facing data from a filled natural/formula-level source. -/
def ofNaturalFormulaSource
    (I : SelectedCH2ClosureCalculusNaturalFormulaSourceInput.{u, v} P) :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P where
  naturalSource := I

/-- Build theorem-facing data from the preferred provenance-aware final source
assembly. -/
noncomputable def ofProvenancedFormulaSource
    (I : SelectedCH2ClosureCalculusProvenancedFormulaSourceInput.{u, v} P) :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P where
  naturalSource :=
    I.toSelectedCH2ClosureCalculusNaturalFormulaSourceInput

/-- Build theorem-facing data from the preferred branch-level final source
assembly. -/
noncomputable def ofBranchFormulaSource
    (I : SelectedCH2ClosureCalculusBranchFormulaSourceInput.{u, v} P) :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  SelectedCH2ClosureCalculusTheoremData.ofProvenancedFormulaSource
    I.toSelectedCH2ClosureCalculusProvenancedFormulaSourceInput

/-- Build theorem-facing data from an integrated branch response source plus
boundary/kernel selected-branch agreement. -/
noncomputable def ofBranchResponseFormulaInput
    (R : SelectedCH2BranchResponseFormulaInput.{u, v} P)
    (hBranch :
      R.boundaryFormulaSource.provenance =
        R.kernelFormulaSource.provenance) :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  SelectedCH2ClosureCalculusTheoremData.ofBranchFormulaSource
    (SelectedCH2ClosureCalculusBranchFormulaSourceInput.ofBranchResponseFormulaInput
      R hBranch)

/-- Forget theorem data to the checked lower-level source assembly. -/
noncomputable def toSelectedCH2ClosureCalculusSourceInput :
    SelectedCH2ClosureCalculusSourceInput.{u, v} P :=
  SelectedCH2ClosureCalculusFormulaSourceInput.toSelectedCH2ClosureCalculusSourceInput
    T.naturalSource.toSelectedCH2ClosureCalculusFormulaSourceInput

/-- The theorem-facing package exposes selected response theorem data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  T.naturalSource.toSelectedHermitianResponseTheoremData

/-- The theorem-facing package exposes the selected boundary chart. -/
noncomputable def boundaryChart : BoundaryChartToFPL.{u, v} P :=
  T.toSelectedCH2ClosureCalculusSourceInput.boundaryChart

/-- The theorem-facing package exposes the selected phase/contrast data. -/
noncomputable def phaseContrast :
    SelectedBranchHermitianPhaseContrastData P :=
  T.toSelectedCH2ClosureCalculusSourceInput.phaseContrast

/-- The theorem-facing package exposes the FPL boundary-contact bridge. -/
noncomputable def boundaryContactBridge :
    BoundaryContactSpreadFPLBridge.{u, v} P :=
  T.toSelectedCH2ClosureCalculusSourceInput.boundaryContactBridge

/-- The theorem-facing package exposes Euler-cancellation data for a chosen
realized branch. -/
noncomputable def toEulerCancellationData
    (realizedBranch : P.Point -> P.Point -> Prop) :
    NoFreeParameters.EulerCancellationData P :=
  T.toSelectedCH2ClosureCalculusSourceInput.toEulerCancellationData
    realizedBranch

/-- The theorem-facing package gives pointwise Euler-defect cancellation on a
realized branch. -/
theorem eulerDefect_eq_zero
    (realizedBranch : P.Point -> P.Point -> Prop)
    {z w : P.Point} (hBranch : realizedBranch z w) :
    (T.toEulerCancellationData realizedBranch).eulerDefect z w = 0 :=
  T.toSelectedCH2ClosureCalculusSourceInput.eulerDefect_eq_zero
    realizedBranch hBranch

/-- The theorem-facing package exposes the finite-chart Heisenberg contact
density normalization. -/
theorem finite_contactVolumeDensity_eq_four
    (p : Complex × ℝ) :
    T.naturalSource.boundaryNaturalSource.source.heisenbergContactVolumeDensity
      (ULift.up (some p)) = 4 :=
  T.naturalSource.finite_contactVolumeDensity_eq_four p

/-- The theorem-facing package exposes the selected infinity-density
convention. -/
theorem infinity_contactVolumeDensity_eq :
    T.naturalSource.boundaryNaturalSource.source.heisenbergContactVolumeDensity
      (ULift.up (none : HeisenbergBoundaryPoint)) =
        T.naturalSource.boundaryNaturalSource.infinityDensity :=
  T.naturalSource.boundaryNaturalSource.infinity_contactVolumeDensity_eq

/-- The theorem-facing package exposes that the selected-boundary chart is the
projectivized standard Heisenberg lift. -/
theorem chart_is_projectivized_standardLift_readout :
    T.naturalSource.boundaryNaturalSource.chart_is_projectivized_standardLift :=
  T.naturalSource.boundaryNaturalSource.chart_is_projectivized_standardLift_readout

/-- The theorem-facing package exposes that the boundary cross-ratio channel
uses the standard Hermitian pairing. -/
theorem crossRatio_uses_standardPairing_readout :
    T.naturalSource.boundaryNaturalSource.crossRatio_uses_standardPairing :=
  T.naturalSource.boundaryNaturalSource.crossRatio_uses_standardPairing_readout

/-- The theorem-facing package exposes that the boundary triple-product
channel uses the standard Hermitian pairing. -/
theorem tripleProduct_uses_standardPairing_readout :
    T.naturalSource.boundaryNaturalSource.tripleProduct_uses_standardPairing :=
  T.naturalSource.boundaryNaturalSource.tripleProduct_uses_standardPairing_readout

/-- The theorem-facing package exposes that the selected boundary angular
factor is sourced from standard boundary invariants. -/
theorem angularFactor_is_standardBoundaryInvariant_readout :
    T.naturalSource.boundaryNaturalSource.angularFactor_is_standardBoundaryInvariant :=
  T.naturalSource.boundaryNaturalSource.angularFactor_is_standardBoundaryInvariant_readout

/-- The theorem-facing package exposes that the contact-carrier equivalence
matches the stored standard contact-volume carrier. -/
theorem contactCarrierEquiv_matches_standardContactVolume_readout :
    T.naturalSource.boundaryNaturalSource.contactCarrierEquiv_matches_standardContactVolume :=
  T.naturalSource.boundaryNaturalSource.contactCarrierEquiv_matches_standardContactVolume_readout

/-- The theorem-facing package exposes the analytic contact-density
interpretation. -/
theorem contactDensity_is_theta_wedge_dtheta_readout :
    T.naturalSource.boundaryNaturalSource.contactDensity_is_theta_wedge_dtheta :=
  T.naturalSource.boundaryNaturalSource.contactDensity_is_theta_wedge_dtheta_readout

/-- The theorem-facing package inherits nonzero selected standard contact
volume. -/
theorem selectedContactResidue_totalVolume_ne_zero :
    T.naturalSource.boundaryNaturalSource.source.contactResidue.storedStandardContactVolumeData.totalVolume ≠
      0 :=
  T.naturalSource.boundaryNaturalSource.selectedContactResidue_totalVolume_ne_zero

/-- The theorem-facing package inherits the nonzero leading selected
contact-volume coefficient. -/
theorem selectedContactResidue_coefficient_ne_zero :
    T.naturalSource.boundaryNaturalSource.source.contactResidue.contactVolume.coefficient ≠
      0 :=
  T.naturalSource.boundaryNaturalSource.selectedContactResidue_coefficient_ne_zero

/-- The theorem-facing package exposes that the boundary cross-ratio readout is
the standard compactified-Heisenberg cross ratio. -/
theorem boundaryCrossRatio_eq_standard
    (a b c d : ULift.{u} HeisenbergBoundaryPoint) :
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      a b c d =
        standardHeisenbergBoundaryCrossRatioULift a b c d :=
  T.naturalSource.boundaryNaturalSource.source.boundaryCrossRatio_eq_standard
    a b c d

/-- The theorem-facing package exposes that the boundary triple-product readout
is the standard compactified-Heisenberg triple product. -/
theorem boundaryTripleProduct_eq_standard
    (a b c : ULift.{u} HeisenbergBoundaryPoint) :
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      a b c =
        standardHeisenbergBoundaryTripleProductULift a b c :=
  T.naturalSource.boundaryNaturalSource.source.boundaryTripleProduct_eq_standard
    a b c

/-- The theorem-facing package exposes the infinity normalization for the
standard boundary triple product. -/
theorem boundaryTripleProduct_infinity_left
    (p q : Complex × ℝ) :
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some p)) (ULift.up (some q)) =
        - standardHeisenbergPairing (some p) (some q) := by
  calc
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q)) =
          standardHeisenbergBoundaryTripleProductULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some p)) (ULift.up (some q)) :=
      T.boundaryTripleProduct_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q))
    _ = - standardHeisenbergPairing (some p) (some q) :=
      standardHeisenbergBoundaryTripleProduct_infinity_left p q

/-- The theorem-facing package exposes the infinity normalization for the
standard boundary cross ratio. -/
theorem boundaryCrossRatio_infinity_first
    (b c d : Complex × ℝ) :
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
        standardHeisenbergPairing (some d) (some b) /
          standardHeisenbergPairing (some c) (some b) := by
  calc
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
          standardHeisenbergBoundaryCrossRatioULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) :=
      T.boundaryCrossRatio_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d))
    _ = standardHeisenbergPairing (some d) (some b) /
          standardHeisenbergPairing (some c) (some b) :=
      standardHeisenbergBoundaryCrossRatio_infinity_first b c d

/-- The theorem-facing package exposes the infinity normalization for the
standard boundary triple product in named finite-kernel form. -/
theorem boundaryTripleProduct_infinity_left_finiteKernel
    (p q : Complex × ℝ) :
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some p)) (ULift.up (some q)) =
        - standardFiniteHeisenbergPairKernel p q := by
  calc
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryTripleProduct
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q)) =
          standardHeisenbergBoundaryTripleProductULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some p)) (ULift.up (some q)) :=
      T.boundaryTripleProduct_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some p)) (ULift.up (some q))
    _ = - standardFiniteHeisenbergPairKernel p q :=
      standardHeisenbergBoundaryTripleProduct_infinity_left_finiteKernel p q

/-- The theorem-facing package exposes the infinity normalization for the
standard boundary cross ratio in named finite-kernel form. -/
theorem boundaryCrossRatio_infinity_first_finiteKernel
    (b c d : Complex × ℝ) :
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
      (ULift.up (none : HeisenbergBoundaryPoint))
      (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
        standardFiniteHeisenbergPairKernel d b /
          standardFiniteHeisenbergPairKernel c b := by
  calc
    T.naturalSource.boundaryNaturalSource.source.toHeisenbergCRBoundaryChartData.boundaryCrossRatio
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) =
          standardHeisenbergBoundaryCrossRatioULift
            (ULift.up (none : HeisenbergBoundaryPoint))
            (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d)) :=
      T.boundaryCrossRatio_eq_standard
        (ULift.up (none : HeisenbergBoundaryPoint))
        (ULift.up (some b)) (ULift.up (some c)) (ULift.up (some d))
    _ = standardFiniteHeisenbergPairKernel d b /
          standardFiniteHeisenbergPairKernel c b :=
      standardHeisenbergBoundaryCrossRatio_infinity_first_finiteKernel b c d

/-- The theorem-facing package exposes the canonical left-normalized
power-ratio formula behind the selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    (z w : P.Point) :
    T.naturalSource.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      selectedBallLeftNormalizedPowerRatio
        T.naturalSource.kernelNaturalSource.formula.closedForm z w :=
  T.naturalSource.kernelNaturalSource.selected_normalizedOverlap_eq_leftNormalizedPowerRatio
    z w

/-- The theorem-facing package exposes diagonal normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_self (z : P.Point) :
    T.naturalSource.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z z =
      1 :=
  T.naturalSource.kernelNaturalSource.selected_normalizedOverlap_self z

/-- The theorem-facing package exposes center-left normalization of the
selected-kernel normalized overlap. -/
theorem selected_normalizedOverlap_center_left (w : P.Point) :
    T.naturalSource.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap
      T.naturalSource.kernelNaturalSource.formula.closedForm.center w = 1 :=
  T.naturalSource.kernelNaturalSource.selected_normalizedOverlap_center_left w

/-- The theorem-facing package exposes the selected-kernel normalized-overlap
factorization. -/
theorem selected_normalizedOverlap_eq_phase_contrast
    (z w : P.Point) :
    T.naturalSource.kernelNaturalSource.toSelectedBranchHermitianPhaseContrastData.overlap.normalizedOverlap z w =
      T.naturalSource.kernelNaturalSource.formula.hermitianPairPhase z w *
        T.naturalSource.kernelNaturalSource.formula.contrastProfile
          (T.naturalSource.kernelNaturalSource.formula.selectedContrast z w) :=
  T.naturalSource.selected_normalizedOverlap_eq_phase_contrast z w

/-- The theorem-facing package exposes the checked nonzero selected-ball pair
base theorem on the open Euclidean ball. -/
theorem pairBase_ne_zero (z w : P.Point) :
    selectedBallHermitianPairBase
      T.naturalSource.kernelNaturalSource.formula.closedForm z w ≠ 0 :=
  T.naturalSource.kernelNaturalSource.pairBase_ne_zero z w

/-- The theorem-facing package exposes Hermitian symmetry of the selected-ball
pair base. -/
theorem pairBase_conj_symm (z w : P.Point) :
    selectedBallHermitianPairBase
      T.naturalSource.kernelNaturalSource.formula.closedForm w z =
        star
          (selectedBallHermitianPairBase
            T.naturalSource.kernelNaturalSource.formula.closedForm z w) :=
  selectedBallHermitianPairBase_conj_symm
    T.naturalSource.kernelNaturalSource.formula.closedForm z w

/-- The theorem-facing package exposes center-left normalization of the
selected-ball pair base. -/
theorem pairBase_center_left (w : P.Point) :
    selectedBallHermitianPairBase
      T.naturalSource.kernelNaturalSource.formula.closedForm
      T.naturalSource.kernelNaturalSource.formula.closedForm.center w = 1 :=
  selectedBallHermitianPairBase_center_left
    T.naturalSource.kernelNaturalSource.formula.closedForm w

/-- The theorem-facing package exposes center-right normalization of the
selected-ball pair base. -/
theorem pairBase_center_right (z : P.Point) :
    selectedBallHermitianPairBase
      T.naturalSource.kernelNaturalSource.formula.closedForm z
      T.naturalSource.kernelNaturalSource.formula.closedForm.center = 1 :=
  selectedBallHermitianPairBase_center_right
    T.naturalSource.kernelNaturalSource.formula.closedForm z

/-- The theorem-facing package exposes nonzero selected-ball diagonal bases.
-/
theorem diagonalBase_ne_zero (z : P.Point) :
    selectedBallHermitianDiagonalBase
      T.naturalSource.kernelNaturalSource.formula.closedForm z ≠ 0 :=
  T.naturalSource.kernelNaturalSource.diagonalBase_ne_zero z

/-- The theorem-facing package exposes center normalization of the selected-ball
diagonal base. -/
theorem diagonalBase_center :
    selectedBallHermitianDiagonalBase
      T.naturalSource.kernelNaturalSource.formula.closedForm
      T.naturalSource.kernelNaturalSource.formula.closedForm.center = 1 :=
  selectedBallHermitianDiagonalBase_center
    T.naturalSource.kernelNaturalSource.formula.closedForm

/-- The theorem-facing package exposes diagonal normalization of the
selected-ball left-normalized power ratio. -/
theorem selectedBallLeftNormalizedPowerRatio_self_readout (z : P.Point) :
    selectedBallLeftNormalizedPowerRatio
      T.naturalSource.kernelNaturalSource.formula.closedForm z z = 1 :=
  selectedBallLeftNormalizedPowerRatio_self
    T.naturalSource.kernelNaturalSource.formula.closedForm z

/-- The theorem-facing package exposes center-left normalization of the
selected-ball left-normalized power ratio. -/
theorem selectedBallLeftNormalizedPowerRatio_center_left_readout
    (w : P.Point) :
    selectedBallLeftNormalizedPowerRatio
      T.naturalSource.kernelNaturalSource.formula.closedForm
      T.naturalSource.kernelNaturalSource.formula.closedForm.center w = 1 :=
  selectedBallLeftNormalizedPowerRatio_center_left
    T.naturalSource.kernelNaturalSource.formula.closedForm w

/-- The theorem-facing package exposes that pair modulus is the absolute
selected-ball pair base. -/
theorem pairModulus_is_abs_pairBase_readout :
    T.naturalSource.kernelNaturalSource.pairModulus_is_abs_pairBase :=
  T.naturalSource.kernelNaturalSource.pairModulus_is_abs_pairBase_readout

/-- The theorem-facing package exposes that the left radial weight is the
selected-ball diagonal base. -/
theorem leftRadialWeight_is_diagonalBase_readout :
    T.naturalSource.kernelNaturalSource.leftRadialWeight_is_diagonalBase :=
  T.naturalSource.kernelNaturalSource.leftRadialWeight_is_diagonalBase_readout

/-- The theorem-facing package exposes that the selected contrast coordinate
packages pair modulus and left radial weight. -/
theorem selectedContrast_is_pairModulus_div_leftRadial_readout :
    T.naturalSource.kernelNaturalSource.selectedContrast_is_pairModulus_div_leftRadial :=
  T.naturalSource.kernelNaturalSource.selectedContrast_is_pairModulus_div_leftRadial_readout

/-- The theorem-facing package exposes that pair phase is the unit selected-ball
pair-base power. -/
theorem pairPhase_is_unitPairBase_power_readout :
    T.naturalSource.kernelNaturalSource.pairPhase_is_unitPairBase_power :=
  T.naturalSource.kernelNaturalSource.pairPhase_is_unitPairBase_power_readout

/-- The theorem-facing package exposes that the selected contrast profile is
the power-law profile. -/
theorem contrastProfile_is_powerLaw_readout :
    T.naturalSource.kernelNaturalSource.contrastProfile_is_powerLaw :=
  T.naturalSource.kernelNaturalSource.contrastProfile_is_powerLaw_readout

/-- The theorem-facing package exposes that the triple-phase readout is the
Cartan-product readout. -/
theorem triplePhase_is_cartanProduct_readout :
    T.naturalSource.kernelNaturalSource.triplePhase_is_cartanProduct :=
  T.naturalSource.kernelNaturalSource.triplePhase_is_cartanProduct_readout

/-- The theorem-facing package exposes that the natural kernel factorization
uses the named pair, radial, phase, contrast, and triple readouts. -/
theorem naturalFactorizationUsesTheseReadouts_readout :
    T.naturalSource.kernelNaturalSource.naturalFactorizationUsesTheseReadouts :=
  T.naturalSource.kernelNaturalSource.naturalFactorizationUsesTheseReadouts_readout

/-- The theorem-facing package exposes that the reproduction kernel is the
selected Euclidean closed-form model kernel. -/
theorem closedForm_kernel_eq_model :
    P.Kernel =
      T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel :=
  T.naturalSource.kernelNaturalSource.formula.closedForm.kernel_eq_model

/-- The theorem-facing package exposes Hermitian symmetry of the selected
Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_hermitian (z w : P.Point) :
    T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel w z =
      star
        (T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel z w) :=
  T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel_hermitian z w

/-- The theorem-facing package exposes left center-normalization of the
selected Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_center_left (w : P.Point) :
    T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel
      T.naturalSource.kernelNaturalSource.formula.closedForm.center w = 1 :=
  T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel_center_left
    w

/-- The theorem-facing package exposes right center-normalization of the
selected Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_center_right (z : P.Point) :
    T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel z
      T.naturalSource.kernelNaturalSource.formula.closedForm.center = 1 :=
  T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel_center_right
    z

/-- The theorem-facing package exposes nonzero diagonal of the selected
Euclidean closed-form model kernel. -/
theorem closedForm_modelKernel_diag_ne_zero (z : P.Point) :
    T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel z z ≠ 0 :=
  T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel_diag_ne_zero
    z

/-- The theorem-facing package exposes that the selected Euclidean closed-form
model kernel is the selected-ball pair base raised to the power-law exponent.
-/
theorem closedForm_modelKernel_eq_pairBase_power (z w : P.Point) :
    T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel z w =
      selectedBallHermitianPairBase
        T.naturalSource.kernelNaturalSource.formula.closedForm z w ^
          (-(T.naturalSource.kernelNaturalSource.formula.closedForm.exponent :
            Int)) :=
  selectedBall_modelKernel_eq_pairBase_power
    T.naturalSource.kernelNaturalSource.formula.closedForm z w

/-- The theorem-facing package exposes that the selected Euclidean closed-form
diagonal is the selected-ball diagonal base raised to the power-law exponent. -/
theorem closedForm_modelKernel_diag_eq_diagonalBase_power (z : P.Point) :
    T.naturalSource.kernelNaturalSource.formula.closedForm.modelKernel z z =
      selectedBallHermitianDiagonalBase
        T.naturalSource.kernelNaturalSource.formula.closedForm z ^
          (-(T.naturalSource.kernelNaturalSource.formula.closedForm.exponent :
            Int)) :=
  selectedBall_modelKernel_diag_eq_diagonalBase_power
    T.naturalSource.kernelNaturalSource.formula.closedForm z

/-- The theorem-facing package inherits the `H_ATheta` availability gate. -/
theorem hAThetaAvailable :
    T.toSelectedHermitianResponseTheoremData.response.blocks.hAThetaAvailable :=
  T.naturalSource.hAThetaAvailable

/-- The theorem-facing package inherits the `T_uATheta` availability gate. -/
theorem tUAThetaAvailable :
    T.toSelectedHermitianResponseTheoremData.response.blocks.tUAThetaAvailable :=
  T.naturalSource.tUAThetaAvailable

/-- The theorem-facing package records the standard `q,u,A,Theta` response
direction assignment. -/
theorem responseDirectionAssignment_standard :
    T.naturalSource.responseFormulaSource.directionAssignment =
      standardHermitianCH2ResponseDirectionAssignment :=
  T.naturalSource.responseFormulaSource.responseDirectionAssignment_standard

/-- The theorem-facing package exposes the generalized-forces sector
vocabulary gate. -/
theorem sectorVocabularyAvailable :
    T.naturalSource.responseFormulaSource.intake.sectorVocabularyAvailable :=
  T.naturalSource.responseFormulaSource.sectorVocabularyAvailable

/-- The theorem-facing package exposes the generalized-forces response-calculus
gate. -/
theorem responseCalculusAvailable :
    T.naturalSource.responseFormulaSource.intake.responseCalculusAvailable :=
  T.naturalSource.responseFormulaSource.responseCalculusAvailable

/-- The theorem-facing package records that no fluid-regularity theorem is
claimed at this stage. -/
theorem noFluidRegularityTheoremClaimed :
    T.naturalSource.responseFormulaSource.intake.noFluidRegularityTheoremClaimed :=
  T.naturalSource.responseFormulaSource.noFluidRegularityTheoremClaimed

/-- The theorem-facing package exposes the connection-direction split gate. -/
theorem connectionDirectionSplits :
    T.naturalSource.responseFormulaSource.sectorPullThrough.connectionDirectionSplits :=
  T.naturalSource.responseFormulaSource.connectionDirectionSplits

/-- The theorem-facing package exposes first-response pull-through. -/
theorem firstResponsePullsThrough :
    T.naturalSource.responseFormulaSource.sectorPullThrough.firstResponsePullsThrough :=
  T.naturalSource.responseFormulaSource.firstResponsePullsThrough

/-- The theorem-facing package exposes `H_ATheta` pull-through. -/
theorem hAThetaPullsThrough :
    T.naturalSource.responseFormulaSource.sectorPullThrough.hAThetaPullsThrough :=
  T.naturalSource.responseFormulaSource.hAThetaPullsThrough

/-- The theorem-facing package exposes `T_uATheta` pull-through. -/
theorem tUAThetaPullsThrough :
    T.naturalSource.responseFormulaSource.sectorPullThrough.tUAThetaPullsThrough :=
  T.naturalSource.responseFormulaSource.tUAThetaPullsThrough

/-- The theorem-facing package retains the pair-modulus radial/contrast
response provenance assertion. -/
theorem pairModulusFeedsRadialContrast :
    T.toSelectedHermitianResponseTheoremData.response.pairModulusFeedsRadialContrast :=
  T.naturalSource.responseFormulaSource.selected_pairModulusFeedsRadialContrast

/-- The theorem-facing package retains the triple-phase `A`-response
provenance assertion. -/
theorem triplePhaseFeedsAResponse :
    T.toSelectedHermitianResponseTheoremData.response.triplePhaseFeedsAResponse :=
  T.naturalSource.responseFormulaSource.selected_triplePhaseFeedsAResponse

/-- The theorem-facing package retains the boundary-contact residue-response
provenance assertion. -/
theorem boundaryContactFeedsResidueResponse :
    T.toSelectedHermitianResponseTheoremData.response.boundaryContactFeedsResidueResponse :=
  T.naturalSource.responseFormulaSource.selected_boundaryContactFeedsResidueResponse

end SelectedCH2ClosureCalculusTheoremData

/-- Theorem-facing `CH2` closure package together with the stronger local
pointwise generalized-forces source hook.

This keeps the final calculus endpoint as the anchor: the local
generalized-forces source must use exactly the selected Hermitian response data
produced by the filled `CH2` closure theorem package. -/
structure SelectedCH2ClosureCalculusLocalPointwiseForcesInput
    (P : ReproductionProblem.{u}) where
  closureData : SelectedCH2ClosureCalculusTheoremData.{u, v} P
  forcesSource :
    HermitianForcesLocalPointwiseSourceInput.{u, v} P
  responseData_eq :
    forcesSource.responseData =
      closureData.toSelectedHermitianResponseTheoremData

namespace SelectedCH2ClosureCalculusLocalPointwiseForcesInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2ClosureCalculusLocalPointwiseForcesInput.{u, v} P)

/-- Build the local pointwise generalized-forces package directly from a
filled `CH2` closure theorem endpoint and the remaining local source gates. -/
noncomputable def ofTheoremData
    (T : SelectedCH2ClosureCalculusTheoremData.{u, v} P)
    (hqqAvailable_proof :
      T.toSelectedHermitianResponseTheoremData.response.blocks.hqqAvailable)
    (hUThetaAvailable_proof :
      T.toSelectedHermitianResponseTheoremData.response.blocks.hUThetaAvailable)
    (tAThetaThetaAvailable_proof :
      T.toSelectedHermitianResponseTheoremData.response.blocks.tAThetaThetaAvailable)
    (hqqCandidateForStrainProjection : Prop)
    (mixedBlocksCandidateForResidualControl : Prop)
    (downstreamStretchingTheoremStillRequired : Prop)
    (hqqIsSecondConfigurationHessian : Prop)
    (mixedBlocksBuildResidual : Prop)
    (localStretchingDensityDecompositionTarget : Prop)
    (projectedHqqPenaltyHasDampingSign : Prop)
    (fluxTargetIdentifiedBeforeIntegration : Prop)
    (excludesFirstResponseReplacement : Prop)
    (excludesThermodynamicHessianReplacement : Prop)
    (noContinuationCriterionUsedLocally : Prop)
    (pointwiseEqualityProvedAtSource : Prop)
    (hqqCandidateForStrainProjection_proof :
      hqqCandidateForStrainProjection)
    (mixedBlocksCandidateForResidualControl_proof :
      mixedBlocksCandidateForResidualControl)
    (downstreamStretchingTheoremStillRequired_proof :
      downstreamStretchingTheoremStillRequired)
    (hqqIsSecondConfigurationHessian_proof :
      hqqIsSecondConfigurationHessian)
    (mixedBlocksBuildResidual_proof :
      mixedBlocksBuildResidual)
    (localStretchingDensityDecompositionTarget_proof :
      localStretchingDensityDecompositionTarget)
    (projectedHqqPenaltyHasDampingSign_proof :
      projectedHqqPenaltyHasDampingSign)
    (fluxTargetIdentifiedBeforeIntegration_proof :
      fluxTargetIdentifiedBeforeIntegration)
    (excludesFirstResponseReplacement_proof :
      excludesFirstResponseReplacement)
    (excludesThermodynamicHessianReplacement_proof :
      excludesThermodynamicHessianReplacement)
    (noContinuationCriterionUsedLocally_proof :
      noContinuationCriterionUsedLocally)
    (pointwiseEqualityProvedAtSource_proof :
      pointwiseEqualityProvedAtSource) :
    SelectedCH2ClosureCalculusLocalPointwiseForcesInput.{u, v} P where
  closureData := T
  forcesSource := {
    responseData := T.toSelectedHermitianResponseTheoremData
    hqqAvailable_proof := hqqAvailable_proof
    hUThetaAvailable_proof := hUThetaAvailable_proof
    tAThetaThetaAvailable_proof := tAThetaThetaAvailable_proof
    hqqCandidateForStrainProjection :=
      hqqCandidateForStrainProjection
    mixedBlocksCandidateForResidualControl :=
      mixedBlocksCandidateForResidualControl
    downstreamStretchingTheoremStillRequired :=
      downstreamStretchingTheoremStillRequired
    hqqIsSecondConfigurationHessian :=
      hqqIsSecondConfigurationHessian
    mixedBlocksBuildResidual := mixedBlocksBuildResidual
    localStretchingDensityDecompositionTarget :=
      localStretchingDensityDecompositionTarget
    projectedHqqPenaltyHasDampingSign :=
      projectedHqqPenaltyHasDampingSign
    fluxTargetIdentifiedBeforeIntegration :=
      fluxTargetIdentifiedBeforeIntegration
    excludesFirstResponseReplacement :=
      excludesFirstResponseReplacement
    excludesThermodynamicHessianReplacement :=
      excludesThermodynamicHessianReplacement
    noContinuationCriterionUsedLocally :=
      noContinuationCriterionUsedLocally
    pointwiseEqualityProvedAtSource :=
      pointwiseEqualityProvedAtSource
    hqqCandidateForStrainProjection_proof :=
      hqqCandidateForStrainProjection_proof
    mixedBlocksCandidateForResidualControl_proof :=
      mixedBlocksCandidateForResidualControl_proof
    downstreamStretchingTheoremStillRequired_proof :=
      downstreamStretchingTheoremStillRequired_proof
    hqqIsSecondConfigurationHessian_proof :=
      hqqIsSecondConfigurationHessian_proof
    mixedBlocksBuildResidual_proof :=
      mixedBlocksBuildResidual_proof
    localStretchingDensityDecompositionTarget_proof :=
      localStretchingDensityDecompositionTarget_proof
    projectedHqqPenaltyHasDampingSign_proof :=
      projectedHqqPenaltyHasDampingSign_proof
    fluxTargetIdentifiedBeforeIntegration_proof :=
      fluxTargetIdentifiedBeforeIntegration_proof
    excludesFirstResponseReplacement_proof :=
      excludesFirstResponseReplacement_proof
    excludesThermodynamicHessianReplacement_proof :=
      excludesThermodynamicHessianReplacement_proof
    noContinuationCriterionUsedLocally_proof :=
      noContinuationCriterionUsedLocally_proof
    pointwiseEqualityProvedAtSource_proof :=
      pointwiseEqualityProvedAtSource_proof
  }
  responseData_eq := rfl

/-- Forget to the filled `CH2` closure theorem endpoint. -/
def toSelectedCH2ClosureCalculusTheoremData :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  I.closureData

/-- Forget to the local pointwise generalized-forces source input. -/
def toHermitianForcesLocalPointwiseSourceInput :
    HermitianForcesLocalPointwiseSourceInput.{u, v} P :=
  I.forcesSource

/-- The local pointwise source uses the selected Hermitian response data from
the closure theorem endpoint. -/
theorem responseData_matches_closureData :
    I.forcesSource.responseData =
      I.closureData.toSelectedHermitianResponseTheoremData :=
  I.responseData_eq

/-- The local pointwise package exposes the FPL stretching-intake target. -/
def toForcesStretchingInput :
    GeneralizedForces.ForcesStretchingInput
      I.forcesSource.responseData.response.hierarchy :=
  I.forcesSource.toForcesStretchingInput

/-- The local pointwise package exposes the FPL stretching identity target. -/
def toForcesLocalStretchingIdentityTarget :
    GeneralizedForces.ForcesLocalStretchingIdentityTarget
      I.forcesSource.responseData.response.hierarchy :=
  I.forcesSource.toForcesLocalStretchingIdentityTarget

/-- The local pointwise package exposes the FPL formula-shape object. -/
def toForcesLocalPointwiseFormulaShape :
    GeneralizedForces.ForcesLocalPointwiseFormulaShape
      I.forcesSource.toForcesLocalStretchingIdentityTarget :=
  I.forcesSource.toForcesLocalPointwiseFormulaShape

/-- The local pointwise package exposes the FPL pointwise source theorem
target. -/
def toForcesLocalPointwiseIdentitySourceTheorem :
    GeneralizedForces.ForcesLocalPointwiseIdentitySourceTheorem
      I.forcesSource.toForcesLocalStretchingIdentityTarget :=
  I.forcesSource.toForcesLocalPointwiseIdentitySourceTheorem

/-- The local pointwise package exposes the FPL four-term equality audit. -/
def toForcesLocalPointwiseFourTermEqualityAudit :
    GeneralizedForces.ForcesLocalPointwiseFourTermEqualityAudit
      I.forcesSource.toForcesLocalPointwiseIdentitySourceTheorem :=
  I.forcesSource.toForcesLocalPointwiseFourTermEqualityAudit

/-- The local pointwise package exposes the FPL ordered source proof queue. -/
def toForcesLocalPointwiseIdentitySourceProofQueue :
    GeneralizedForces.ForcesLocalPointwiseIdentitySourceProofQueue
      I.forcesSource.toForcesLocalPointwiseIdentitySourceTheorem :=
  I.forcesSource.toForcesLocalPointwiseIdentitySourceProofQueue

/-- The generated formula-shape object has the five required phase/radial
block gates. -/
theorem formulaShape_usesSamePhaseRadialBlocks :
    I.toForcesLocalPointwiseFormulaShape.usesSamePhaseRadialBlocks :=
  I.forcesSource.formulaShape_usesSamePhaseRadialBlocks

/-- The generated source theorem target exposes the pointwise equality gate. -/
theorem sourceTheorem_pointwiseEqualityProvedAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.pointwiseEqualityProvedAtSource :=
  I.forcesSource.sourceTheorem_pointwiseEqualityProvedAtSource

/-- The generated source theorem target uses the same phase/radial blocks as
the selected Hermitian response data. -/
theorem sourceTheorem_equalityUsesSamePhaseRadialBlocks :
    I.toForcesLocalPointwiseIdentitySourceTheorem.equalityUsesSamePhaseRadialBlocks :=
  I.forcesSource.sourceTheorem_equalityUsesSamePhaseRadialBlocks

/-- The generated source theorem target keeps the exact mixed-block residual
slot at the final endpoint. -/
theorem sourceTheorem_mixedResidualIsBuiltFromExactBlocks :
    I.toForcesLocalPointwiseIdentitySourceTheorem.mixedResidualIsBuiltFromExactBlocks :=
  I.forcesSource.sourceTheorem_mixedResidualIsBuiltFromExactBlocks

/-- The generated source theorem target keeps the projected `H_qq`
damping-sign penalty slot at the final endpoint. -/
theorem sourceTheorem_projectedHqqPenaltyHasDampingSignAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.projectedHqqPenaltyHasDampingSignAtSource :=
  I.forcesSource.sourceTheorem_projectedHqqPenaltyHasDampingSignAtSource

/-- The generated source theorem target keeps the divergence-flux slot before
integration at the final endpoint. -/
theorem sourceTheorem_divergenceFluxBeforeIntegrationAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.divergenceFluxBeforeIntegrationAtSource :=
  I.forcesSource.sourceTheorem_divergenceFluxBeforeIntegrationAtSource

/-- The generated source theorem target keeps the residual-minus-penalty-plus
flux sign convention at the final endpoint. -/
theorem sourceTheorem_residualMinusPenaltyPlusFluxSignConvention :
    I.toForcesLocalPointwiseIdentitySourceTheorem.residualMinusPenaltyPlusFluxSignConvention :=
  I.forcesSource.sourceTheorem_residualMinusPenaltyPlusFluxSignConvention

/-- The generated source theorem target excludes first-response and
thermodynamic-Hessian replacement at the final endpoint. -/
theorem sourceTheorem_noFirstResponseOrThermodynamicReplacementAtSource :
    I.toForcesLocalPointwiseIdentitySourceTheorem.noFirstResponseOrThermodynamicReplacementAtSource :=
  I.forcesSource.sourceTheorem_noFirstResponseOrThermodynamicReplacementAtSource

/-- The generated source theorem target is pointwise-before-integration and
does not use periodic cancellation at the final endpoint. -/
theorem sourceTheorem_noPeriodicCancellationUsedInPointwiseProof :
    I.toForcesLocalPointwiseIdentitySourceTheorem.noPeriodicCancellationUsedInPointwiseProof :=
  I.forcesSource.sourceTheorem_noPeriodicCancellationUsedInPointwiseProof

/-- The generated source theorem target carries the no-continuation-criterion
gate at the final endpoint. -/
theorem sourceTheorem_noContinuationCriterionUsedInPointwiseProof :
    I.toForcesLocalPointwiseIdentitySourceTheorem.noContinuationCriterionUsedInPointwiseProof :=
  I.forcesSource.sourceTheorem_noContinuationCriterionUsedInPointwiseProof

/-- The generated proof queue records that the pointwise equality comes after
all local source gates. -/
theorem sourceProofQueue_sourceEqualityAfterAllLocalGates :
    I.toForcesLocalPointwiseIdentitySourceProofQueue.sourceEqualityAfterAllLocalGates :=
  I.forcesSource.sourceProofQueue_sourceEqualityAfterAllLocalGates

end SelectedCH2ClosureCalculusLocalPointwiseForcesInput

/-- Single-provenance branch response source for the selected `CH2` closure
calculus.

This is the tightest theorem-source shape currently exposed by the calculus:
one selected FPL branch provenance is named, the integrated branch response
source is supplied, and both embedded boundary/kernel formula sources are
checked against that same provenance.  The remaining final branch-agreement
proof is then derived inside Lean rather than passed separately. -/
structure SelectedCH2SingleBranchResponseFormulaInput
    (P : ReproductionProblem.{u}) where
  provenance : FPLSelectedCH2BranchProvenance.{u, v, u} P
  response : SelectedCH2BranchResponseFormulaInput.{u, v} P
  boundary_provenance_eq :
    response.boundaryFormulaSource.provenance = provenance
  kernel_provenance_eq :
    response.kernelFormulaSource.provenance = provenance

namespace SelectedCH2SingleBranchResponseFormulaInput

variable {P : ReproductionProblem.{u}}
  (I : SelectedCH2SingleBranchResponseFormulaInput.{u, v} P)

/-- The embedded boundary and kernel formula sources use the same selected FPL
branch. -/
theorem boundaryProvenance_eq_kernelProvenance :
    I.response.boundaryFormulaSource.provenance =
      I.response.kernelFormulaSource.provenance := by
  rw [I.boundary_provenance_eq, I.kernel_provenance_eq]

/-- Forget to the integrated branch response source. -/
noncomputable def toSelectedCH2BranchResponseFormulaInput :
    SelectedCH2BranchResponseFormulaInput.{u, v} P :=
  I.response

/-- Build the branch-level final source assembly from a single selected
provenance source. -/
noncomputable def toSelectedCH2ClosureCalculusBranchFormulaSourceInput :
    SelectedCH2ClosureCalculusBranchFormulaSourceInput.{u, v} P :=
  SelectedCH2ClosureCalculusBranchFormulaSourceInput.ofBranchResponseFormulaInput
    I.response I.boundaryProvenance_eq_kernelProvenance

/-- Build theorem-facing selected `CH2` closure-calculus data from a single
selected-provenance branch response source. -/
noncomputable def toSelectedCH2ClosureCalculusTheoremData :
    SelectedCH2ClosureCalculusTheoremData.{u, v} P :=
  SelectedCH2ClosureCalculusTheoremData.ofBranchResponseFormulaInput
    I.response I.boundaryProvenance_eq_kernelProvenance

/-- The selected boundary formula source is anchored in the named single
provenance object. -/
theorem boundaryFormulaSource_provenance_eq :
    I.response.boundaryFormulaSource.provenance = I.provenance :=
  I.boundary_provenance_eq

/-- The selected-kernel branch formula source is anchored in the named single
provenance object. -/
theorem kernelFormulaSource_provenance_eq :
    I.response.kernelFormulaSource.provenance = I.provenance :=
  I.kernel_provenance_eq

/-- The response source still uses the selected-kernel phase/contrast data by
construction. -/
theorem response_phaseContrast_eq_kernel :
    I.response.toGeneralizedForcesCH2ResponseFormulaInput.phaseContrast =
      I.response.kernelFormulaSource.toSelectedBranchHermitianPhaseContrastData :=
  I.response.response_phaseContrast_eq_kernel

/-- The response source still uses the selected-boundary chart by construction.
-/
theorem response_boundaryChart_eq_boundary :
    I.response.toGeneralizedForcesCH2ResponseFormulaInput.boundaryChart =
      (I.response.boundaryFormulaSource.toNaturalHeisenbergContactAngularSourceInput).toBoundaryChartToFPL :=
  I.response.response_boundaryChart_eq_boundary

/-- The selected boundary contact residue is the standard residue of the named
single FPL branch. -/
theorem boundaryContactResidue_eq_singleProvenance :
    I.response.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.contactResidue =
      I.provenance.standardContactResidue := by
  calc
    I.response.boundaryFormulaSource.toHeisenbergContactAngularSourceInput.contactResidue =
        I.response.boundaryFormulaSource.provenance.standardContactResidue :=
      I.response.boundaryFormulaSource.source_contactResidue_eq_selected
    _ = I.provenance.standardContactResidue := by
      rw [I.boundary_provenance_eq]

/-- The selected-kernel closed form uses the boundary power-law kernel of the
named single FPL branch. -/
theorem closedForm_modelKernel_matches_singleBoundaryPowerLaw :
    I.response.kernelFormulaSource.closedForm.modelKernel =
      I.provenance.boundaryModel.powerLaw.modelKernel := by
  calc
    I.response.kernelFormulaSource.closedForm.modelKernel =
        I.response.kernelFormulaSource.provenance.boundaryModel.powerLaw.modelKernel :=
      I.response.kernelFormulaSource.closedForm_modelKernel_matches_boundaryPowerLaw
    _ = I.provenance.boundaryModel.powerLaw.modelKernel := by
      rw [I.kernel_provenance_eq]

/-- The selected-kernel closed-form exponent is the boundary power-law exponent
of the named single FPL branch. -/
theorem closedForm_exponent_matches_singleBoundaryPowerLaw :
    I.response.kernelFormulaSource.closedForm.exponent =
      I.provenance.boundaryModel.powerLaw.exponent := by
  calc
    I.response.kernelFormulaSource.closedForm.exponent =
        I.response.kernelFormulaSource.provenance.boundaryModel.powerLaw.exponent :=
      I.response.kernelFormulaSource.closedForm_exponent_matches_boundaryPowerLaw
    _ = I.provenance.boundaryModel.powerLaw.exponent := by
      rw [I.kernel_provenance_eq]

/-- The selected-kernel closed form packages to the boundary power-law kernel
data of the named single FPL branch. -/
theorem closedForm_toBoundaryPowerLawKernelData_eq_singleBoundaryPowerLaw :
    I.response.kernelFormulaSource.closedForm.toBoundaryPowerLawKernelData =
      I.provenance.boundaryModel.powerLaw := by
  calc
    I.response.kernelFormulaSource.closedForm.toBoundaryPowerLawKernelData =
        I.response.kernelFormulaSource.provenance.boundaryModel.powerLaw :=
      I.response.kernelFormulaSource.closedForm_toBoundaryPowerLawKernelData_eq_boundaryPowerLaw
    _ = I.provenance.boundaryModel.powerLaw := by
      rw [I.kernel_provenance_eq]

/-- The single-provenance source exposes selected response theorem data. -/
noncomputable def toSelectedHermitianResponseTheoremData :
    SelectedHermitianResponseTheoremData.{u, v} P :=
  I.toSelectedCH2ClosureCalculusTheoremData.toSelectedHermitianResponseTheoremData

/-- The single-provenance source inherits the theorem-facing `H_ATheta` gate. -/
theorem hAThetaAvailable :
    I.toSelectedHermitianResponseTheoremData.response.blocks.hAThetaAvailable :=
  SelectedCH2ClosureCalculusTheoremData.hAThetaAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

/-- The single-provenance source inherits the theorem-facing `T_uATheta` gate.
-/
theorem tUAThetaAvailable :
    I.toSelectedHermitianResponseTheoremData.response.blocks.tUAThetaAvailable :=
  SelectedCH2ClosureCalculusTheoremData.tUAThetaAvailable
    I.toSelectedCH2ClosureCalculusTheoremData

end SelectedCH2SingleBranchResponseFormulaInput

end UniversalHermitianClosureGeometryCH2
end Drk
