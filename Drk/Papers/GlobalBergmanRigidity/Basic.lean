import Drk.Papers.BoundaryScalarObstruction.PowerLaw
import Drk.Upstream.Analysis.Complex.UnitBall
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Global Bergman Rigidity

This file formalizes the theorem-interface layer for the companion paper
"Toward Global Bergman Rigidity from Scalar Obstruction".

The analytic estimates are represented as explicit data: a global radial weight
must supply the power-law kernel it selects, and a Taylor-path induction must
say that every nonzero correction produces a non-radial boundary deformation.
The formal theorems then prove the contradiction against the scalar boundary
obstruction package.
-/

namespace Drk
namespace GlobalBergmanRigidity

open scoped BigOperators

universe u v

/-- Kernel data for the Bergman power-law model selected by global rigidity. -/
structure BergmanPowerLawData (P : ReproductionProblem) where
  exponent : Nat
  exponent_ne_zero : exponent ≠ 0
  modelKernel : P.Point -> P.Point -> Complex
  modelKernel_hermitian :
    ∀ z w : P.Point, modelKernel w z = star (modelKernel z w)

/-- The kernel has global Bergman power-law form. -/
structure GlobalBergmanPowerLaw (P : ReproductionProblem) where
  powerLaw : BergmanPowerLawData P
  kernel_eq_model : P.Kernel = powerLaw.modelKernel

/-- Completeness data for the global model.

The analytic/global geometry layer should supply a uniform structure on the
problem points and prove mathlib's `CompleteSpace` class for that structure. -/
structure CompleteGlobalModel (P : ReproductionProblem) where
  pointUniformity : UniformSpace P.Point
  completeSpace : @CompleteSpace P.Point pointUniformity

/-- Simple connectedness data for the global model.

This uses mathlib's fundamental-groupoid based `SimplyConnectedSpace` class,
rather than an opaque proposition. -/
structure SimplyConnectedGlobalModel (P : ReproductionProblem) where
  pointTopology : TopologicalSpace P.Point
  simplyConnectedSpace : @SimplyConnectedSpace P.Point pointTopology

/-- Ball-model data for the normalized global domain.

The normalized-domain conclusion is represented by a concrete homeomorphism
from the problem point space to the upstream Euclidean complex open unit ball
in dimension two. -/
structure NormalizedBallModel (P : ReproductionProblem) where
  pointTopology : TopologicalSpace P.Point
  normalizedBallHomeomorph :
    @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2) pointTopology inferInstance

/-- The global model is complete in the mathlib `CompleteSpace` sense. -/
def GlobalComplete (P : ReproductionProblem) : Prop :=
  Nonempty (CompleteGlobalModel P)

/-- The global model is simply connected in the mathlib fundamental-groupoid
sense. -/
def GlobalSimplyConnected (P : ReproductionProblem) : Prop :=
  Nonempty (SimplyConnectedGlobalModel P)

/-- The normalized global domain is the Euclidean complex unit ball in
dimension two. -/
def NormalizedDomainIsBall (P : ReproductionProblem) : Prop :=
  Nonempty (NormalizedBallModel P)

/-- Constructor for concrete global completeness data. -/
def completeGlobalModel {P : ReproductionProblem}
    (pointUniformity : UniformSpace P.Point)
    (completeSpace : @CompleteSpace P.Point pointUniformity) :
    CompleteGlobalModel P where
  pointUniformity := pointUniformity
  completeSpace := completeSpace

@[simp]
theorem completeGlobalModel_pointUniformity {P : ReproductionProblem}
    (pointUniformity : UniformSpace P.Point)
    (completeSpace : @CompleteSpace P.Point pointUniformity) :
    (completeGlobalModel pointUniformity completeSpace).pointUniformity =
      pointUniformity :=
  rfl

@[simp]
theorem completeGlobalModel_completeSpace {P : ReproductionProblem}
    (pointUniformity : UniformSpace P.Point)
    (completeSpace : @CompleteSpace P.Point pointUniformity) :
    (completeGlobalModel pointUniformity completeSpace).completeSpace =
      completeSpace :=
  rfl

/-- Constructor for concrete global simple-connectedness data. -/
def simplyConnectedGlobalModel {P : ReproductionProblem}
    (pointTopology : TopologicalSpace P.Point)
    (simplyConnectedSpace : @SimplyConnectedSpace P.Point pointTopology) :
    SimplyConnectedGlobalModel P where
  pointTopology := pointTopology
  simplyConnectedSpace := simplyConnectedSpace

@[simp]
theorem simplyConnectedGlobalModel_pointTopology {P : ReproductionProblem}
    (pointTopology : TopologicalSpace P.Point)
    (simplyConnectedSpace : @SimplyConnectedSpace P.Point pointTopology) :
    (simplyConnectedGlobalModel
      pointTopology simplyConnectedSpace).pointTopology = pointTopology :=
  rfl

@[simp]
theorem simplyConnectedGlobalModel_simplyConnectedSpace
    {P : ReproductionProblem}
    (pointTopology : TopologicalSpace P.Point)
    (simplyConnectedSpace : @SimplyConnectedSpace P.Point pointTopology) :
    (simplyConnectedGlobalModel
      pointTopology simplyConnectedSpace).simplyConnectedSpace =
      simplyConnectedSpace :=
  rfl

/-- Constructor for concrete normalized ball-domain data. -/
def normalizedBallModel {P : ReproductionProblem}
    (pointTopology : TopologicalSpace P.Point)
    (normalizedBallHomeomorph :
      @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
        pointTopology inferInstance) :
    NormalizedBallModel P where
  pointTopology := pointTopology
  normalizedBallHomeomorph := normalizedBallHomeomorph

@[simp]
theorem normalizedBallModel_pointTopology {P : ReproductionProblem}
    (pointTopology : TopologicalSpace P.Point)
    (normalizedBallHomeomorph :
      @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
        pointTopology inferInstance) :
    (normalizedBallModel
      pointTopology normalizedBallHomeomorph).pointTopology =
      pointTopology :=
  rfl

@[simp]
theorem normalizedBallModel_normalizedBallHomeomorph
    {P : ReproductionProblem}
    (pointTopology : TopologicalSpace P.Point)
    (normalizedBallHomeomorph :
      @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
        pointTopology inferInstance) :
    (normalizedBallModel
      pointTopology normalizedBallHomeomorph).normalizedBallHomeomorph =
      normalizedBallHomeomorph :=
  rfl

namespace CompleteGlobalModel

variable {P : ReproductionProblem}

/-- Concrete completeness data gives the proposition-level global completeness
wrapper. -/
theorem toGlobalComplete (M : CompleteGlobalModel P) : GlobalComplete P :=
  ⟨M⟩

variable (M : CompleteGlobalModel P)

/-- The supplied uniform structure makes the global model complete. -/
theorem completeSpace_holds : @CompleteSpace P.Point M.pointUniformity :=
  M.completeSpace

end CompleteGlobalModel

namespace SimplyConnectedGlobalModel

variable {P : ReproductionProblem}

/-- Concrete simple-connectedness data gives the proposition-level global
simple-connectedness wrapper. -/
theorem toGlobalSimplyConnected
    (M : SimplyConnectedGlobalModel P) : GlobalSimplyConnected P :=
  ⟨M⟩

variable (M : SimplyConnectedGlobalModel P)

/-- The supplied topology makes the global model simply connected. -/
theorem simplyConnectedSpace_holds :
    @SimplyConnectedSpace P.Point M.pointTopology :=
  M.simplyConnectedSpace

end SimplyConnectedGlobalModel

namespace NormalizedBallModel

variable {P : ReproductionProblem}

/-- Concrete normalized-ball data gives the proposition-level normalized-domain
wrapper. -/
theorem toNormalizedDomainIsBall
    (M : NormalizedBallModel P) : NormalizedDomainIsBall P :=
  ⟨M⟩

variable (M : NormalizedBallModel P)

/-- The normalized coordinate map into the Euclidean complex ball. -/
noncomputable def normalizedBallMap :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  M.normalizedBallHomeomorph

/-- The inverse normalized coordinate map from the Euclidean complex ball. -/
noncomputable def normalizedBallInverse
    (M : NormalizedBallModel P) :
    Upstream.ComplexEuclideanOpenUnitBall 2 -> P.Point := by
  letI := M.pointTopology
  exact M.normalizedBallHomeomorph.invFun

/-- The normalized ball coordinate map has the recorded inverse on the left. -/
theorem normalizedBall_left_inv :
    Function.LeftInverse (NormalizedBallModel.normalizedBallInverse M)
      (NormalizedBallModel.normalizedBallMap M) := by
  letI := M.pointTopology
  simpa [normalizedBallInverse, normalizedBallMap] using
    M.normalizedBallHomeomorph.left_inv

/-- The normalized ball coordinate map has the recorded inverse on the right. -/
theorem normalizedBall_right_inv :
    Function.RightInverse (NormalizedBallModel.normalizedBallInverse M)
      (NormalizedBallModel.normalizedBallMap M) := by
  letI := M.pointTopology
  simpa [normalizedBallInverse, normalizedBallMap] using
    M.normalizedBallHomeomorph.right_inv

/-- The normalized ball coordinate map is bijective. -/
theorem normalizedBallMap_bijective :
    Function.Bijective M.normalizedBallMap := by
  letI := M.pointTopology
  exact M.normalizedBallHomeomorph.toEquiv.bijective

/-- The normalized ball coordinate map is continuous in the supplied topology. -/
theorem normalizedBallMap_continuous :
    @Continuous P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      M.pointTopology inferInstance M.normalizedBallMap := by
  letI := M.pointTopology
  exact M.normalizedBallHomeomorph.continuous_toFun

/-- The inverse normalized ball coordinate map is continuous. -/
theorem normalizedBallInverse_continuous :
    @Continuous (Upstream.ComplexEuclideanOpenUnitBall 2) P.Point
      inferInstance M.pointTopology (NormalizedBallModel.normalizedBallInverse M) := by
  letI := M.pointTopology
  simpa [normalizedBallInverse] using
    M.normalizedBallHomeomorph.continuous_invFun

end NormalizedBallModel

namespace GlobalComplete

variable {P : ReproductionProblem}

/-- Extract completeness data from the global-completeness proposition. -/
noncomputable def model (h : GlobalComplete P) : CompleteGlobalModel P :=
  Classical.choice h

/-- The extracted global model is complete in its supplied uniform structure. -/
theorem completeSpace (h : GlobalComplete P) :
    @CompleteSpace P.Point (h.model).pointUniformity :=
  (h.model).completeSpace_holds

end GlobalComplete

namespace GlobalSimplyConnected

variable {P : ReproductionProblem}

/-- Extract simple-connectedness data from the proposition wrapper. -/
noncomputable def model
    (h : GlobalSimplyConnected P) : SimplyConnectedGlobalModel P :=
  Classical.choice h

/-- The extracted global model is simply connected in its supplied topology. -/
theorem simplyConnectedSpace (h : GlobalSimplyConnected P) :
    @SimplyConnectedSpace P.Point (h.model).pointTopology :=
  (h.model).simplyConnectedSpace_holds

end GlobalSimplyConnected

namespace NormalizedDomainIsBall

variable {P : ReproductionProblem}

/-- Extract the normalized ball model from the proposition wrapper. -/
noncomputable def model
    (h : NormalizedDomainIsBall P) : NormalizedBallModel P :=
  Classical.choice h

/-- The normalized coordinate map from the extracted ball model. -/
noncomputable def normalizedBallMap
    (h : NormalizedDomainIsBall P) :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  (h.model).normalizedBallMap

/-- The inverse normalized coordinate map from the extracted ball model. -/
noncomputable def normalizedBallInverse
    (h : NormalizedDomainIsBall P) :
    Upstream.ComplexEuclideanOpenUnitBall 2 -> P.Point :=
  NormalizedBallModel.normalizedBallInverse h.model

/-- The extracted normalized ball coordinate map has its inverse on the left. -/
theorem normalizedBall_left_inv
    (h : NormalizedDomainIsBall P) :
    Function.LeftInverse (NormalizedDomainIsBall.normalizedBallInverse h)
      (NormalizedDomainIsBall.normalizedBallMap h) :=
  NormalizedBallModel.normalizedBall_left_inv h.model

/-- The extracted normalized ball coordinate map has its inverse on the right. -/
theorem normalizedBall_right_inv
    (h : NormalizedDomainIsBall P) :
    Function.RightInverse (NormalizedDomainIsBall.normalizedBallInverse h)
      (NormalizedDomainIsBall.normalizedBallMap h) :=
  NormalizedBallModel.normalizedBall_right_inv h.model

/-- The extracted normalized ball coordinate map is bijective. -/
theorem normalizedBallMap_bijective
    (h : NormalizedDomainIsBall P) :
    Function.Bijective h.normalizedBallMap :=
  (h.model).normalizedBallMap_bijective

/-- The extracted normalized ball coordinate map is continuous. -/
theorem normalizedBallMap_continuous
    (h : NormalizedDomainIsBall P) :
    @Continuous P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      (h.model).pointTopology inferInstance h.normalizedBallMap :=
  (h.model).normalizedBallMap_continuous

/-- The extracted inverse normalized ball coordinate map is continuous. -/
theorem normalizedBallInverse_continuous
    (h : NormalizedDomainIsBall P) :
    @Continuous (Upstream.ComplexEuclideanOpenUnitBall 2) P.Point
      inferInstance (h.model).pointTopology
      (NormalizedDomainIsBall.normalizedBallInverse h) :=
  NormalizedBallModel.normalizedBallInverse_continuous h.model

end NormalizedDomainIsBall

/-- Global topology/domain data used by the FPL complex-hyperbolic
identification stage.

GBR owns this package because these are global consequences of the Bergman
power-law model and its boundary/domain analysis: completeness, simple
connectedness, and identification of the normalized domain with the ball.
-/
structure GlobalCH2TopologyData (P : ReproductionProblem) where
  completeModel : CompleteGlobalModel P
  simplyConnectedModel : SimplyConnectedGlobalModel P
  normalizedBallModel : NormalizedBallModel P

/-- Constructor for the global `CH²` topology/domain package. -/
def globalCH2TopologyData {P : ReproductionProblem}
    (completeModel : CompleteGlobalModel P)
    (simplyConnectedModel : SimplyConnectedGlobalModel P)
    (normalizedBallModel : NormalizedBallModel P) :
    GlobalCH2TopologyData P where
  completeModel := completeModel
  simplyConnectedModel := simplyConnectedModel
  normalizedBallModel := normalizedBallModel

@[simp]
theorem globalCH2TopologyData_completeModel {P : ReproductionProblem}
    (completeModel : CompleteGlobalModel P)
    (simplyConnectedModel : SimplyConnectedGlobalModel P)
    (normalizedBallModel : NormalizedBallModel P) :
    (globalCH2TopologyData
      completeModel simplyConnectedModel normalizedBallModel).completeModel =
      completeModel :=
  rfl

@[simp]
theorem globalCH2TopologyData_simplyConnectedModel {P : ReproductionProblem}
    (completeModel : CompleteGlobalModel P)
    (simplyConnectedModel : SimplyConnectedGlobalModel P)
    (normalizedBallModel : NormalizedBallModel P) :
    (globalCH2TopologyData
      completeModel simplyConnectedModel
      normalizedBallModel).simplyConnectedModel = simplyConnectedModel :=
  rfl

@[simp]
theorem globalCH2TopologyData_normalizedBallModel {P : ReproductionProblem}
    (completeModel : CompleteGlobalModel P)
    (simplyConnectedModel : SimplyConnectedGlobalModel P)
    (normalizedBallModel : NormalizedBallModel P) :
    (globalCH2TopologyData
      completeModel simplyConnectedModel
      normalizedBallModel).normalizedBallModel = normalizedBallModel :=
  rfl

namespace GlobalCH2TopologyData

variable {P : ReproductionProblem} (T : GlobalCH2TopologyData P)

/-- Completeness, exposed as a proposition for FPL claim 12.1. -/
def complete (_T : GlobalCH2TopologyData P) : Prop :=
  GlobalComplete P

/-- Simple connectedness, exposed as a proposition for FPL claim 12.3. -/
def simplyConnected (_T : GlobalCH2TopologyData P) : Prop :=
  GlobalSimplyConnected P

/-- Normalized-domain ball identification, exposed as a proposition for FPL
claim 12.2. -/
def normalizedDomainIsBall (_T : GlobalCH2TopologyData P) : Prop :=
  NormalizedDomainIsBall P

/-- The global model is complete. -/
theorem toGlobalComplete (T : GlobalCH2TopologyData P) : GlobalComplete P :=
  CompleteGlobalModel.toGlobalComplete T.completeModel

/-- The global model is simply connected. -/
theorem toGlobalSimplyConnected
    (T : GlobalCH2TopologyData P) : GlobalSimplyConnected P :=
  SimplyConnectedGlobalModel.toGlobalSimplyConnected T.simplyConnectedModel

/-- The normalized global domain is the ball. -/
theorem toNormalizedDomainIsBall
    (T : GlobalCH2TopologyData P) : NormalizedDomainIsBall P :=
  NormalizedBallModel.toNormalizedDomainIsBall T.normalizedBallModel

/-- The global model is complete. -/
theorem complete_holds : T.complete :=
  T.toGlobalComplete

/-- The global model is simply connected. -/
theorem simplyConnected_holds : T.simplyConnected :=
  T.toGlobalSimplyConnected

/-- The normalized global domain is the ball. -/
theorem normalizedDomainIsBall_holds : T.normalizedDomainIsBall :=
  T.toNormalizedDomainIsBall

/-- The packaged global topology data directly supplies mathlib completeness. -/
theorem completeSpace :
    @CompleteSpace P.Point T.completeModel.pointUniformity :=
  T.completeModel.completeSpace_holds

/-- The packaged global topology data directly supplies mathlib simple
connectedness. -/
theorem simplyConnectedSpace :
    @SimplyConnectedSpace P.Point T.simplyConnectedModel.pointTopology :=
  T.simplyConnectedModel.simplyConnectedSpace_holds

/-- The normalized coordinate map from the global model to the Euclidean
complex ball. -/
noncomputable def normalizedBallMap :
    P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2 :=
  T.normalizedBallModel.normalizedBallMap

/-- The concrete homeomorphism identifying the normalized global domain with
the Euclidean complex unit ball. -/
noncomputable def normalizedBallHomeomorph :
    @Homeomorph P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      T.normalizedBallModel.pointTopology inferInstance :=
  T.normalizedBallModel.normalizedBallHomeomorph

/-- The retained homeomorphism has the normalized coordinate map as its
forward function. -/
theorem normalizedBallHomeomorph_toFun :
    (T.normalizedBallHomeomorph :
      P.Point -> Upstream.ComplexEuclideanOpenUnitBall 2) =
      T.normalizedBallMap :=
  rfl

/-- The inverse normalized coordinate map from the Euclidean complex ball. -/
noncomputable def normalizedBallInverse
    (T : GlobalCH2TopologyData P) :
    Upstream.ComplexEuclideanOpenUnitBall 2 -> P.Point :=
  NormalizedBallModel.normalizedBallInverse T.normalizedBallModel

/-- The normalized coordinate map has the recorded inverse on the left. -/
theorem normalizedBall_left_inv :
    Function.LeftInverse (GlobalCH2TopologyData.normalizedBallInverse T)
      (GlobalCH2TopologyData.normalizedBallMap T) :=
  NormalizedBallModel.normalizedBall_left_inv T.normalizedBallModel

/-- The normalized coordinate map has the recorded inverse on the right. -/
theorem normalizedBall_right_inv :
    Function.RightInverse (GlobalCH2TopologyData.normalizedBallInverse T)
      (GlobalCH2TopologyData.normalizedBallMap T) :=
  NormalizedBallModel.normalizedBall_right_inv T.normalizedBallModel

/-- The normalized coordinate map is bijective. -/
theorem normalizedBallMap_bijective :
    Function.Bijective T.normalizedBallMap :=
  T.normalizedBallModel.normalizedBallMap_bijective

/-- The normalized coordinate map is continuous in the supplied topology. -/
theorem normalizedBallMap_continuous :
    @Continuous P.Point (Upstream.ComplexEuclideanOpenUnitBall 2)
      T.normalizedBallModel.pointTopology inferInstance T.normalizedBallMap :=
  T.normalizedBallModel.normalizedBallMap_continuous

/-- The inverse normalized coordinate map is continuous. -/
theorem normalizedBallInverse_continuous :
    @Continuous (Upstream.ComplexEuclideanOpenUnitBall 2) P.Point
      inferInstance T.normalizedBallModel.pointTopology
      (GlobalCH2TopologyData.normalizedBallInverse T) :=
  NormalizedBallModel.normalizedBallInverse_continuous T.normalizedBallModel

end GlobalCH2TopologyData

namespace GlobalBergmanPowerLaw

variable {P : ReproductionProblem} (G : GlobalBergmanPowerLaw P)

/-- The selected exponent is nonzero. -/
theorem exponent_ne_zero : G.powerLaw.exponent ≠ 0 :=
  G.powerLaw.exponent_ne_zero

/-- The selected power-law model kernel is Hermitian. -/
theorem modelKernel_hermitian (z w : P.Point) :
    G.powerLaw.modelKernel w z = star (G.powerLaw.modelKernel z w) :=
  G.powerLaw.modelKernel_hermitian z w

/-- The selected power-law kernel is the reproduction kernel. -/
theorem kernel_eq_powerLaw : P.Kernel = G.powerLaw.modelKernel :=
  G.kernel_eq_model

/-- The reproduction kernel is Hermitian once global Bergman power-law data
identifies it with the selected model kernel. -/
theorem kernel_hermitian (G : GlobalBergmanPowerLaw P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) := by
  calc
    P.Kernel w z = G.powerLaw.modelKernel w z := by
      rw [G.kernel_eq_model]
    _ = star (G.powerLaw.modelKernel z w) :=
      G.modelKernel_hermitian z w
    _ = star (P.Kernel z w) := by
      rw [G.kernel_eq_model]

end GlobalBergmanPowerLaw

/-- Structured radial-weight identity behind GBR.1.

The global radial-weight argument should identify the actual weight with a
radial profile, identify that profile with the Bergman power-law profile, and
then reconstruct the kernel from the resulting pointwise power-law profile. -/
structure RadialWeightPowerLawIdentity (P : ReproductionProblem)
    (powerLaw : BergmanPowerLawData P) where
  radius : P.Point -> ℝ
  radialWeight : P.Point -> ℝ
  radialProfile : ℝ -> ℝ
  powerLawProfile : ℝ -> ℝ
  radialWeight_eq_profile :
    ∀ z : P.Point, radialWeight z = radialProfile (radius z)
  radialProfile_eq_powerLawProfile :
    radialProfile = powerLawProfile
  kernel_eq_of_profile :
    (∀ z : P.Point, radialWeight z = powerLawProfile (radius z)) ->
      P.Kernel = powerLaw.modelKernel

namespace RadialWeightPowerLawIdentity

variable {P : ReproductionProblem} {powerLaw : BergmanPowerLawData P}
    (I : RadialWeightPowerLawIdentity P powerLaw)

/-- The recorded radial profile identity gives the pointwise power-law profile
identity for the global weight. -/
theorem radialWeight_eq_powerLawProfile :
    ∀ z : P.Point, I.radialWeight z = I.powerLawProfile (I.radius z) := by
  intro z
  rw [I.radialWeight_eq_profile z, I.radialProfile_eq_powerLawProfile]

/-- The structured radial-weight identity reconstructs the power-law kernel. -/
theorem kernel_eq_powerLaw
    (I : RadialWeightPowerLawIdentity P powerLaw) :
    P.Kernel = powerLaw.modelKernel :=
  I.kernel_eq_of_profile
    I.radialWeight_eq_powerLawProfile

end RadialWeightPowerLawIdentity

/-- A global Bergman radial-weight calculation.

The field `identity` records the actual radial-profile calculation behind the
global radial-weight argument, rather than an arbitrary proposition. -/
structure BergmanRadialWeight (P : ReproductionProblem) where
  powerLaw : BergmanPowerLawData P
  identity : RadialWeightPowerLawIdentity P powerLaw

/-- The induced radial Kähler weight has global Bergman form. -/
structure GlobalRadialWeight (P : ReproductionProblem) where
  radialWeight : BergmanRadialWeight P

namespace BergmanRadialWeight

variable {P : ReproductionProblem} (W : BergmanRadialWeight P)

/-- The concrete global radial weight. -/
def radialWeight : P.Point -> ℝ :=
  W.identity.radialWeight

/-- The concrete radius used by the radial-weight calculation. -/
def radius : P.Point -> ℝ :=
  W.identity.radius

/-- The global radial weight agrees pointwise with the selected power-law
profile. -/
theorem radialWeight_eq_powerLawProfile :
    ∀ z : P.Point, W.radialWeight z = W.identity.powerLawProfile (W.radius z) :=
  W.identity.radialWeight_eq_powerLawProfile

/-- A global radial-weight computation selects a global power-law kernel. -/
def toGlobalBergmanPowerLaw : GlobalBergmanPowerLaw P where
  powerLaw := W.powerLaw
  kernel_eq_model := RadialWeightPowerLawIdentity.kernel_eq_powerLaw W.identity

end BergmanRadialWeight

/-- GBR.1: global radial-weight rigidity. -/
def global_radial_weight_rigidity {P : ReproductionProblem}
    (h : GlobalRadialWeight P) : GlobalBergmanPowerLaw P :=
  h.radialWeight.toGlobalBergmanPowerLaw

/-- Data package retaining the full GBR.1 radial-weight rigidity route from a
global radial-weight input to the selected global Bergman power-law kernel. -/
structure RadialWeightRigidityProofData (P : ReproductionProblem) where
  inputs : GlobalRadialWeight P
  radialWeight : BergmanRadialWeight P
  radialWeight_eq : radialWeight = inputs.radialWeight
  globalPowerLaw : GlobalBergmanPowerLaw P
  globalPowerLaw_eq : globalPowerLaw = global_radial_weight_rigidity inputs

/-- Build the data-carrying GBR.1 radial-weight rigidity package. -/
def radial_weight_rigidity_proof_data {P : ReproductionProblem}
    (h : GlobalRadialWeight P) : RadialWeightRigidityProofData P where
  inputs := h
  radialWeight := h.radialWeight
  radialWeight_eq := rfl
  globalPowerLaw := global_radial_weight_rigidity h
  globalPowerLaw_eq := rfl

@[simp]
theorem radial_weight_rigidity_proof_data_inputs {P : ReproductionProblem}
    (h : GlobalRadialWeight P) :
    (radial_weight_rigidity_proof_data h).inputs = h :=
  rfl

/-- The constructed GBR.1 proof package retains the radial-weight input
definitionally. -/
@[simp]
theorem radial_weight_rigidity_proof_data_radialWeight
    {P : ReproductionProblem} (h : GlobalRadialWeight P) :
    (radial_weight_rigidity_proof_data h).radialWeight = h.radialWeight :=
  rfl

/-- The constructed GBR.1 proof package retains the selected global Bergman
power-law package definitionally. -/
@[simp]
theorem radial_weight_rigidity_proof_data_globalPowerLaw
    {P : ReproductionProblem} (h : GlobalRadialWeight P) :
    (radial_weight_rigidity_proof_data h).globalPowerLaw =
      global_radial_weight_rigidity h :=
  rfl

/-- The constructed GBR.1 proof package keeps the selected power-law data from
the radial-weight calculation. -/
theorem radial_weight_rigidity_proof_data_globalPowerLaw_powerLaw
    {P : ReproductionProblem} (h : GlobalRadialWeight P) :
    (radial_weight_rigidity_proof_data h).globalPowerLaw.powerLaw =
      h.radialWeight.powerLaw :=
  rfl

/-- The constructed GBR.1 proof package projects directly to the selected
global Bergman power-law kernel. -/
def radial_weight_rigidity_proof_data_toGlobalBergmanPowerLaw
    {P : ReproductionProblem} (h : GlobalRadialWeight P) :
    GlobalBergmanPowerLaw P :=
  (radial_weight_rigidity_proof_data h).globalPowerLaw

/-- The constructed GBR.1 proof package identifies the reproduction kernel with
the selected radial-weight power-law model kernel. -/
theorem radial_weight_rigidity_proof_data_kernel_eq_powerLaw
    {P : ReproductionProblem} (h : GlobalRadialWeight P) :
    P.Kernel =
      (radial_weight_rigidity_proof_data h).globalPowerLaw.powerLaw.modelKernel :=
  (global_radial_weight_rigidity h).kernel_eq_powerLaw

/-- The constructed GBR.1 proof package gives Hermitian symmetry of the
selected reproduction kernel. -/
theorem radial_weight_rigidity_proof_data_kernel_hermitian
    {P : ReproductionProblem} (h : GlobalRadialWeight P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanPowerLaw.kernel_hermitian (global_radial_weight_rigidity h) z w

namespace RadialWeightRigidityProofData

variable {P : ReproductionProblem} (D : RadialWeightRigidityProofData P)

/-- The package retains the radial-weight input from the global radial-weight
hypothesis. -/
theorem radialWeight_eq_inputs :
    D.radialWeight = D.inputs.radialWeight :=
  D.radialWeight_eq

/-- The package retains the concrete radial-weight calculation. -/
theorem radialWeight_eq_powerLawProfile :
    ∀ z : P.Point,
      D.radialWeight.radialWeight z =
        D.radialWeight.identity.powerLawProfile (D.radialWeight.radius z) :=
  D.radialWeight.radialWeight_eq_powerLawProfile

/-- The selected global power-law package keeps the power-law data from the
retained radial-weight calculation. -/
theorem globalPowerLaw_powerLaw :
    D.globalPowerLaw.powerLaw = D.radialWeight.powerLaw := by
  rw [D.globalPowerLaw_eq, D.radialWeight_eq]
  rfl

/-- The selected global power-law has nonzero exponent. -/
theorem exponent_ne_zero :
    D.globalPowerLaw.powerLaw.exponent ≠ 0 :=
  D.globalPowerLaw.exponent_ne_zero

/-- The selected global power-law model kernel is Hermitian. -/
theorem modelKernel_hermitian (z w : P.Point) :
    D.globalPowerLaw.powerLaw.modelKernel w z =
      star (D.globalPowerLaw.powerLaw.modelKernel z w) :=
  D.globalPowerLaw.modelKernel_hermitian z w

/-- The package projects to the selected global Bergman power-law kernel. -/
def toGlobalBergmanPowerLaw : GlobalBergmanPowerLaw P :=
  D.globalPowerLaw

/-- The selected global Bergman power-law identifies the problem kernel with
its model kernel. -/
theorem kernel_eq_powerLaw :
    P.Kernel = D.globalPowerLaw.powerLaw.modelKernel :=
  D.globalPowerLaw.kernel_eq_powerLaw

/-- The selected global Bergman power-law has Hermitian reproduction kernel. -/
theorem kernel_hermitian
    (D : RadialWeightRigidityProofData P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanPowerLaw.kernel_hermitian D.globalPowerLaw z w

end RadialWeightRigidityProofData

/-- Package a closed-form complex-ball kernel as global Bergman power-law data. -/
noncomputable def BergmanPowerLawData.ofClosedFormBall {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormBergmanPowerLawData P) :
    BergmanPowerLawData P where
  exponent := D.exponent
  exponent_ne_zero := D.exponent_ne_zero
  modelKernel := D.modelKernel
  modelKernel_hermitian :=
    BoundaryScalarObstruction.ClosedFormBergmanPowerLawData.modelKernel_hermitian D

/-- Closed-form complex-ball data gives the global Bergman power-law package. -/
noncomputable def GlobalBergmanPowerLaw.ofClosedFormBall {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormBergmanPowerLawData P) :
    GlobalBergmanPowerLaw P where
  powerLaw := BergmanPowerLawData.ofClosedFormBall D
  kernel_eq_model :=
    BoundaryScalarObstruction.ClosedFormBergmanPowerLawData.kernel_eq_model D

/-- Package a Euclidean closed-form complex-ball kernel as global Bergman
power-law data. -/
noncomputable def BergmanPowerLawData.ofClosedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    BergmanPowerLawData P where
  exponent := D.exponent
  exponent_ne_zero := D.exponent_ne_zero
  modelKernel := D.modelKernel
  modelKernel_hermitian :=
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.modelKernel_hermitian D

/-- Euclidean closed-form complex-ball data gives the global Bergman power-law
package. -/
noncomputable def GlobalBergmanPowerLaw.ofClosedFormEuclideanBall
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P) :
    GlobalBergmanPowerLaw P where
  powerLaw := BergmanPowerLawData.ofClosedFormEuclideanBall D
  kernel_eq_model :=
    BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_eq_model D

/-- The global Bergman power-law package imported from Euclidean closed-form
ball data has nonzero kernel diagonal. -/
theorem GlobalBergmanPowerLaw.ofClosedFormEuclideanBall_kernel_diag_ne_zero
    {P : ReproductionProblem}
    (D : BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData P)
    (z : P.Point) :
    P.Kernel z z ≠ 0 :=
  BoundaryScalarObstruction.ClosedFormEuclideanBergmanPowerLawData.kernel_diag_ne_zero D z

/-- A finite coefficient convolution at order `J`.

The right coefficient may already include the complementary `J - i` indexing
from the analytic convolution; this structure records the finite algebraic
collapse needed by the Taylor-path argument. -/
structure FiniteCoefficientConvolution where
  order : Nat
  leftCoefficient : Fin (order + 1) -> Complex
  rightCoefficient : Fin (order + 1) -> Complex
  leadingIndex : Fin (order + 1)
  leadingCoefficient : Complex
  leadingCoefficient_eq :
    leftCoefficient leadingIndex * rightCoefficient leadingIndex = leadingCoefficient
  offLeading_vanish :
    ∀ i : Fin (order + 1), i ≠ leadingIndex ->
      leftCoefficient i * rightCoefficient i = 0

namespace FiniteCoefficientConvolution

variable (C : FiniteCoefficientConvolution)

/-- The finite convolution sum at this order. -/
noncomputable def convolutionSum : Complex :=
  ∑ i : Fin (C.order + 1), C.leftCoefficient i * C.rightCoefficient i

/-- The convolution sum collapses to the leading coefficient when every
off-leading summand vanishes. -/
theorem convolutionSum_eq_leadingCoefficient :
    C.convolutionSum = C.leadingCoefficient := by
  have hsum :
      (∑ i : Fin (C.order + 1), C.leftCoefficient i * C.rightCoefficient i) =
        C.leftCoefficient C.leadingIndex * C.rightCoefficient C.leadingIndex := by
    refine Finset.sum_eq_single C.leadingIndex ?hoff ?hnotmem
    · intro i _hi hne
      exact C.offLeading_vanish i hne
    · intro hnotmem
      exact False.elim (hnotmem (Finset.mem_univ C.leadingIndex))
  rw [convolutionSum, hsum, C.leadingCoefficient_eq]

/-- A nonzero leading coefficient makes the collapsed convolution nonzero. -/
theorem convolutionSum_ne_zero (h : C.leadingCoefficient ≠ 0) :
    C.convolutionSum ≠ 0 := by
  rw [C.convolutionSum_eq_leadingCoefficient]
  exact h

end FiniteCoefficientConvolution

/-- A coefficient-convolution estimate used by the Taylor path.

This is now a finite collapsed convolution rather than an arbitrary proposition:
the estimate is proved by `Finset.sum_eq_single` from an explicit leading term
and vanishing of all other summands. -/
structure ConvolutionSizeEstimate (J : Nat) where
  convolution : FiniteCoefficientConvolution
  order_eq : convolution.order = J

namespace ConvolutionSizeEstimate

variable {J : Nat} (E : ConvolutionSizeEstimate J)

/-- The recorded finite convolution estimate is available as a theorem. -/
theorem holds :
    E.convolution.convolutionSum = E.convolution.leadingCoefficient :=
  E.convolution.convolutionSum_eq_leadingCoefficient

/-- If the leading coefficient is nonzero, the collapsed convolution is nonzero. -/
theorem convolution_ne_zero_of_leading_ne_zero
    (h : E.convolution.leadingCoefficient ≠ 0) :
    E.convolution.convolutionSum ≠ 0 :=
  E.convolution.convolutionSum_ne_zero h

end ConvolutionSizeEstimate

/-- Completion data for a Taylor path around a Bergman power-law model.

The analytic Taylor theorem supplies a reconstructed kernel for the expansion,
identifies the problem kernel with that reconstruction, and proves that the
reconstruction collapses to the base power-law model when every correction
coefficient vanishes. -/
structure TaylorPathCompletionData (P : ReproductionProblem)
    (basePowerLaw : BergmanPowerLawData P) (correctionAt : Nat -> Complex) where
  reconstructedKernel : P.Point -> P.Point -> Complex
  kernel_eq_reconstructed : P.Kernel = reconstructedKernel
  reconstructed_eq_base_of_all_corrections_zero :
    (∀ J : Nat, correctionAt J = 0) -> reconstructedKernel = basePowerLaw.modelKernel

namespace TaylorPathCompletionData

variable {P : ReproductionProblem} {basePowerLaw : BergmanPowerLawData P}
    {correctionAt : Nat -> Complex}
    (C : TaylorPathCompletionData P basePowerLaw correctionAt)

/-- Once all Taylor corrections vanish, the reconstructed kernel is the base
power-law kernel. -/
theorem reconstructed_eq_base
    (h : ∀ J : Nat, correctionAt J = 0) :
    C.reconstructedKernel = basePowerLaw.modelKernel :=
  C.reconstructed_eq_base_of_all_corrections_zero h

/-- Completion data turns correction-vanishing into equality between the
problem kernel and the base power-law kernel. -/
theorem kernel_eq_base_of_all_corrections_zero
    (C : TaylorPathCompletionData P basePowerLaw correctionAt)
    (h : ∀ J : Nat, correctionAt J = 0) :
    P.Kernel = basePowerLaw.modelKernel := by
  rw [TaylorPathCompletionData.kernel_eq_reconstructed C,
    TaylorPathCompletionData.reconstructed_eq_base C h]

end TaylorPathCompletionData

/-- A Taylor expansion around a Bergman power-law model.

The correction coefficients measure the failure of the kernel to equal the
base power-law model, while the completion package records the analytic
reconstruction theorem used after all corrections vanish. -/
structure TaylorPathExpansion (P : ReproductionProblem) where
  basePowerLaw : BergmanPowerLawData P
  correctionAt : Nat -> Complex
  completion : TaylorPathCompletionData P basePowerLaw correctionAt

namespace TaylorPathExpansion

variable {P : ReproductionProblem} (E : TaylorPathExpansion P)

/-- The expansion completion theorem specialized to this Taylor path. -/
theorem kernel_eq_base_of_all_corrections_zero
    (h : ∀ J : Nat, E.correctionAt J = 0) :
    P.Kernel = E.basePowerLaw.modelKernel :=
  TaylorPathCompletionData.kernel_eq_base_of_all_corrections_zero
    E.completion h

end TaylorPathExpansion

/-- A nonzero order-`J` radial correction in a Taylor path. -/
structure OrderJRadialCorrection {P : ReproductionProblem}
    (E : TaylorPathExpansion P) (J : Nat) where
  correction_ne_zero : E.correctionAt J ≠ 0

/-- The coefficient correction forced by a nonzero radial correction. -/
structure OrderJCoefficientCorrection {P : ReproductionProblem}
    (E : TaylorPathExpansion P) (J : Nat) where
  radialCorrection : OrderJRadialCorrection E J
  deformationFactor : BoundaryScalarObstruction.BoundaryDeformationFactor.{u, v} P
  deformation_nonradial : deformationFactor.IsNonRadial

/-- Concrete boundary-transfer data for the order-`J` coefficient correction.

The analytic coefficient calculation supplies a nonzero transfer coefficient
and two equal-radius boundary points whose values differ by exactly that
coefficient times the `J`th Taylor correction.  This is the formal bridge from
"nonzero correction coefficient" to "non-radial boundary deformation". -/
structure OrderJBoundaryTransfer {P : ReproductionProblem}
    (E : TaylorPathExpansion P) (J : Nat) where
  deformationFactor : BoundaryScalarObstruction.BoundaryDeformationFactor.{u, v} P
  first : deformationFactor.point
  second : deformationFactor.point
  same_radius :
    deformationFactor.radius first = deformationFactor.radius second
  transferCoefficient : Complex
  transferCoefficient_ne_zero : transferCoefficient ≠ 0
  value_first_eq :
    deformationFactor.value first = transferCoefficient * E.correctionAt J
  value_second_eq :
    deformationFactor.value second = 0

namespace OrderJBoundaryTransfer

variable {P : ReproductionProblem} {E : TaylorPathExpansion P} {J : Nat}
    (T : OrderJBoundaryTransfer.{u, v} E J)

/-- The boundary-transfer data determines the two-axis frame used by the
boundary scalar-obstruction interface. -/
def twoAxisFrame :
    T.deformationFactor.TwoAxisBoundaryFrame where
  axisOne := T.first
  axisTwo := T.second
  same_radius := T.same_radius

/-- A nonzero order-`J` correction separates the two boundary values recorded by
the transfer witness.  The only algebraic input is Mathlib's `mul_ne_zero`. -/
theorem valuesSeparate (R : OrderJRadialCorrection E J) :
    T.deformationFactor.value T.first ≠ T.deformationFactor.value T.second := by
  rw [T.value_first_eq, T.value_second_eq]
  exact mul_ne_zero T.transferCoefficient_ne_zero R.correction_ne_zero

/-- A nonzero order-`J` correction separates the stored two-axis frame. -/
theorem twoAxisFrame_valuesSeparate (R : OrderJRadialCorrection E J) :
    (T.twoAxisFrame).ValuesSeparate :=
  T.valuesSeparate R

/-- The concrete non-radial witness produced by an order-`J` transfer. -/
def nonRadialWitness (R : OrderJRadialCorrection E J) :
    BoundaryScalarObstruction.NonRadialWitness
      T.deformationFactor.radius T.deformationFactor.value :=
  (T.twoAxisFrame).toNonRadialWitness (T.twoAxisFrame_valuesSeparate R)

/-- A transfer witness turns a nonzero order-`J` correction into a non-radial
boundary deformation. -/
theorem isNonRadial (R : OrderJRadialCorrection E J) :
    T.deformationFactor.IsNonRadial :=
  T.deformationFactor.isNonRadial_of_witness (T.nonRadialWitness R)

end OrderJBoundaryTransfer

namespace OrderJCoefficientCorrection

/-- GBR.4: an order-`J` coefficient correction changes the boundary deformation
factor, producing a non-radial witness. -/
theorem changes_boundary_deformation {P : ReproductionProblem}
    {E : TaylorPathExpansion P} {J : Nat}
    (C : OrderJCoefficientCorrection.{u, v} E J) :
    C.deformationFactor.IsNonRadial :=
  C.deformation_nonradial

/-- A concrete transfer witness constructs the order-`J` coefficient correction
forced by a nonzero order-`J` radial correction. -/
def ofBoundaryTransfer {P : ReproductionProblem}
    {E : TaylorPathExpansion P} {J : Nat}
    (R : OrderJRadialCorrection E J)
    (T : OrderJBoundaryTransfer.{u, v} E J) :
    OrderJCoefficientCorrection.{u, v} E J where
  radialCorrection := R
  deformationFactor := T.deformationFactor
  deformation_nonradial := T.isNonRadial R

end OrderJCoefficientCorrection

/-- The Taylor-path forcing step: every nonzero radial correction forces a
coefficient correction at the same order. -/
structure TaylorPathForcingData (P : ReproductionProblem)
    (E : TaylorPathExpansion P) where
  convolutionEstimate : (J : Nat) -> ConvolutionSizeEstimate J
  coefficientCorrectionOfRadialCorrection :
    ∀ J : Nat, OrderJRadialCorrection E J ->
      OrderJCoefficientCorrection.{u, v} E J

/-- A more concrete forcing package: instead of assuming an arbitrary function
from radial corrections to coefficient corrections, provide an explicit
boundary-transfer witness at each order. -/
structure TaylorPathBoundaryTransferData (P : ReproductionProblem)
    (E : TaylorPathExpansion P) where
  convolutionEstimate : (J : Nat) -> ConvolutionSizeEstimate J
  transferAt : ∀ J : Nat, OrderJBoundaryTransfer.{u, v} E J

namespace TaylorPathBoundaryTransferData

/-- Boundary-transfer witnesses assemble into the Taylor-path forcing data used
by the global rigidity induction. -/
def toTaylorPathForcingData {P : ReproductionProblem} {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) :
    TaylorPathForcingData.{u, v} P E where
  convolutionEstimate := D.convolutionEstimate
  coefficientCorrectionOfRadialCorrection := fun J R =>
    OrderJCoefficientCorrection.ofBoundaryTransfer R (D.transferAt J)

/-- The concrete transfer package gives the order-`J` coefficient correction
constructor directly. -/
def orderJ_coefficient_correction {P : ReproductionProblem}
    {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) (J : Nat)
    (R : OrderJRadialCorrection E J) :
    OrderJCoefficientCorrection.{u, v} E J :=
  OrderJCoefficientCorrection.ofBoundaryTransfer R (D.transferAt J)

/-- The forcing package built from boundary-transfer data uses the same
convolution estimate at order `J`. -/
theorem toTaylorPathForcingData_convolutionEstimate {P : ReproductionProblem}
    {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) (J : Nat) :
    D.toTaylorPathForcingData.convolutionEstimate J =
      D.convolutionEstimate J :=
  rfl

/-- The forcing package built from boundary-transfer data uses the stored
order-`J` transfer witness to produce coefficient corrections. -/
theorem toTaylorPathForcingData_coefficientCorrectionOfRadialCorrection
    {P : ReproductionProblem} {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) (J : Nat)
    (R : OrderJRadialCorrection E J) :
    D.toTaylorPathForcingData.coefficientCorrectionOfRadialCorrection J R =
      OrderJCoefficientCorrection.ofBoundaryTransfer R (D.transferAt J) :=
  rfl

/-- The coefficient-correction constructor exported by the forcing package is
the concrete boundary-transfer constructor. -/
theorem toTaylorPathForcingData_orderJ_coefficient_correction
    {P : ReproductionProblem} {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) (J : Nat)
    (R : OrderJRadialCorrection E J) :
    D.toTaylorPathForcingData.coefficientCorrectionOfRadialCorrection J R =
      D.orderJ_coefficient_correction J R :=
  rfl

/-- The concrete order-`J` coefficient correction retains the radial correction
that produced it. -/
theorem orderJ_coefficient_correction_radialCorrection
    {P : ReproductionProblem} {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) (J : Nat)
    (R : OrderJRadialCorrection E J) :
    (D.orderJ_coefficient_correction J R).radialCorrection = R :=
  rfl

/-- The concrete order-`J` coefficient correction retains the deformation
factor from the order-`J` boundary-transfer witness. -/
theorem orderJ_coefficient_correction_deformationFactor
    {P : ReproductionProblem} {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) (J : Nat)
    (R : OrderJRadialCorrection E J) :
    (D.orderJ_coefficient_correction J R).deformationFactor =
      (D.transferAt J).deformationFactor :=
  rfl

/-- The concrete boundary-transfer package retains the convolution-size
estimate attached to order `J`. -/
theorem convolution_size_estimate {P : ReproductionProblem}
    {E : TaylorPathExpansion P}
    (D : TaylorPathBoundaryTransferData.{u, v} P E) (J : Nat) :
    (D.convolutionEstimate J).convolution.convolutionSum =
      (D.convolutionEstimate J).convolution.leadingCoefficient :=
  (D.convolutionEstimate J).holds

end TaylorPathBoundaryTransferData

namespace TaylorPathForcingData

/-- GBR.5: an order-`J` radial correction forces an order-`J` coefficient
correction. -/
def orderJ_radial_correction_forces_orderJ_coefficient_correction
    {P : ReproductionProblem} {E : TaylorPathExpansion P}
    (F : TaylorPathForcingData.{u, v} P E) (J : Nat)
    (R : OrderJRadialCorrection E J) :
    OrderJCoefficientCorrection.{u, v} E J :=
  F.coefficientCorrectionOfRadialCorrection J R

/-- GBR.3: the convolution-size estimate attached to order `J`. -/
theorem convolution_size_estimate
    {P : ReproductionProblem} {E : TaylorPathExpansion P}
    (F : TaylorPathForcingData.{u, v} P E) (J : Nat) :
    (F.convolutionEstimate J).convolution.convolutionSum =
      (F.convolutionEstimate J).convolution.leadingCoefficient :=
  (F.convolutionEstimate J).holds

end TaylorPathForcingData

/-- The Taylor-path induction hypotheses used by the global rigidity program. -/
structure TaylorPathInductionHypotheses (P : ReproductionProblem) where
  expansion : TaylorPathExpansion P
  scalarBoundary :
    BoundaryScalarObstruction.PurelyScalarBoundaryObstruction.{u, v} P
  factorization :
    BoundaryScalarObstruction.BoundaryFactorizationData.{u, v} P
  boundaryTransfer : TaylorPathBoundaryTransferData.{u, v} P expansion

namespace TaylorPathInductionHypotheses

variable {P : ReproductionProblem} (H : TaylorPathInductionHypotheses.{u, v} P)

/-- The concrete boundary-transfer package supplies the forcing data used by
the Taylor-path induction. -/
def forcing : TaylorPathForcingData.{u, v} P H.expansion :=
  H.boundaryTransfer.toTaylorPathForcingData

/-- The induction forcing package is exactly the one assembled from the
concrete boundary-transfer witnesses. -/
theorem forcing_eq_boundaryTransfer :
    H.forcing = H.boundaryTransfer.toTaylorPathForcingData :=
  rfl

/-- The Taylor-path induction hypotheses retain the concrete boundary-transfer
witness at order `J`. -/
def boundaryTransferAt (J : Nat) :
    OrderJBoundaryTransfer.{u, v} H.expansion J :=
  H.boundaryTransfer.transferAt J

/-- The induction forcing package uses the retained convolution estimate at
order `J`. -/
theorem forcing_convolutionEstimate_eq_boundaryTransfer (J : Nat) :
    H.forcing.convolutionEstimate J =
      H.boundaryTransfer.convolutionEstimate J :=
  rfl

/-- The induction forcing package uses the retained order-`J` boundary-transfer
witness to construct coefficient corrections. -/
theorem forcing_coefficientCorrection_eq_boundaryTransfer (J : Nat)
    (R : OrderJRadialCorrection H.expansion J) :
    H.forcing.coefficientCorrectionOfRadialCorrection J R =
      OrderJCoefficientCorrection.ofBoundaryTransfer R (H.boundaryTransferAt J) :=
  rfl

/-- The Taylor-path induction hypotheses retain the convolution-size estimate
at order `J`. -/
theorem convolution_size_estimate (J : Nat) :
    (H.boundaryTransfer.convolutionEstimate J).convolution.convolutionSum =
      (H.boundaryTransfer.convolutionEstimate J).convolution.leadingCoefficient :=
  H.boundaryTransfer.convolution_size_estimate J

/-- A nonzero leading term in the order-`J` convolution makes the collapsed
convolution nonzero. -/
theorem convolution_ne_zero_of_leading_ne_zero (J : Nat)
    (h :
      (H.boundaryTransfer.convolutionEstimate J).convolution.leadingCoefficient ≠ 0) :
    (H.boundaryTransfer.convolutionEstimate J).convolution.convolutionSum ≠ 0 :=
  (H.boundaryTransfer.convolutionEstimate J).convolution_ne_zero_of_leading_ne_zero h

/-- The retained order-`J` transfer witness separates its two boundary values
whenever the radial correction at that order is nonzero. -/
theorem boundaryTransfer_valuesSeparate (J : Nat)
    (R : OrderJRadialCorrection H.expansion J) :
    (H.boundaryTransferAt J).deformationFactor.value
        (H.boundaryTransferAt J).first ≠
      (H.boundaryTransferAt J).deformationFactor.value
        (H.boundaryTransferAt J).second :=
  (H.boundaryTransferAt J).valuesSeparate R

/-- The retained order-`J` transfer witness produces a non-radial boundary
deformation whenever the radial correction at that order is nonzero. -/
theorem boundaryTransfer_isNonRadial (J : Nat)
    (R : OrderJRadialCorrection H.expansion J) :
    (H.boundaryTransferAt J).deformationFactor.IsNonRadial :=
  (H.boundaryTransferAt J).isNonRadial R

/-- The scalar boundary obstruction rules out every non-radial boundary
deformation factor. -/
theorem boundaryDeformationConstant
    (H : TaylorPathInductionHypotheses.{u, v} P) :
    BoundaryScalarObstruction.BoundaryDeformationFactorConstant.{u, v} P := by
  intro L hL
  exact BoundaryScalarObstruction.nonradial_factor_spoils_pure_scalarity
    H.scalarBoundary
    (H.factorization.residueOf L)
    (H.factorization.residue_has_nonradial_witness L hL)

/-- The forcing package turns a nonzero order-`J` radial correction into the
corresponding coefficient correction. -/
def orderJCoefficientCorrection (J : Nat)
    (R : OrderJRadialCorrection H.expansion J) :
    OrderJCoefficientCorrection.{u, v} H.expansion J :=
  H.forcing.orderJ_radial_correction_forces_orderJ_coefficient_correction J R

/-- The order-`J` coefficient correction retained by the induction hypotheses
is the one built from the boundary-transfer witness. -/
theorem orderJCoefficientCorrection_eq_boundaryTransfer (J : Nat)
    (R : OrderJRadialCorrection H.expansion J) :
    H.orderJCoefficientCorrection J R =
      H.boundaryTransfer.orderJ_coefficient_correction J R :=
  rfl

/-- The retained order-`J` coefficient correction keeps the radial correction
that produced it. -/
theorem orderJCoefficientCorrection_radialCorrection (J : Nat)
    (R : OrderJRadialCorrection H.expansion J) :
    (H.orderJCoefficientCorrection J R).radialCorrection = R :=
  rfl

/-- The retained order-`J` coefficient correction keeps the deformation factor
from the order-`J` boundary-transfer witness. -/
theorem orderJCoefficientCorrection_deformationFactor (J : Nat)
    (R : OrderJRadialCorrection H.expansion J) :
    (H.orderJCoefficientCorrection J R).deformationFactor =
      (H.boundaryTransferAt J).deformationFactor :=
  rfl

/-- Any order-`J` radial correction would produce a non-radial boundary
deformation, contradicting scalar boundary rigidity. -/
theorem rejectsOrderJRadialCorrection (J : Nat) :
    ¬ OrderJRadialCorrection H.expansion J := by
  intro R
  let C : OrderJCoefficientCorrection.{u, v} H.expansion J :=
    H.orderJCoefficientCorrection J R
  exact H.boundaryDeformationConstant C.deformationFactor C.deformation_nonradial

/-- Pointwise contradiction form for a nonzero Taylor correction. -/
theorem correction_ne_zero_contradiction (J : Nat)
    (hne : H.expansion.correctionAt J ≠ 0) : False :=
  H.rejectsOrderJRadialCorrection J ⟨hne⟩

/-- All Taylor corrections vanish: a nonzero correction would force a non-radial
boundary deformation, contradicting scalar boundary rigidity. -/
theorem corrections_vanish : ∀ J : Nat, H.expansion.correctionAt J = 0 := by
  intro J
  by_contra hne
  exact H.correction_ne_zero_contradiction J hne

/-- Pointwise form of Taylor correction vanishing. -/
theorem correctionAt_eq_zero (J : Nat) :
    H.expansion.correctionAt J = 0 :=
  H.corrections_vanish J

/-- Taylor-path induction identifies the problem kernel with the base
Bergman power-law model. -/
theorem kernel_eq_basePowerLaw :
    P.Kernel = H.expansion.basePowerLaw.modelKernel :=
  H.expansion.kernel_eq_base_of_all_corrections_zero H.corrections_vanish

/-- The Taylor expansion package becomes a global power-law kernel once every
correction vanishes. -/
def toGlobalBergmanPowerLaw : GlobalBergmanPowerLaw P where
  powerLaw := H.expansion.basePowerLaw
  kernel_eq_model := H.kernel_eq_basePowerLaw

/-- The global power-law package produced by Taylor induction has the same base
power-law data as the Taylor expansion. -/
theorem toGlobalBergmanPowerLaw_powerLaw :
    H.toGlobalBergmanPowerLaw.powerLaw = H.expansion.basePowerLaw :=
  rfl

/-- The Taylor-induction global power-law package exposes the kernel equality
to the base power-law model. -/
theorem toGlobalBergmanPowerLaw_kernel_eq_powerLaw :
    P.Kernel = H.toGlobalBergmanPowerLaw.powerLaw.modelKernel :=
  H.toGlobalBergmanPowerLaw.kernel_eq_powerLaw

end TaylorPathInductionHypotheses

/-- GBR.6: Taylor-path induction scheme for global Bergman rigidity. -/
def taylor_path_global_bergman_rigidity {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    GlobalBergmanPowerLaw P :=
  h.toGlobalBergmanPowerLaw

/-- Data package retaining the full Taylor-path route used by GBR.3-GBR.6:
finite convolution estimates, boundary-transfer witnesses, correction
vanishing, and the final global Bergman power-law package. -/
structure TaylorPathRigidityProofData (P : ReproductionProblem) where
  inputs : TaylorPathInductionHypotheses.{u, v} P
  forcing : TaylorPathForcingData.{u, v} P inputs.expansion
  forcing_eq : forcing = inputs.forcing
  globalPowerLaw : GlobalBergmanPowerLaw P
  globalPowerLaw_eq : globalPowerLaw = taylor_path_global_bergman_rigidity inputs

/-- Build the data-carrying GBR Taylor-path rigidity package. -/
def taylor_path_rigidity_proof_data {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    TaylorPathRigidityProofData.{u, v} P where
  inputs := h
  forcing := h.forcing
  forcing_eq := rfl
  globalPowerLaw := taylor_path_global_bergman_rigidity h
  globalPowerLaw_eq := rfl

@[simp]
theorem taylor_path_rigidity_proof_data_inputs {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    (taylor_path_rigidity_proof_data h).inputs = h :=
  rfl

/-- The constructed Taylor-path proof package retains the forcing data
definitionally. -/
@[simp]
theorem taylor_path_rigidity_proof_data_forcing {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    (taylor_path_rigidity_proof_data h).forcing = h.forcing :=
  rfl

/-- The constructed Taylor-path proof package retains the selected global
Bergman power-law package definitionally. -/
@[simp]
theorem taylor_path_rigidity_proof_data_globalPowerLaw
    {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    (taylor_path_rigidity_proof_data h).globalPowerLaw =
      taylor_path_global_bergman_rigidity h :=
  rfl

/-- The constructed Taylor-path proof package keeps the Taylor expansion's base
power-law data as the selected global power-law data. -/
theorem taylor_path_rigidity_proof_data_globalPowerLaw_powerLaw
    {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    (taylor_path_rigidity_proof_data h).globalPowerLaw.powerLaw =
      h.expansion.basePowerLaw :=
  rfl

/-- The constructed Taylor-path proof package projects directly to the
selected global Bergman power-law kernel. -/
def taylor_path_rigidity_proof_data_toGlobalBergmanPowerLaw
    {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    GlobalBergmanPowerLaw P :=
  (taylor_path_rigidity_proof_data h).globalPowerLaw

/-- The constructed Taylor-path proof package identifies the reproduction
kernel with the base power-law model after all corrections vanish. -/
theorem taylor_path_rigidity_proof_data_kernel_eq_basePowerLaw
    {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    P.Kernel = h.expansion.basePowerLaw.modelKernel :=
  h.kernel_eq_basePowerLaw

/-- The constructed Taylor-path proof package identifies the reproduction
kernel with the selected global power-law model kernel. -/
theorem taylor_path_rigidity_proof_data_kernel_eq_powerLaw
    {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) :
    P.Kernel =
      (taylor_path_rigidity_proof_data h).globalPowerLaw.powerLaw.modelKernel :=
  (taylor_path_global_bergman_rigidity h).kernel_eq_powerLaw

/-- The constructed Taylor-path proof package retains pointwise vanishing of
every Taylor correction. -/
theorem taylor_path_rigidity_proof_data_correctionAt_eq_zero
    {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) (J : Nat) :
    h.expansion.correctionAt J = 0 :=
  h.correctionAt_eq_zero J

/-- The constructed Taylor-path proof package gives Hermitian symmetry of the
selected reproduction kernel. -/
theorem taylor_path_rigidity_proof_data_kernel_hermitian
    {P : ReproductionProblem}
    (h : TaylorPathInductionHypotheses.{u, v} P) (z w : P.Point) :
    P.Kernel w z = star (P.Kernel z w) :=
  GlobalBergmanPowerLaw.kernel_hermitian
    (taylor_path_global_bergman_rigidity h) z w

namespace TaylorPathRigidityProofData

variable {P : ReproductionProblem} (D : TaylorPathRigidityProofData.{u, v} P)

/-- The package retains the Taylor forcing data produced by the induction
hypotheses. -/
theorem forcing_eq_inputs :
    D.forcing = D.inputs.forcing :=
  D.forcing_eq

/-- The package retains the order-`J` boundary-transfer witness. -/
def boundaryTransferAt (J : Nat) :
    OrderJBoundaryTransfer.{u, v} D.inputs.expansion J :=
  D.inputs.boundaryTransferAt J

/-- The package retains the order-`J` convolution-size estimate. -/
theorem convolution_size_estimate (J : Nat) :
    (D.inputs.boundaryTransfer.convolutionEstimate J).convolution.convolutionSum =
      (D.inputs.boundaryTransfer.convolutionEstimate J).convolution.leadingCoefficient :=
  D.inputs.convolution_size_estimate J

/-- The retained forcing package has the same order-`J` convolution-size
estimate. -/
theorem forcing_convolution_size_estimate (J : Nat) :
    (D.forcing.convolutionEstimate J).convolution.convolutionSum =
      (D.forcing.convolutionEstimate J).convolution.leadingCoefficient := by
  rw [D.forcing_eq]
  exact D.inputs.forcing.convolution_size_estimate J

/-- The package retains the concrete boundary-transfer value separation route. -/
theorem boundaryTransfer_valuesSeparate (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    (D.boundaryTransferAt J).deformationFactor.value
        (D.boundaryTransferAt J).first ≠
      (D.boundaryTransferAt J).deformationFactor.value
        (D.boundaryTransferAt J).second :=
  D.inputs.boundaryTransfer_valuesSeparate J R

/-- The package retains the concrete boundary-transfer non-radiality route. -/
theorem boundaryTransfer_isNonRadial (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    (D.boundaryTransferAt J).deformationFactor.IsNonRadial :=
  D.inputs.boundaryTransfer_isNonRadial J R

/-- The package retains the order-`J` coefficient-correction constructor. -/
def orderJCoefficientCorrection (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    OrderJCoefficientCorrection.{u, v} D.inputs.expansion J :=
  D.inputs.orderJCoefficientCorrection J R

/-- The proof-data package keeps exactly the coefficient correction built by
the stored Taylor-path induction hypotheses. -/
theorem orderJCoefficientCorrection_eq_inputs (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    D.orderJCoefficientCorrection J R =
      D.inputs.orderJCoefficientCorrection J R :=
  rfl

/-- The proof-data package keeps the boundary-transfer construction of the
order-`J` coefficient correction. -/
theorem orderJCoefficientCorrection_eq_boundaryTransfer (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    D.orderJCoefficientCorrection J R =
      D.inputs.boundaryTransfer.orderJ_coefficient_correction J R :=
  D.inputs.orderJCoefficientCorrection_eq_boundaryTransfer J R

/-- The retained order-`J` coefficient correction keeps the radial correction
that produced it. -/
theorem orderJCoefficientCorrection_radialCorrection (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    (D.orderJCoefficientCorrection J R).radialCorrection = R :=
  D.inputs.orderJCoefficientCorrection_radialCorrection J R

/-- The retained order-`J` coefficient correction keeps the deformation factor
from the stored order-`J` boundary-transfer witness. -/
theorem orderJCoefficientCorrection_deformationFactor (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    (D.orderJCoefficientCorrection J R).deformationFactor =
      (D.boundaryTransferAt J).deformationFactor :=
  D.inputs.orderJCoefficientCorrection_deformationFactor J R

/-- The retained order-`J` coefficient correction is non-radial. -/
theorem orderJCoefficientCorrection_isNonRadial (J : Nat)
    (R : OrderJRadialCorrection D.inputs.expansion J) :
    (D.orderJCoefficientCorrection J R).deformationFactor.IsNonRadial :=
  (D.orderJCoefficientCorrection J R).deformation_nonradial

/-- The package retains the proof that every Taylor correction vanishes. -/
theorem corrections_vanish :
    ∀ J : Nat, D.inputs.expansion.correctionAt J = 0 :=
  D.inputs.corrections_vanish

/-- The package retains the pointwise correction-vanishing theorem. -/
theorem correctionAt_eq_zero (J : Nat) :
    D.inputs.expansion.correctionAt J = 0 :=
  D.inputs.correctionAt_eq_zero J

/-- The package retains the kernel equality with the Taylor base power-law
model. -/
theorem kernel_eq_basePowerLaw :
    P.Kernel = D.inputs.expansion.basePowerLaw.modelKernel :=
  D.inputs.kernel_eq_basePowerLaw

/-- The package projects to the selected global Bergman power-law kernel. -/
def toGlobalBergmanPowerLaw : GlobalBergmanPowerLaw P :=
  D.globalPowerLaw

/-- The selected global power-law package keeps the Taylor expansion's base
power-law data. -/
theorem globalPowerLaw_powerLaw :
    D.globalPowerLaw.powerLaw = D.inputs.expansion.basePowerLaw := by
  rw [D.globalPowerLaw_eq]
  rfl

/-- The selected Taylor global power-law has nonzero exponent. -/
theorem globalPowerLaw_exponent_ne_zero :
    D.globalPowerLaw.powerLaw.exponent ≠ 0 :=
  D.globalPowerLaw.exponent_ne_zero

/-- The selected Taylor global power-law model kernel is Hermitian. -/
theorem globalPowerLaw_modelKernel_hermitian (z w : P.Point) :
    D.globalPowerLaw.powerLaw.modelKernel w z =
      star (D.globalPowerLaw.powerLaw.modelKernel z w) :=
  D.globalPowerLaw.modelKernel_hermitian z w

/-- The selected global Bergman power-law identifies the problem kernel with
its selected model kernel. -/
theorem globalPowerLaw_kernel_eq_powerLaw :
    P.Kernel = D.globalPowerLaw.powerLaw.modelKernel := by
  rw [D.globalPowerLaw_eq]
  exact
    TaylorPathInductionHypotheses.toGlobalBergmanPowerLaw_kernel_eq_powerLaw
      D.inputs

end TaylorPathRigidityProofData

end GlobalBergmanRigidity
end Drk
