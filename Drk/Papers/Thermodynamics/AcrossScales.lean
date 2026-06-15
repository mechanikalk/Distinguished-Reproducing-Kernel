import Drk.Papers.Thermodynamics

/-!
# Thermodynamics Across Scales

Conservative Lean intake for the thermodynamics-across-scales paper.  The
module records shell-core and local Gaussian/OU scale-dominance interfaces used
by downstream dominant-balance arguments.  It does not turn those interfaces
into a Navier-Stokes regularity theorem.
-/

namespace Drk
namespace ThermodynamicsAcrossScales

universe u

/-- Exact canonical family viewed across scales.  The fields are deliberately
minimal: downstream papers may use the family only through inherited exact
thermodynamic data and named scale-regime facts. -/
structure ExactCanonicalScaleFamily where
  State : Type u
  exactThermodynamicDataInherited : Prop
  sameExactLawAcrossScales : Prop
  noExternalCoarseGraining : Prop

/-- Shell-core crossover target from the across-scales paper. -/
structure ShellCoreCrossover (F : ExactCanonicalScaleFamily.{u}) where
  crossoverThresholdExists : Prop
  coreRegimeIdentified : Prop
  shellRegimeIdentified : Prop
  inheritedFromExactCanonicalFamily : Prop

/-- Local Gaussian or Ornstein-Uhlenbeck dominance target used as a
dominant-balance template. -/
structure LocalGaussianDominance (F : ExactCanonicalScaleFamily.{u}) where
  localGaussianRegime : Prop
  localOURegime : Prop
  dominanceByScaleInsideSameLaw : Prop
  notAnExternalAveragingPostulate : Prop

/-- Intake record for the across-scales source paper.  It supplies a scale
logic template for later hierarchy estimates, not a closed fluid regularity
proof. -/
structure AcrossScalesIntake where
  family : ExactCanonicalScaleFamily.{u}
  shellCore : ShellCoreCrossover family
  localDominance : LocalGaussianDominance family
  noNavierStokesRegularityTheoremClaimed : Prop

end ThermodynamicsAcrossScales
end Drk
