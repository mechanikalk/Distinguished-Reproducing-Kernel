import Drk.Papers.ScalarObstructionRigidity

/-!
# No Free Parameters: Scalar Obstruction Layer

This file gives FPL Section 4 paper-facing names to the scalar boundary-layer
calculation imported from the scalar-obstruction rigidity companion paper.

The analytic content lives in
`ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData`: after dividing by
the common boundary blow-up normalizer, the scalar coefficient tends to a
nonzero residue.  FPL uses exactly that normalized nonzero limit as the scalar
obstruction extracted from the divergent integral defining `T K`.
-/

namespace Drk
namespace NoFreeParameters

open Filter
open scoped Topology

universe v

variable {ι : Type v}

/-- FPL Section 4 scalar-obstruction data.

The field `asymptotic` is the companion-paper boundary-layer expansion of the
radial scalar coefficient.  Its normalized limit and nonzero coefficient are
the formal residue used by the FPL obstruction argument.
-/
structure ScalarObstructionIntegralData (P : ReproductionProblem) (l : Filter ι) where
  asymptotic : ScalarObstructionRigidity.BoundaryLayerScalarAsymptoticData l

namespace ScalarObstructionIntegralData

variable {P : ReproductionProblem} {l : Filter ι}
    (D : ScalarObstructionIntegralData P l)

/-- The scalar residue extracted from the boundary-layer integral. -/
def boundaryResidue : Complex :=
  D.asymptotic.boundaryCoefficient

/-- The normalized radial coefficient used in the scalar obstruction. -/
noncomputable def normalizedCoefficient (k : ι) : Complex :=
  D.asymptotic.radialCoefficient k / D.asymptotic.normalizer k

/-- FPL 4.1: the boundary-layer integral has a nonzero normalized scalar
divergence. -/
theorem integral_defining_TK_diverges :
    Tendsto D.normalizedCoefficient l (𝓝 D.boundaryResidue) ∧
      D.boundaryResidue ≠ 0 :=
  ⟨by
    simpa [normalizedCoefficient, boundaryResidue] using
      D.asymptotic.radial_boundary_tendsto,
   by
    simpa [boundaryResidue] using D.asymptotic.boundaryCoefficient_ne_zero⟩

/-- FPL 4.2: the scalar divergence has the boundary-layer residue as its
normalized limit. -/
theorem asymptotic_scalar_divergence :
    Tendsto D.normalizedCoefficient l (𝓝 D.boundaryResidue) :=
  (D.integral_defining_TK_diverges).1

/-- FPL 4.3: the extracted scalar residue is nonzero. -/
theorem scalar_residue_ne_zero :
    D.boundaryResidue ≠ 0 :=
  (D.integral_defining_TK_diverges).2

end ScalarObstructionIntegralData

/-- The one-dimensional singular cutoff from SOR supplies FPL scalar-obstruction
data. -/
noncomputable def scalarObstructionIntegralDataOfSingularPowerCutoff
    (P : ReproductionProblem) {d : Nat} (C : Complex) (hd : d ≠ 0)
    (hC : C ≠ 0) :
    ScalarObstructionIntegralData P (atTop : Filter Nat) where
  asymptotic :=
    ScalarObstructionRigidity.singularPowerCutoff.toBoundaryLayerScalarAsymptoticData
      C hd hC

/-- The singular cutoff residue is the expected leading coefficient `C / d`. -/
theorem scalarObstructionIntegralDataOfSingularPowerCutoff_residue
    (P : ReproductionProblem) {d : Nat} (C : Complex) (hd : d ≠ 0)
    (hC : C ≠ 0) :
    (scalarObstructionIntegralDataOfSingularPowerCutoff P C hd hC).boundaryResidue =
      C / (d : Complex) :=
  rfl

end NoFreeParameters
end Drk
