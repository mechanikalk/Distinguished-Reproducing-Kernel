import Concise.ProjectionCoefficientCore
import Concise.IncidenceCoordinates
import Concise.QuadranceSpread

/-!
The actual signed projection norm is expanded from the constructed vectors,
sesquilinearity, conjugation and nonnull complex field clearing. An accepted
finite coefficient formula supplies the two subsequent polynomial reductions.
This module lies below carried normalization and proof membership: it imports
neither GeometricNormalization nor CarriedCertificate.

Only scalar coefficient reductions are internally certified. Hermitian/module
laws, field clearing and normalization remain semantic proofs in the existing
complex model. The nonnull domains are explicit; projected vectors may be null
or zero. Neither positivity on the noncompact face nor foundational elimination
is asserted.
-/
noncomputable section
namespace Concise.ProjectionCoefficientSemantics
open HermitianCycles

/-- Both products are literal entries of the actual two-by-two Gram matrix. -/
def normProduct (compact : Bool) (x p : Homogeneous) : ℂ :=
  signedHermitian compact x x * signedHermitian compact p p

def pairProduct (compact : Bool) (x p : Homogeneous) : ℂ :=
  signedHermitian compact x p * signedHermitian compact p x

theorem scalar_reductions_of_formula (A B : ℂ)
    (h : CubicCheckerCore.Holds ProjectionCoefficientCore.formula) :
    ((A - B) - B) + B = A - B ∧ (((A - B) - B) + B) + B = A := by
  have hr := ProjectionCoefficientCore.reductions_of_formula
    KernelFromCore.complexInterpretation A B h
  have h1 := IncidenceCoordinates.value_of_balanced A B _ _ hr.1
  have h2 := IncidenceCoordinates.value_of_balanced A B _ _ hr.2
  simpa only [ProjectionCoefficientCore.expanded, ProjectionCoefficientCore.retained,
    ProjectionCoefficientCore.recombined, IncidenceCoordinates.value_add,
    IncidenceCoordinates.value_sub, IncidenceCoordinates.value_x,
    IncidenceCoordinates.value_y] using And.intro h1 h2

/-- The actual four-term expansion before coefficient reduction. This bridge
retains all Hermitian identities and nonnull field clearing as external proofs. -/
theorem projected_norm_expansion (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact p p *
      signedHermitian compact (QuadranceSpread.projected compact x p)
        (QuadranceSpread.projected compact x p) =
      ((normProduct compact x p - pairProduct compact x p) - pairProduct compact x p) +
        pairProduct compact x p := by
  simp only [QuadranceSpread.projected, QuadranceSpread.pairing_sub_left,
    QuadranceSpread.pairing_sub_right, QuadranceSpread.pairing_smul_left,
    QuadranceSpread.pairing_smul_right, star_div₀, QuadranceSpread.diagonal_star,
    ← signedHermitian_swap compact x p]
  unfold normProduct pairProduct
  field_simp [hp]
  ring

theorem discarded_norm_cleared (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) :
    signedHermitian compact p p *
      signedHermitian compact (QuadranceSpread.discarded compact x p)
        (QuadranceSpread.discarded compact x p) = pairProduct compact x p := by
  rw [QuadranceSpread.discarded_eq, signedHermitian_smul, star_div₀,
    QuadranceSpread.diagonal_star, ← signedHermitian_swap compact x p]
  unfold pairProduct
  field_simp [hp]

/-- Coefficient truth reduces the independently derived expansion to the
literal Gram numerator, on the pole's exact nonnull domain. -/
theorem projected_norm_of_formula (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0)
    (h : CubicCheckerCore.Holds ProjectionCoefficientCore.formula) :
    signedHermitian compact (QuadranceSpread.projected compact x p)
      (QuadranceSpread.projected compact x p) =
      QuadranceSpread.gramDet2 compact x p / signedHermitian compact p p := by
  have he := (projected_norm_expansion compact x p hp).trans
    (scalar_reductions_of_formula (normProduct compact x p) (pairProduct compact x p) h).1
  apply (eq_div_iff hp).2
  simpa only [QuadranceSpread.gramDet2, normProduct, pairProduct, mul_comm] using he

theorem norm_decomposition_of_formula (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0)
    (h : CubicCheckerCore.Holds ProjectionCoefficientCore.formula) :
    signedHermitian compact (QuadranceSpread.projected compact x p)
        (QuadranceSpread.projected compact x p) +
      signedHermitian compact (QuadranceSpread.discarded compact x p)
        (QuadranceSpread.discarded compact x p) = signedHermitian compact x x := by
  apply mul_left_cancel₀ hp
  rw [mul_add, projected_norm_expansion compact x p hp, discarded_norm_cleared compact x p hp]
  have he := (scalar_reductions_of_formula (normProduct compact x p) (pairProduct compact x p) h).2
  simpa only [normProduct, mul_comm] using he

/-- The scalar norm sum is normalized only after coefficient truth is supplied. -/
theorem quadrance_add_spread_of_formula (compact : Bool) (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p)
    (h : CubicCheckerCore.Holds ProjectionCoefficientCore.formula) :
    QuadranceSpread.quadrance compact x p + QuadranceSpread.pointLineSpread compact x p = 1 := by
  rw [QuadranceSpread.quadrance, QuadranceSpread.pointLineSpread, ← add_div,
    norm_decomposition_of_formula compact x p hd.2 h, div_self hd.1]

/-- Any accepted core proof gives this scalar consequence; the fixed computed
certificate is supplied separately by the caller. -/
theorem quadrance_add_spread_of_accepted (compact : Bool) (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) (pcode : CubicCheckerCore.Proof)
    (h : CubicCheckerCore.check pcode ProjectionCoefficientCore.formula = true) :
    QuadranceSpread.quadrance compact x p + QuadranceSpread.pointLineSpread compact x p = 1 :=
  quadrance_add_spread_of_formula compact x p hd
    (CubicCheckerCore.check_sound pcode ProjectionCoefficientCore.formula h)

end Concise.ProjectionCoefficientSemantics
