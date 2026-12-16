import Concise.ProjectionCoefficientCoreDraft
import Concise.IncidenceCoordinates
import Concise.GeometricNormalization
import Concise.CarriedCertificate

/-!
A coefficient certificate is semantically used in the actual signed projection.
The geometric norm expansion is separately proved from the actual projected and
discarded vectors, sesquilinearity, conjugation and nonnull complex field clearing.
Only its two finite polynomial reductions are internally certified. This does
not internalize the Hermitian/module laws, nonnull hypotheses, scalar-field
normalization, or the incidence-division semantic bridge.
The stored closed formula is interpreted at A=hxx*hpp and B=hxp*hpx. The vectors
are external semantic parameters; they are not claimed to be encoded registers.
-/
noncomputable section
namespace Concise.ProjectionCoefficientBridgeDraft

open HermitianCycles
open Drk.Logicality Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open SolutionMembership

/-- Both products are literal entries of the actual two-by-two Gram matrix. -/
def normProduct (compact : Bool) (x p : Homogeneous) : ℂ :=
  signedHermitian compact x x * signedHermitian compact p p

def pairProduct (compact : Bool) (x p : Homogeneous) : ℂ :=
  signedHermitian compact x p * signedHermitian compact p x

def formula : NFormula := CubicCheckerBridge.sentence ProjectionCoefficientCoreDraft.formula
def code : Nat := ProductSolution.code ProjectionCoefficientCoreDraft.certificate

theorem code_accepted : checkTraceProofCode code (encodeNFormula formula) = true :=
  ProductSolution.code_accepted _ _ ProjectionCoefficientCoreDraft.accepted

theorem formula_of_accepted (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    CubicCheckerCore.Holds ProjectionCoefficientCoreDraft.formula :=
  (CubicCheckerBridge.sentence_meaning (fun _ => 0) _).1
    (checkTraceProofCode_sound_number q formula hq (fun _ => 0))

theorem scalar_reductions_of_formula (A B : ℂ)
    (h : CubicCheckerCore.Holds ProjectionCoefficientCoreDraft.formula) :
    ((A - B) - B) + B = A - B ∧ (((A - B) - B) + B) + B = A := by
  have hr := ProjectionCoefficientCoreDraft.reductions_of_formula
    KernelFromCore.complexInterpretation A B h
  have h1 := IncidenceCoordinates.value_of_balanced A B _ _ hr.1
  have h2 := IncidenceCoordinates.value_of_balanced A B _ _ hr.2
  simpa only [ProjectionCoefficientCoreDraft.expanded, ProjectionCoefficientCoreDraft.retained,
    ProjectionCoefficientCoreDraft.recombined, IncidenceCoordinates.value_add,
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
    (h : CubicCheckerCore.Holds ProjectionCoefficientCoreDraft.formula) :
    signedHermitian compact (QuadranceSpread.projected compact x p)
      (QuadranceSpread.projected compact x p) =
      QuadranceSpread.gramDet2 compact x p / signedHermitian compact p p := by
  have he := (projected_norm_expansion compact x p hp).trans
    (scalar_reductions_of_formula (normProduct compact x p) (pairProduct compact x p) h).1
  apply (eq_div_iff hp).2
  simpa only [QuadranceSpread.gramDet2, normProduct, pairProduct, mul_comm] using he

theorem norm_decomposition_of_formula (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0)
    (h : CubicCheckerCore.Holds ProjectionCoefficientCoreDraft.formula) :
    signedHermitian compact (QuadranceSpread.projected compact x p)
        (QuadranceSpread.projected compact x p) +
      signedHermitian compact (QuadranceSpread.discarded compact x p)
        (QuadranceSpread.discarded compact x p) = signedHermitian compact x x := by
  apply mul_left_cancel₀ hp
  rw [mul_add, projected_norm_expansion compact x p hp, discarded_norm_cleared compact x p hp]
  have he := (scalar_reductions_of_formula (normProduct compact x p) (pairProduct compact x p) h).2
  simpa only [normProduct, mul_comm] using he

/-- Normalization is a field step after the accepted finite reduction, not an
internal certificate of division or of the complete geometric identity. -/
theorem quadrance_add_spread_of_accepted (compact : Bool) (x p : Homogeneous)
    (hd : QuadranceSpread.PairDomain compact x p) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    QuadranceSpread.quadrance compact x p + QuadranceSpread.pointLineSpread compact x p = 1 := by
  rw [QuadranceSpread.quadrance, QuadranceSpread.pointLineSpread, ← add_div,
    norm_decomposition_of_formula compact x p hd.2 (formula_of_accepted q hq), div_self hd.1]

theorem projected_norm_of_accepted (compact : Bool) (x p : Homogeneous)
    (hp : signedHermitian compact p p ≠ 0) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    signedHermitian compact (QuadranceSpread.projected compact x p)
      (QuadranceSpread.projected compact x p) =
      QuadranceSpread.gramDet2 compact x p / signedHermitian compact p p :=
  projected_norm_of_formula compact x p hp (formula_of_accepted q hq)

variable {compact : Bool} {Index : Type*}

/-- The same reduction controls actual carried incidence-normalized numbers. -/
theorem carried_quadrance_add_spread_of_accepted
    (s : Drk.FPL.GlobalReturnSuccessor.State compact Index)
    (hs : Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) (q : Nat)
    (hq : checkTraceProofCode q (encodeNFormula formula) = true) :
    CarriedInterpretation.add s hs (GeometricNormalization.quadrance s hs x p hd)
      (GeometricNormalization.pointLineSpread s hs x p hd) = CarriedInterpretation.one s hs := by
  apply CarriedInterpretation.readout_injective s hs
  rw [CarriedInterpretation.readout_add, GeometricNormalization.readout_quadrance,
    GeometricNormalization.readout_pointLineSpread, CarriedInterpretation.readout_one]
  exact quadrance_add_spread_of_accepted compact x p hd q hq

variable {source : (datum compact).State} {ρ : Nat → Nat} {q : Nat}

/-- The actual member supplies its own admitted frame. The geometric vectors
remain explicit semantic arguments, not encoded data in this closed sentence. -/
theorem projection_of_member (h : ProofMember source ρ q formula)
    (x p : Homogeneous) (hd : QuadranceSpread.PairDomain compact x p) :
    signedHermitian compact (QuadranceSpread.projected compact x p)
        (QuadranceSpread.projected compact x p) =
      QuadranceSpread.gramDet2 compact x p / signedHermitian compact p p ∧
    CarriedInterpretation.add (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h)
      (GeometricNormalization.quadrance (CarriedCertificate.packetState h)
        (CarriedCertificate.packet_admitted h) x p hd)
      (GeometricNormalization.pointLineSpread (CarriedCertificate.packetState h)
        (CarriedCertificate.packet_admitted h) x p hd) =
      CarriedInterpretation.one (CarriedCertificate.packetState h) (CarriedCertificate.packet_admitted h) :=
  ⟨projected_norm_of_accepted compact x p hd.2 q h.1,
    carried_quadrance_add_spread_of_accepted _ _ x p hd q h.1⟩

theorem solution_member (compact : Bool) (ρ : Nat → Nat) :
    ∃ source : (datum compact).State, ProofMember source ρ code formula := by
  obtain ⟨source, hs⟩ := (datum compact).nonempty
  exact ⟨source, (proofMember_iff _ _ _ _).2 ⟨hs, code_accepted⟩⟩

end Concise.ProjectionCoefficientBridgeDraft
