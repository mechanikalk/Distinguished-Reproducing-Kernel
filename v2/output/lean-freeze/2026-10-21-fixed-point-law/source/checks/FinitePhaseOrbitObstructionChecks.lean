import Drk.Papers.NoFreeParameters.FinitePhaseOrbitObstruction
import Drk.Papers.NoFreeParameters.QuaternionicProducedPhaseConnection

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Drk.FPL Filter Topology
open GlobalReturnSuccessor IntrinsicPhaseSuccessor ActualSuccessorCovariance
open ActualPhaseCharacter QuaternionicPhaseEmbedding ProducedPhaseCharacter
open ProducedPhaseFiberTransport ActualBoundaryMarker FinitePhaseOrbitObstruction

-- The quarter obstruction compares only four observed scalars, not a
-- character of an ambient group or determinant of an RKHS operator.
example (a c d : ℂ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hrev : c = Complex.I * d) (hratio : d * a = c * (Complex.I * a)) : False :=
  no_quarter_square a (Complex.I * a) c d ha hc rfl hrev hratio

-- The actual construction supplies the local ratio comparison at a packet
-- and its quarter-phase advance for ANY full unitary input transport U.
example (U : TransportGroup) {compact : Bool} {Index : Type*}
    {s : State compact Index} (hs : GluedAdmitted compact Index s) :
    decodedPhase (transportState compact Index U
      (transportState compact Index (axisEmbedding iCircle) s)) * decodedPhase s =
    decodedPhase (transportState compact Index U s) *
      decodedPhase (transportState compact Index (axisEmbedding iCircle) s) := by
  exact actual_readout_ratio U hs
    (transportState_admitted compact Index _ (axisEmbedding iCircle).property.1 hs)

-- The finite presentations already evaluate the ratio; its limit need not
-- be differentiated, and the four presentations may be chosen independently.
example (U : TransportGroup) {compact : Bool} {Index : Type*}
    {s t : State compact Index}
    (hs : GluedAdmitted compact Index s) (ht : GluedAdmitted compact Index t)
    (p : ℕ → GeneratedSectionPresentations.Presentation (enrich s))
    (q : ℕ → GeneratedSectionPresentations.Presentation (enrich t))
    (pU : ℕ → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U s)))
    (qU : ℕ → GeneratedSectionPresentations.Presentation
      (enrich (transportState compact Index U t))) :
    ∀ᶠ k in atTop,
      finitePhase (transportState compact Index U t) (qU k) * finitePhase s (p k) =
      finitePhase (transportState compact Index U s) (pU k) * finitePhase t (q k) :=
  Eventually.of_forall (fun k => finite_readout_ratio U hs ht (p k) (q k) (pU k) (qU k))

-- A genuinely varying approximation need satisfy only the four-scalar
-- product identity at every sufficiently late stage.
example (a b c d : ℕ → ℂ) (a₀ b₀ c₀ d₀ : ℂ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hd : Tendsto d atTop (𝓝 d₀))
    (hstage : ∀ᶠ k in atTop, d k * a k = c k * b k)
    (ha₀ : a₀ ≠ 0) (hc₀ : c₀ ≠ 0)
    (hi : b₀ = Complex.I * a₀) (hj : c₀ = Complex.I * d₀) : False :=
  no_quarter_square_of_scalar_limits atTop a b c d a₀ b₀ c₀ d₀
    ha hb hc hd hstage ha₀ hc₀ hi hj

#print axioms no_quarter_square
#print axioms no_inverting_orbit_of_ratio
#print axioms actual_readout_ratio
#print axioms finite_readout_ratio
#print axioms ratio_of_scalar_limits
#print axioms no_quarter_square_of_scalar_limits
