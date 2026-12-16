import Drk.Papers.NoFreeParameters.PhasePresentationSelection
import Drk.Papers.NoFreeParameters.FinitePhaseObstruction

/-!
Finite evaluations of the actual presentation limit.

The same two raw section evaluations detect a change of section shape without
dividing by a section value or renormalizing the maintained kernel. All limits
below belong to the supplied actual action through `Analytic.Realizes`.
The theorems do not choose the presentation values or infer intrinsic generation
from convergence. A nonzero calculated limit and transport of allowed
presentations remain explicit construction obligations.
-/

noncomputable section
namespace Drk.FPL.FinitePhasePresentations

open Filter Topology Drk.DRK

section Limits

variable {K S I X : Type*} [Zero K] [TopologicalSpace (K × S)]

/-- Transport of one continuous scalar readout follows from its calculated
transport on two allowed presentations of the actual inputs. -/
-- Review role: BRIDGE | FinitePhasePresentations.evaluation_transport_of_presentations
theorem evaluation_transport_of_presentations
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s t : S} {x y : K × S}
    (hx : P.action s = some x) (hy : P.action t = some y)
    (source target : K × S → ℂ)
    (hs : Continuous source) (ht : Continuous target) (χ : ℂ)
    (p : A.presentation t) (q : A.presentation s)
    (hcalc : ∀ᶠ i in l, target (A.value t p i) = χ * source (A.value s q i)) :
    target y = χ * source x := by
  have htarget := (ht.tendsto y).comp (((hreal t y).mp hy) p)
  have hsource := (hs.tendsto x).comp (((hreal s x).mp hx) q)
  have hmul : Tendsto (fun i => χ * source (A.value s q i)) l (𝓝 (χ * source x)) :=
    tendsto_const_nhds.mul hsource
  have heq : Tendsto (fun i => target (A.value t p i)) l (𝓝 (χ * source x)) := by
    apply hmul.congr'
    filter_upwards [hcalc] with i hi
    exact hi.symm
  exact tendsto_nhds_unique htarget heq

/-- The finite cross-evaluation of actual outputs is the limit of the same
cross-evaluation of their allowed presentations. No derivative is interchanged
with a limit, and the base-point section values need not be nonzero. -/
-- Review role: BRIDGE | FinitePhasePresentations.cross_evaluation_tendsto
theorem cross_evaluation_tendsto
    (A : Analytic.Presentations S (K × S) I) (l : Filter I)
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s t : S} {x y : K × S}
    (hx : P.action s = some x) (hy : P.action t = some y)
    (sectionReadout : K × S → X → ℂ) (z base : X)
    (hz : Continuous (fun output => sectionReadout output z))
    (hb : Continuous (fun output => sectionReadout output base))
    (p : A.presentation t) (q : A.presentation s) :
    Tendsto (fun i =>
      sectionReadout (A.value t p i) z * sectionReadout (A.value s q i) base -
      sectionReadout (A.value s q i) z * sectionReadout (A.value t p i) base) l
      (𝓝 (sectionReadout y z * sectionReadout x base -
        sectionReadout x z * sectionReadout y base)) := by
  have hxlim := ((hreal s x).mp hx) q
  have hylim := ((hreal t y).mp hy) p
  exact (((hz.tendsto y).comp hylim).mul ((hb.tendsto x).comp hxlim)).sub
    (((hz.tendsto x).comp hxlim).mul ((hb.tendsto y).comp hylim))

/-- An independently calculated limit fixes the raw comparison of the actual
outputs. Its value is not an extra constraint on the datum. -/
-- Review role: BRIDGE | FinitePhasePresentations.cross_evaluation_eq_of_limit
theorem cross_evaluation_eq_of_limit
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s t : S} {x y : K × S}
    (hx : P.action s = some x) (hy : P.action t = some y)
    (sectionReadout : K × S → X → ℂ) (z base : X)
    (hz : Continuous (fun output => sectionReadout output z))
    (hb : Continuous (fun output => sectionReadout output base))
    (p : A.presentation t) (q : A.presentation s) (L : ℂ)
    (hlimit : Tendsto (fun i =>
      sectionReadout (A.value t p i) z * sectionReadout (A.value s q i) base -
      sectionReadout (A.value s q i) z * sectionReadout (A.value t p i) base) l (𝓝 L)) :
    sectionReadout y z * sectionReadout x base -
      sectionReadout x z * sectionReadout y base = L :=
  tendsto_nhds_unique
    (cross_evaluation_tendsto A l P hreal hx hy sectionReadout z base hz hb p q) hlimit

/-- Common scalar phase at every presentation stage cannot acquire a shape
response in the limit. The multiplier may depend on the stage; it is neither
assumed constant along the sequence nor removed from the actual output. -/
-- Review role: BRIDGE | FinitePhasePresentations.scalar_presentations_cross_evaluation_zero
theorem scalar_presentations_cross_evaluation_zero
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s t : S} {x y : K × S}
    (hx : P.action s = some x) (hy : P.action t = some y)
    (sectionReadout : K × S → X → ℂ) (z base : X)
    (hz : Continuous (fun output => sectionReadout output z))
    (hb : Continuous (fun output => sectionReadout output base))
    (p : A.presentation t) (q : A.presentation s)
    (hscalar : ∀ᶠ i in l, ∃ χ : ℂ,
      sectionReadout (A.value t p i) z = χ * sectionReadout (A.value s q i) z ∧
      sectionReadout (A.value t p i) base = χ * sectionReadout (A.value s q i) base) :
    sectionReadout y z * sectionReadout x base -
      sectionReadout x z * sectionReadout y base = 0 := by
  apply cross_evaluation_eq_of_limit A l P hreal hx hy sectionReadout z base hz hb p q 0
  apply tendsto_const_nhds.congr'
  filter_upwards [hscalar] with i hi
  obtain ⟨χ, hχz, hχb⟩ := hi
  rw [hχz, hχb]
  ring

end Limits

section Packets

open Matrix SymmetricCandidateStates PhaseResponseSelection FinitePhaseObstruction

variable {n : ℕ} {Index I : Type*}
    [TopologicalSpace (Kernel n × Packet n Index)]

/-- Full section covariance of the actual output follows from a calculated
transport of allowed presentations of the complete axis packets. The common
line character is retained. Its independence from the evaluation point is
part of the transport calculation, not inferred from kernel invariance. -/
-- Review role: BRIDGE | FinitePhasePresentations.actual_section_phase_covariant
theorem actual_section_phase_covariant
    (compact : Bool) (a : Fin n) (c : Index → ℂ) (index : Index)
    (A : Analytic.Presentations (Packet n Index) (Kernel n × Packet n Index) I)
    (l : Filter I) [NeBot l] (P : ClosureProposal (Kernel n) (Packet n Index))
    (hreal : Analytic.Realizes A l P) (output : ℂ → Kernel n × Packet n Index)
    (hout : ∀ δ, ‖δ‖ = 1 →
      P.action (testPacket compact n Index δ a c) = some (output δ))
    (heval : ∀ z, Continuous (fun y : Kernel n × Packet n Index => y.2.content index z))
    (hcalc : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ δ : ℂ, ‖δ‖ = 1 → ∃ χ : ℂ,
        ∃ p : A.presentation (testPacket compact n Index (U.det * δ) a c),
        ∃ q : A.presentation (testPacket compact n Index δ a c), ∀ᶠ i in l, ∀ z,
          (A.value (testPacket compact n Index (U.det * δ) a c) p i).2.content index z =
            χ * (A.value (testPacket compact n Index δ a c) q i).2.content index
              (U.conjTranspose.mulVec z)) :
    WeightedPhaseCovariant a (fun δ => (output δ).2.content index) := by
  intro U hU hfix δ hδ
  have hphase : ‖U.det * δ‖ = 1 := by
    rw [norm_mul, unitary_det_norm U hU, hδ, one_mul]
  obtain ⟨χ, p, q, hχ⟩ := hcalc U hU hfix δ hδ
  refine ⟨χ, fun z => ?_⟩
  apply evaluation_transport_of_presentations A l P hreal (hout δ hδ)
    (hout (U.det * δ) hphase)
    (fun y => y.2.content index (U.conjTranspose.mulVec z))
    (fun y => y.2.content index z)
    (heval (U.conjTranspose.mulVec z)) (heval z) χ p q
  filter_upwards [hχ] with i hi
  exact hi z

/-- The finite obstruction applies directly to the actual section readout.
No anchor-output equality or coherent-section output representation is needed.
The nonzero witness is a calculation still required of the same realization. -/
-- Review role: ALTERNATIVE | FinitePhasePresentations.dimension_two_of_presentation_witness
theorem dimension_two_of_presentation_witness
    (compact : Bool) (a b : Fin n) (hba : b ≠ a) (c : Index → ℂ) (index : Index)
    (A : Analytic.Presentations (Packet n Index) (Kernel n × Packet n Index) I)
    (l : Filter I) [NeBot l] (P : ClosureProposal (Kernel n) (Packet n Index))
    (hreal : Analytic.Realizes A l P) (output : ℂ → Kernel n × Packet n Index)
    (hout : ∀ δ, ‖δ‖ = 1 →
      P.action (testPacket compact n Index δ a c) = some (output δ))
    (heval : ∀ z, Continuous (fun y : Kernel n × Packet n Index => y.2.content index z))
    (hcalc : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ δ : ℂ, ‖δ‖ = 1 → ∃ χ : ℂ,
        ∃ p : A.presentation (testPacket compact n Index (U.det * δ) a c),
        ∃ q : A.presentation (testPacket compact n Index δ a c), ∀ᶠ i in l, ∀ z,
          (A.value (testPacket compact n Index (U.det * δ) a c) p i).2.content index z =
            χ * (A.value (testPacket compact n Index δ a c) q i).2.content index
              (U.conjTranspose.mulVec z))
    {η δ : ℂ} (hη : ‖η‖ = 1) (hδ : ‖δ‖ = 1) (r : ℂ)
    (hne : phaseWitness (fun θ => (output θ).2.content index) η δ
      (r • coordinateAnchor b) ≠ 0) : n = 2 := by
  exact dimension_two_of_phaseWitness a b hba _
    (actual_section_phase_covariant compact a c index A l P hreal output hout heval hcalc)
    hη hδ r hne

/-- A nonzero computed limit of the raw two-point presentation comparison
supplies the witness in the dimension endpoint. This leaves no separate
assumption about the actual output's direction or derivative. -/
-- Review role: ALTERNATIVE | FinitePhasePresentations.dimension_two_of_presentation_limit
theorem dimension_two_of_presentation_limit
    (compact : Bool) (a b : Fin n) (hba : b ≠ a) (c : Index → ℂ) (index : Index)
    (A : Analytic.Presentations (Packet n Index) (Kernel n × Packet n Index) I)
    (l : Filter I) [NeBot l] (P : ClosureProposal (Kernel n) (Packet n Index))
    (hreal : Analytic.Realizes A l P) (output : ℂ → Kernel n × Packet n Index)
    (hout : ∀ δ, ‖δ‖ = 1 →
      P.action (testPacket compact n Index δ a c) = some (output δ))
    (heval : ∀ z, Continuous (fun y : Kernel n × Packet n Index => y.2.content index z))
    (hcalc : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ δ : ℂ, ‖δ‖ = 1 → ∃ χ : ℂ,
        ∃ p : A.presentation (testPacket compact n Index (U.det * δ) a c),
        ∃ q : A.presentation (testPacket compact n Index δ a c), ∀ᶠ i in l, ∀ z,
          (A.value (testPacket compact n Index (U.det * δ) a c) p i).2.content index z =
            χ * (A.value (testPacket compact n Index δ a c) q i).2.content index
              (U.conjTranspose.mulVec z))
    {η δ : ℂ} (hη : ‖η‖ = 1) (hδ : ‖δ‖ = 1) (r L : ℂ) (hL : L ≠ 0)
    (p : A.presentation (testPacket compact n Index η a c))
    (q : A.presentation (testPacket compact n Index δ a c))
    (hlimit : Tendsto (fun i =>
      (A.value (testPacket compact n Index η a c) p i).2.content index
          (r • coordinateAnchor b) *
        (A.value (testPacket compact n Index δ a c) q i).2.content index 0 -
      (A.value (testPacket compact n Index δ a c) q i).2.content index
          (r • coordinateAnchor b) *
        (A.value (testPacket compact n Index η a c) p i).2.content index 0) l (𝓝 L)) :
    n = 2 := by
  apply dimension_two_of_presentation_witness compact a b hba c index A l P hreal
    output hout heval hcalc hη hδ r
  have heq := cross_evaluation_eq_of_limit A l P hreal (hout δ hδ) (hout η hη)
    (fun y z => y.2.content index z) (r • coordinateAnchor b) 0
    (heval _) (heval _) p q L hlimit
  change (output η).2.content index (r • coordinateAnchor b) * (output δ).2.content index 0 -
    (output δ).2.content index (r • coordinateAnchor b) * (output η).2.content index 0 ≠ 0
  exact heq ▸ hL

end Packets
end Drk.FPL.FinitePhasePresentations
