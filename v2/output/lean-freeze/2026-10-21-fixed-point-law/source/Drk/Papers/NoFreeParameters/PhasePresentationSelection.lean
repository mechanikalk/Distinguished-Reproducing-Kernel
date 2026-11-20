import Drk.Papers.NoFreeParameters.PhaseResponseSelection
import Mathlib.Topology.Instances.Matrix

/-!
Connect the complete anchor-aligned packet to the actual allowed presentations.
The transported presentation need only have the calculated direction readout;
neither a complete return matrix nor a transverse derivative is postulated.
Uniqueness of the limit supplies covariance of the actual produced direction.
A nonconstant determinant-phase response then selects complex dimension two.

Admission is intended to mean realization of the selected kernel's symmetry
in the carried geometry, not a freely chosen additional filter. The output
equations below describe what the same realized action actually produces on
those test inputs. Allowed-presentation transport and nonconstant produced
direction are calculations still to establish for a universal application.
The nonzero response of the CH2 constructor is not imported as an arbitrary-n
fact. This module leaves the existing return and recursive paths unchanged.
-/

noncomputable section
namespace Drk.FPL.PhasePresentationSelection

open Matrix Filter Topology Drk.DRK SymmetricCandidateStates PhaseResponseSelection

/-- Under an anchor-fixing unitary, only the packet's determinant phase changes.
Every indexed kernel section is transported; none is removed or replaced. -/
-- Review role: BRIDGE | PhasePresentationSelection.testPacket_anchor_transport
theorem testPacket_anchor_transport (compact : Bool) {n : ℕ} (Index : Type*)
    (δ : ℂ) (a : Fin n) (c : Index → ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hfix : U.mulVec (coordinateAnchor a) = coordinateAnchor a) :
    transport U (testPacket compact n Index δ a c) =
      testPacket compact n Index (U.det * δ) a c := by
  apply Packet.ext
  · funext z w
    exact KernelSectionTransport.kernel_unitary_invariant compact (n + 1) U.conjTranspose
      (by simpa only [conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU) z w
  · rfl
  · exact hfix
  · funext i
    exact axis_section_fixed compact (n + 1) U (coordinateAnchor a) hfix (c i)

section Limits

variable {K S I : Type*} [Zero K] [TopologicalSpace (K × S)]

/-- Two calculated allowed-presentation readouts determine the covariance of
the actual outputs. Only the finite vector readout needs to be continuous;
no separately supplied whole-output covariance is required. -/
-- Review role: BRIDGE | PhasePresentationSelection.readout_transport_of_presentations
theorem readout_transport_of_presentations {n : ℕ}
    (A : Analytic.Presentations S (K × S) I) (l : Filter I) [NeBot l]
    (P : ClosureProposal K S) (hreal : Analytic.Realizes A l P)
    {s t : S} {x y : K × S}
    (hx : P.action s = some x) (hy : P.action t = some y)
    (readout : K × S → Vec n) (hr : Continuous readout)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (p : A.presentation t) (q : A.presentation s)
    (hcalc : ∀ᶠ i in l,
      readout (A.value t p i) = U.mulVec (readout (A.value s q i))) :
    readout y = U.mulVec (readout x) := by
  have ht := (hr.tendsto y).comp (((hreal t y).mp hy) p)
  have hcont : Continuous (fun z : K × S => U.mulVec (readout z)) :=
    continuous_const.matrix_mulVec hr
  have hs := (hcont.tendsto x).comp (((hreal s x).mp hx) q)
  have hs' : Tendsto (fun i => readout (A.value t p i)) l
      (𝓝 (U.mulVec (readout x))) := by
    apply hs.congr'
    filter_upwards [hcalc] with i hi
    exact hi.symm
  exact tendsto_nhds_unique ht hs'

end Limits

section Packets

variable {n : ℕ} {Index I : Type*}
    [TopologicalSpace (Kernel n × Packet n Index)]

/-- Presentation independence supplies phase covariance of the actual anchor
readout. The two presentations belong to their actual source and transported
inputs. Input symmetry alone is not silently substituted for this calculation. -/
-- Review role: BRIDGE | PhasePresentationSelection.actual_direction_phase_covariant
theorem actual_direction_phase_covariant (compact : Bool) (a : Fin n) (c : Index → ℂ)
    (A : Analytic.Presentations (Packet n Index) (Kernel n × Packet n Index) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal (Kernel n) (Packet n Index))
    (hreal : Analytic.Realizes A l P)
    (output : ℂ → Kernel n × Packet n Index)
    (hout : ∀ δ, ‖δ‖ = 1 →
      P.action (testPacket compact n Index δ a c) = some (output δ))
    (hr : Continuous (fun y : Kernel n × Packet n Index => y.2.anchor))
    (hcalc : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ δ : ℂ, ‖δ‖ = 1 →
        ∃ p : A.presentation (testPacket compact n Index (U.det * δ) a c),
        ∃ q : A.presentation (testPacket compact n Index δ a c),
          ∀ᶠ i in l,
            (A.value (testPacket compact n Index (U.det * δ) a c) p i).2.anchor =
              U.mulVec ((A.value (testPacket compact n Index δ a c) q i).2.anchor)) :
    PhaseCovariant a (fun δ => (output δ).2.anchor) := by
  intro U hU hfix δ hδ
  have hphase : ‖U.det * δ‖ = 1 := by
    rw [norm_mul, unitary_det_norm U hU, hδ, one_mul]
  obtain ⟨p, q, hpq⟩ := hcalc U hU hfix δ hδ
  exact readout_transport_of_presentations A l P hreal (hout δ hδ)
    (hout (U.det * δ) hphase) (fun y => y.2.anchor) hr U p q hpq

/-- One unequal pair of actual produced directions suffices. Their transverse
difference and its stabilizer-fixedness are derived, not additional premises.
No derivative, exact CH2 flow formula, quadratic or single-pair generator is
assumed. Nonzero finite phase sensitivity remains a construction calculation. -/
-- Review role: ALTERNATIVE | PhasePresentationSelection.dimension_two_of_phase_presentations
theorem dimension_two_of_phase_presentations (hn : 2 ≤ n)
    (compact : Bool) (a : Fin n) (c : Index → ℂ)
    (A : Analytic.Presentations (Packet n Index) (Kernel n × Packet n Index) I)
    (l : Filter I) [NeBot l]
    (P : ClosureProposal (Kernel n) (Packet n Index))
    (hreal : Analytic.Realizes A l P)
    (output : ℂ → Kernel n × Packet n Index)
    (hout : ∀ δ, ‖δ‖ = 1 →
      P.action (testPacket compact n Index δ a c) = some (output δ))
    (hr : Continuous (fun y : Kernel n × Packet n Index => y.2.anchor))
    (hcalc : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 →
      U.mulVec (coordinateAnchor a) = coordinateAnchor a →
      ∀ δ : ℂ, ‖δ‖ = 1 →
        ∃ p : A.presentation (testPacket compact n Index (U.det * δ) a c),
        ∃ q : A.presentation (testPacket compact n Index δ a c),
          ∀ᶠ i in l,
            (A.value (testPacket compact n Index (U.det * δ) a c) p i).2.anchor =
              U.mulVec ((A.value (testPacket compact n Index δ a c) q i).2.anchor))
    {δ η : ℂ} (hδ : ‖δ‖ = 1) (hη : ‖η‖ = 1)
    (hne : (output η).2.anchor ≠ (output δ).2.anchor) : n = 2 := by
  exact dimension_two_of_nonconstant_phase hn a (fun δ => (output δ).2.anchor)
    (actual_direction_phase_covariant compact a c A l P hreal output hout hr hcalc)
    hδ hη hne

end Packets
end Drk.FPL.PhasePresentationSelection
