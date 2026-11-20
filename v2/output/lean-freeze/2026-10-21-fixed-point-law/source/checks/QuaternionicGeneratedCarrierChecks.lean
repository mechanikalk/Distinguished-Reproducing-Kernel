import Drk.Papers.NoFreeParameters.QuaternionicGeneratedCarrier

set_option backward.isDefEq.respectTransparency false
open Drk.FPL.QuaternionicGeneratedCarrier Drk.FPL

example (L : Submodule ℝ (Quaternion ℝ)) {d : Quaternion ℝ} (hd : d ≠ 0)
    (hmem : d ∈ L)
    (hi : ∀ x ∈ L, QuaternionicGeneratorContraction.iUnit * x ∈ L)
    (hj : ∀ x ∈ L, QuaternionicGeneratorContraction.jUnit * x ∈ L) : L = ⊤ :=
  eq_top_of_i_j_stable L hd hmem hi hj

example {d : Quaternion ℝ} (hd : d ≠ 0) : orbitSpan d = ⊤ :=
  orbitSpan_eq_top hd

example {compact : Bool} {Index : Type*}
    {s : GlobalReturnSuccessor.State compact Index}
    (hs : IntrinsicPhaseSuccessor.GluedAdmitted compact Index s) :
    orbitSpan (QuaternionicPhaseEmbedding.complexScalar
      (ProducedPhaseCharacter.decodedPhase s)) = ⊤ := actual_phase_orbitSpan_eq_top hs

#print axioms eq_top_of_i_j_stable
#print axioms mem_orbitSpan
#print axioms orbitSpan_stable
#print axioms orbitSpan_le
#print axioms orbitSpan_eq_top
#print axioms actual_phase_orbitSpan_eq_top
#print axioms actual_marker_orbitSpan_eq_top
