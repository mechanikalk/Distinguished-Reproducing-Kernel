import Drk.Papers.NoFreeParameters.CanonicalKernelPairMetric

/-! The fiber metric distinguishes these genuine root images on BOTH signed
branches already at degree one. Degree zero has no defect. The local two-coordinate slice
fits in just ONE quaternionic coordinate; it does not assert an ambient
complex dimension or identify the candidate's own kernel. -/

noncomputable section
open Drk.FPL Drk.FPL.CanonicalKernelPairMetric Drk.FPL.KernelJetCarrier

example : kernelAngle (kernel true 1) inputProbe realProbe = 17 / 25 ∧
    kernelAngle (kernel true 1) rootProbe realProbe = 16 / 25 := by
  simpa using compact_pair 1

example : kernelAngle (kernel false 1) inputProbe realProbe = 9 / 17 ∧
    kernelAngle (kernel false 1) rootProbe realProbe = 9 / 16 := by
  simpa using noncompact_pair 1

-- The construction's cubic compact kernel has a nonzero real metric defect.
example : kernelAngle (kernel true 3) inputProbe realProbe -
    kernelAngle (kernel true 3) rootProbe realProbe = 817 / 15625 := by
  rw [(compact_pair 3).1, (compact_pair 3).2]
  norm_num

example (compact : Bool) :
    kernelAngle (kernel compact 0) inputProbe realProbe =
      kernelAngle (kernel compact 0) rootProbe realProbe := by
  cases compact
  · rw [(noncompact_pair 0).1, (noncompact_pair 0).2]
    norm_num
  · rw [(compact_pair 0).1, (compact_pair 0).2]
    norm_num

example : QuaternionicInverterSquare.inverterRoot 1
    (QuaternionicInverterSquare.slice (0 : Fin 1) inputProbe) =
      QuaternionicInverterSquare.slice (0 : Fin 1) rootProbe :=
  (quaternionic_probe_transport (0 : Fin 1)).1

example : OctonionicInverterSquare.inverterRoot
    (OctonionicCompactPhaseAudit.slice realProbe) =
      OctonionicCompactPhaseAudit.slice realProbe :=
  octonionic_probe_transport.2

-- The full quaternionic pairing gives the SAME norm at these two pairs.
-- In contrast, the complex chart pairing in `compact_pair` has unequal
-- normalized readings. The real slice metric does not identify those
-- different pairings. This local calculation is not a complete DRK model.
example :
    Quaternion.normSq (1 + QuaternionicInverterSquare.scalarSlice inputProbe *
      star (QuaternionicInverterSquare.scalarSlice realProbe)) = (17 / 16 : ℝ) ∧
    Quaternion.normSq (1 + QuaternionicInverterSquare.scalarSlice rootProbe *
      star (QuaternionicInverterSquare.scalarSlice realProbe)) = (17 / 16 : ℝ) := by
  norm_num [QuaternionicInverterSquare.scalarSlice, inputProbe, realProbe, rootProbe,
    Quaternion.normSq_def', Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one, Complex.div_re, Complex.div_im]

#print axioms compact_pair
#print axioms noncompact_pair
#print axioms pair_ne
#print axioms quaternionic_probe_transport
#print axioms octonionic_probe_transport
