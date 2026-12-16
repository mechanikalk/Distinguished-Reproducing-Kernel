namespace Concise.Front.Lifted

theorem sep : separatesConstants := separateExt @propext

theorem nonzeroPoint : oldType% Concise.ProjectiveArithmetic.numberPoint_ne_zero :=
  fun _ h => sep (congrFun h 0)

theorem nonzeroMoment : oldType% Concise.AffineStabilizerMoment.affineLift_nonzero :=
  fun _ h => sep (congrFun h 0)

theorem nonzeroMetric : oldType% Concise.SignedMetricReadout.affineLift_nonzero :=
  fun _ h => sep (congrFun h 0)

theorem nonzeroChart : oldType% Concise.ProjectiveInterpretation.ofComplex._proof_1 :=
  chartBoundary.mpr sep

theorem signBoundary :
    (oldType% Concise.AffineStabilizerMoment.sign_ne_zero) ↔ separatesConstants := by
  constructor
  · exact fun h => h true
  intro h compact
  cases compact
  · intro e
    apply h
    change -(1:Complex) = 0 at e
    have x : (0:Complex)-1=0 := (plusLeft (-(1:Complex))).trans e
    have t : (0:Complex)-1+1=0 := reduce 0 1
    rw [x,plusLeft] at t
    exact t
  · exact h

theorem sign : oldType% Concise.AffineStabilizerMoment.sign_ne_zero :=
  signBoundary.mpr sep

end Concise.Front.Lifted
