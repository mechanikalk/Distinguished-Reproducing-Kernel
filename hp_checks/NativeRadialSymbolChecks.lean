import HilbertPolya.NativeRadialSymbol

open HilbertPolya.NativeRadialSymbol HilbertPolya.ResponseJet

example : PowerSeries.coeff 0 (bandCasimir (radialJet 0)) = (6 : ℂ) :=
  radialCasimir_vacuum.2

example : leftEnergyPolynomial (degreeProjection 0) = 0 :=
  same_carrier_vacuum_mismatch.1

#print axioms projection_twoPoint
#print axioms projection_zero_eq_origin_energy
#print axioms projection_symbol
#print axioms radial_eigen_intertwining
#print axioms radial_eigen_weighted_gram
#print axioms radial_eigenvectors_det_ne_zero
#print axioms compactRate_square
#print axioms compactRate_intertwining
#print axioms compactRate_weighted_adjoint
#print axioms compact_band_half_shift
#print axioms radialCasimir_matrix
#print axioms radialCasimir_vacuum
#print axioms centralCoefficients_native_energy
#print axioms centralEnergy_projection
#print axioms same_carrier_vacuum_mismatch
#print axioms fullPacket_specification
#print axioms quarterLabel_actual
#print axioms projection_symbol_history
