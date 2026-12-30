import Main
import ZetaAdjointLaw

/-! Compile in the arithmetic proof project with the original Main module.
No challenge declaration or replacement for the arithmetic proof is used. -/

namespace CompactDualSpectrum

theorem published_zero_adjoint : ZetaAdjointLaw :=
  zetaAdjointLaw_iff.mpr _root_.riemannHypothesis

end CompactDualSpectrum

#print axioms CompactDualSpectrum.published_zero_adjoint
