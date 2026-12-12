import Init
import Concise.IncidenceCertificateCore

/-!
Finite coefficients of the literal denominator-cleared projection norm.
The formal inputs A and B will later be hxx*hpp and hxp*hpx. The four terms
A-B-B+B come from expanding h(x-cp,x-cp), after independently justified
Hermitian and nonnull field clearing. This core certifies only their two
polynomial reductions; it does not supply that geometric expansion, nonnullness,
conjugation, division, or elimination of Nat/Lean foundations.
-/
namespace Concise.ProjectionCoefficientCoreDraft
open IncidenceCertificateCore

def expanded := sAdd (sSub (sSub sX sY) sY) sY
def retained := sSub sX sY
def recombined := sAdd expanded sY

def retainedFormula := coordinateFormula expanded retained
def decompositionFormula := coordinateFormula recombined sX
def formula : CubicCheckerCore.Formula := .conj retainedFormula decompositionFormula

def certificate : CubicCheckerCore.Proof :=
  .conj (coordinateCertificate expanded retained) (coordinateCertificate recombined sX)

theorem accepted : CubicCheckerCore.check certificate formula = true := by decide

/-- An incorrect leftover discarded term is rejected by the same computation. -/
theorem corrupted_rejected :
    CubicCheckerCore.check (coordinateCertificate recombined (sAdd sX sY))
      (coordinateFormula recombined (sAdd sX sY)) = false := by decide

/-- Generic semiring semantics assert balanced sums, not subtraction in the
semiring or the geometric correctness of the supplied formal coefficients. -/
theorem reductions_of_formula {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (A B : α) (h : CubicCheckerCore.Holds formula) :
    Balanced I A B expanded retained ∧ Balanced I A B recombined sX :=
  ⟨coordinate_of_truth I A B _ _ h.1, coordinate_of_truth I A B _ _ h.2⟩

theorem reductions_of_accepted {α : Type u} (I : PolynomialSemanticsCore.Interpretation α)
    (A B : α) (p : CubicCheckerCore.Proof) (h : CubicCheckerCore.check p formula = true) :
    Balanced I A B expanded retained ∧ Balanced I A B recombined sX :=
  reductions_of_formula I A B (CubicCheckerCore.check_sound p formula h)

end Concise.ProjectionCoefficientCoreDraft
