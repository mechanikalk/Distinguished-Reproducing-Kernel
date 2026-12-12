import Init
import Concise.ProductCertificateCore

/-!
A finite checked factor reordering used in every outer-product matrix entry.
Only multiplicity equalities are encoded: [a,b,c,d] and [b,c,a,d].
No matrix, complex value, geometry, or desired multiplication law is an input.
-/

set_option genInjectivity false
namespace Concise.ProjectorCertificateCoreDraft

def inputFactors : ProductCertificateCore.Word := [0, 1, 2, 3]
def outputFactors : ProductCertificateCore.Word := [1, 2, 0, 3]
def formula : CubicCheckerCore.Formula :=
  ProductCertificateCore.formulaFor inputFactors outputFactors
def certificate : CubicCheckerCore.Proof :=
  ProductCertificateCore.certificateFor inputFactors outputFactors

theorem certificate_infers : CubicCheckerCore.infer certificate = some formula :=
  ProductCertificateCore.certificateFor_infers_of_checked inputFactors outputFactors (by decide)

theorem accepted : CubicCheckerCore.check certificate formula = true :=
  CubicCheckerCore.check_of_infer _ _ certificate_infers

/-- Corrupting the last factor loses variable3 and duplicates variable0. -/
theorem corrupted_rejected :
    CubicCheckerCore.check
      (ProductCertificateCore.certificateFor inputFactors [1, 2, 0, 0])
      (ProductCertificateCore.formulaFor inputFactors [1, 2, 0, 0]) = false := by
  decide

/-- A supplied formula's truth, not a supplied product law, yields permutation. -/
theorem permutation_of_truth (h : CubicCheckerCore.Holds formula) :
    inputFactors.Perm outputFactors :=
  ProductCertificateCore.permutation_of_formula inputFactors outputFactors h

end Concise.ProjectorCertificateCoreDraft
