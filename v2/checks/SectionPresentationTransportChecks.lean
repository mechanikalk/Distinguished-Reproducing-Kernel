import Drk.Papers.NoFreeParameters.SectionPresentationTransport

noncomputable section
open Matrix Drk.FPL.SectionPresentationTransport Drk.FPL.KernelJetCarrier
open Drk.FPL.KernelSectionTransport Drk.FPL.SymmetricCandidateStates

#print axioms expansion_nonempty_iff
#print axioms presentation_nonempty_iff
#print axioms transported_expansion
#print axioms testPacket_presentable
#print axioms pullback_mul
#print axioms pullback_adjoint_inverse
#print axioms transport_coefficients_inverse
#print axioms expansionEquiv
#print axioms presentationEquiv
#print axioms transportPresentation_bijective
#print axioms evaluate_eq_pullback
#print axioms evaluate_covariant
#print axioms presentation_evaluation_covariant

-- The whole existing packet has allowed presentations in every dimension,
-- for both kernels, arbitrary index sets, and all its retained coefficients.
example (compact : Bool) {n : ℕ} (Index : Type*) (δ : ℂ)
    (a : Fin n) (c : Index → ℂ) :
    Nonempty (Presentation compact (n + 1) (testPacket compact n Index δ a c)) :=
  testPacket_presentable compact Index δ a c

-- Inverse transport restores the actual coefficient packet, not just its
-- evaluated function; no uniqueness of expansions has been assumed.
example (compact : Bool) (p : ℕ) {n : ℕ}
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (f : Section n) (e : Expansion compact p f) :
    (expansionEquiv compact p U hU f).symm
      (transportExpansion compact p U f e) = e :=
  (expansionEquiv compact p U hU f).symm_apply_apply e

-- All indexed evaluations intertwine once the same represented F and G
-- satisfy the calculated matrix intertwining relation.
example (compact : Bool) (p : ℕ) {n : ℕ} {Index : Type*}
    (F G U : Matrix (Fin n) (Fin n) ℂ) (hconj : G * U = U * F)
    (s : Packet n Index) (e : Presentation compact p s) (i : Index) :
    evaluate compact p G ((transport U s).content i)
        (transportPresentation compact p U s e i) =
      pullback U (evaluate compact p F (s.content i) (e i)) :=
  presentation_evaluation_covariant compact p F G U hconj s e
    (transportPresentation compact p U s e) i
