import Concise.CubicCertificate
import Concise.KernelFromCore

/-! The internal coefficient proof entails the signed geometric kernel formula.

This route uses soundness of the actual accepted certificate, reconstructs a
polynomial permutation from its coefficient equalities, and interprets that
permutation in the constructed complex algebra. It does not use the independent
`CompactCubicCore.multiplication_normalizes` proof or the old complex expansion
theorem to supply the conclusion. The coefficient arithmetic is internal;
its sound interpretation in complex geometry remains a Lean theorem with its
own audited foundational dependencies. Existence of the surrounding reproductive
model still uses its independently proved geometric construction; the proof-route
audit applies to the algebraic certificate-to-kernel entailments.
-/

noncomputable section
namespace Concise.CubicSolution

open CompactCubicCore PolynomialSemanticsCore KernelFromCore
open Drk.Logicality.NativeEquations Drk.Logicality.NativeArithmetic
open Drk.FPL.KernelJetCarrier
open SolutionMembership

theorem multiplicity_eq_count (e : Exponent) (p : Polynomial) :
    multiplicity e p = p.count e := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    by_cases h : a = e
    · simp [CompactCubicCore.multiplicity, h, ih, Nat.add_comm]
    · simp [CompactCubicCore.multiplicity, h, ih]

/-- Any accepted code for the exact stored formula supplies all coefficients.
No polynomial equality is supplied as a premise. -/
theorem permutation_of_accepted (q : Nat)
    (h : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    expanded.Perm (inflate table) := by
  have hc := (CubicCertificate.formula_meaning_all (fun _ => 0)).1
    (ConstructiveCertifiedSoundness.legacy_checked_sound q CubicCertificate.formula h (fun _ => 0))
  apply List.perm_iff_count.mpr
  intro e
  exact (multiplicity_eq_count e expanded).symm.trans
    ((hc e).trans (multiplicity_eq_count e (inflate table)))

/-- Sound geometric interpretation of the internally certified coefficient
claim, for every explicit algebraic interpretation. -/
theorem identity_of_accepted {α : Type u} (I : Interpretation α) (x y : α) (q : Nat)
    (h : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    power I (I.add (I.add I.one x) y) 3 = evaluateTable I x y table :=
  (evaluate_expanded I x y).symm.trans
    ((evaluate_perm I x y (permutation_of_accepted q h)).trans (evaluate_inflate I x y table))

theorem complex_identity_of_accepted (x y : ℂ) (q : Nat)
    (h : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    (1 + x + y) ^ 3 = tableValue x y :=
  (complex_power (1 + x + y) 3).symm.trans
    (identity_of_accepted complexInterpretation x y q h)

theorem compact_kernel_of_accepted (z w : Fin 2 → ℂ) (q : Nat)
    (h : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    kernel true 3 z w = tableValue (z 0 * star (w 0)) (z 1 * star (w 1)) := by
  simpa [kernel, overlap, Fin.sum_univ_two, ← _root_.add_assoc] using
    complex_identity_of_accepted (z 0 * star (w 0)) (z 1 * star (w 1)) q h

theorem noncompact_kernel_of_accepted (z w : Fin 2 → ℂ) (q : Nat)
    (h : checkTraceProofCode q (encodeNFormula CubicCertificate.formula) = true) :
    kernel false 3 z w =
      (tableValue (-(z 0 * star (w 0))) (-(z 1 * star (w 1))))⁻¹ := by
  have hi := congrArg (fun a : ℂ => a⁻¹)
    (complex_identity_of_accepted (-(z 0 * star (w 0))) (-(z 1 * star (w 1))) q h)
  simpa only [kernel, Bool.false_eq_true, if_false, overlap, Fin.sum_univ_two,
    sub_eq_add_neg, neg_add_rev, _root_.add_comm, _root_.add_left_comm,
    _root_.add_assoc] using hi

/-- A concrete certificate is a member of the same signed solution, has its
complete geometric history, and entails the formula for that solution's own
maintained kernel. Every certificate premise has been discharged. -/
theorem cubic_kernel_solution (compact : Bool) (ρ : Nat → Nat) :
    ∃ s : (datum compact).State,
      ProofMember s ρ CubicCertificate.certificateCode CubicCertificate.formula ∧
      Geometry.History
        (traceCertificatePacket s ρ CubicCertificate.certificateCode CubicCertificate.formula)
        ((fun n => (executionDatum compact).orbit n
          (traceCertificatePacket s ρ CubicCertificate.certificateCode CubicCertificate.formula)),
          fun _ => (Geometry.solution (Nat ⊕ Nat)).val.1 compact) ∧
      ∀ z w : Fin 2 → ℂ,
        (Geometry.solution (Nat ⊕ Nat)).val.1 compact z w =
          if compact then tableValue (z 0 * star (w 0)) (z 1 * star (w 1))
          else (tableValue (-(z 0 * star (w 0))) (-(z 1 * star (w 1))))⁻¹ := by
  obtain ⟨s, hs⟩ := CubicCertificate.solution_member compact ρ
  refine ⟨s, hs, MemberGeometry.packet_history hs, ?_⟩
  intro z w
  change kernel compact 3 z w = _
  cases compact
  · exact noncompact_kernel_of_accepted z w CubicCertificate.certificateCode
      CubicCertificate.certificateCode_accepted
  · exact compact_kernel_of_accepted z w CubicCertificate.certificateCode
      CubicCertificate.certificateCode_accepted

end Concise.CubicSolution
