import Drk.Papers.Logicality.AdmissionReflection

/-! Kernel equality and inequality along the actual full-state orbit. The valid
frame premise is retained when isolating the kernel clause from admission.
The existing admission-reflection proof already recovers the input kernel using
the actual inverse unitary return. No new return or admission law is assumed. -/

noncomputable section
namespace Drk.Logicality.Datum

open Drk.FPL.GlobalReturnSuccessor Drk.FPL.IntrinsicPhaseSuccessor

/-- Frame preservation and reflection hold even for candidates not admitted. -/
theorem orbit_validFrame_iff (D : Datum) (s : D.State) (n : ℕ) :
    ValidFrame (D.orbit n s) ↔ ValidFrame s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [orbit, Function.iterate_succ_apply'] using
      (D.successor_validFrame_iff (D.orbit n s)).trans ih

/-- With the existing frame criterion proved, admission is precisely the
remaining carried-kernel clause of the same complete specification. -/
theorem admissible_iff_kernelIn_eq_basis_of_validFrame (D : Datum) (s : D.State)
    (hf : ValidFrame s) : D.Admissible s ↔ s.kernelIn = D.basis := by
  rw [D.admissible_iff]
  change (s.kernelIn = D.basis ∧ ValidFrame s) ↔ s.kernelIn = D.basis
  exact and_iff_left hf

/-- Equality of the carried kernel with the selected basis is preserved and
reflected under a valid frame, including when the source is not admitted. -/
theorem successor_kernelIn_eq_basis_iff (D : Datum) (s : D.State)
    (hf : ValidFrame s) :
    (D.successor s).kernelIn = D.basis ↔ s.kernelIn = D.basis := by
  rw [← D.admissible_iff_kernelIn_eq_basis_of_validFrame (D.successor s)
    ((D.successor_validFrame_iff s).2 hf), D.successor_admissible_iff,
    D.admissible_iff_kernelIn_eq_basis_of_validFrame s hf]

theorem successor_kernelIn_ne_basis_iff (D : Datum) (s : D.State)
    (hf : ValidFrame s) :
    (D.successor s).kernelIn ≠ D.basis ↔ s.kernelIn ≠ D.basis :=
  not_congr (D.successor_kernelIn_eq_basis_iff s hf)

/-- The valid-frame hypothesis is transported by the actual orbit, not replaced
by an assumption that the source already carries the selected kernel. -/
theorem orbit_kernelIn_eq_basis_iff (D : Datum) (s : D.State)
    (hf : ValidFrame s) (n : ℕ) :
    (D.orbit n s).kernelIn = D.basis ↔ s.kernelIn = D.basis := by
  rw [← D.admissible_iff_kernelIn_eq_basis_of_validFrame (D.orbit n s)
    ((D.orbit_validFrame_iff s n).2 hf), D.orbit_admissible_iff,
    D.admissible_iff_kernelIn_eq_basis_of_validFrame s hf]

theorem orbit_kernelIn_ne_basis_iff (D : Datum) (s : D.State)
    (hf : ValidFrame s) (n : ℕ) :
    (D.orbit n s).kernelIn ≠ D.basis ↔ s.kernelIn ≠ D.basis :=
  not_congr (D.orbit_kernelIn_eq_basis_iff s hf n)

end Drk.Logicality.Datum
