import Particles.ModeReconstruction

/-! Certificates for the generator actually retained by the existing construction.
Trace zero is calculated for every state from its companion formula. The square
uses precisely the unit phase and unit direction in the existing admitted type.
These results supply the scalar, trace, and quadratic certificates for this SAME
generator. The already fixed `Fin 2` carrier is not an arbitrary-dimension
selection conclusion. No additional state condition or return law is introduced. -/
noncomputable section
set_option autoImplicit false
namespace Particles.GeneratedPremiseCertificates
open Drk.FPL
open GlobalReturnSuccessor CarriedAnchorFrame CommutatorSelection
open Particles.AdmittedAction Particles.ModeReconstruction

variable (compact : Bool) (Index : Type*)

/-- Trace balance follows from the calculated companion, even before admission. -/
theorem stateGenerator_trace_zero (s : State compact Index) :
    (stateGenerator s).trace = 0 := by
  change (tangentGenerator s.direction (companion s.phase s.direction)).trace = 0
  rw [tangentGenerator_eq_pairBlock, pairBlock_trace]

/-- The existing admitted type contains these exact inherited domain conditions. -/
theorem admitted_conditions (s : AdmittedState compact Index) :
    s.val.kernelIn = KernelJetCarrier.kernel compact 3 ∧
      ‖s.val.phase‖ = 1 ∧ ∑ i, Complex.normSq (s.val.direction i) = 1 :=
  s.property

/-- The scalar in this actual return's quadratic is numerically nonzero. -/
theorem minus_one_ne_zero : (-1 : ℂ) ≠ 0 := by norm_num

/-- Unit phase and unit direction supply the square of the same state generator. -/
theorem admitted_generator_square (s : AdmittedState compact Index) :
    stateGenerator s.val * stateGenerator s.val =
      (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simpa only [stateGenerator, neg_one_smul] using
    tangentGenerator_square s.property.2.1 s.property.2.2

/-- None of these three matrix certificates is an independent actual-mode premise. -/
theorem admitted_generator_premises (s : AdmittedState compact Index) :
    (-1 : ℂ) ≠ 0 ∧ (stateGenerator s.val).trace = 0 ∧
      stateGenerator s.val * stateGenerator s.val =
        (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨minus_one_ne_zero, stateGenerator_trace_zero compact Index s.val,
    admitted_generator_square compact Index s⟩

/-- The packet retains this exact generator, not an independently supplied matrix. -/
theorem tangentReturn_eq_stateGenerator (s : AdmittedState compact Index) :
    (tangentReturn compact Index s).val = stateGenerator s.val := rfl

/-- The same certificates therefore apply to the packet's actual tangent return. -/
theorem tangentReturn_premises (s : AdmittedState compact Index) :
    (-1 : ℂ) ≠ 0 ∧ (tangentReturn compact Index s).val.trace = 0 ∧
      (tangentReturn compact Index s).val * (tangentReturn compact Index s).val =
        (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [tangentReturn_eq_stateGenerator]
  exact admitted_generator_premises compact Index s

end Particles.GeneratedPremiseCertificates
