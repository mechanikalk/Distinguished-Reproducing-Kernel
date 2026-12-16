import NativeCompactGeneratedSections
import NativeCompactKernelSpan

/-! Exact finite identification of the actual native compact generated sections.
The inverse uses the ten original interior probes; neither a dimension nor a
spanning hypothesis is supplied. This is algebraic Gaussian-rational compact
geometry, not a completion of the noncompact analytic section space. -/
set_option genInjectivity false
namespace Concise.NativeCompactSectionIdentification
open NativeGaussianRational (Scalar)
open NativeDatumPointGeometry (Point scalarOps)
open NativeCompactSectionCore NativeCompactInterpolation NativeCompactKernelSpan
open NativeCompactGeneratedSections

def fromCoordinates (c : Vector) : Section := ofRows (quoteRows c)

theorem coordinates_fromCoordinates (c : Vector) : coordinates (fromCoordinates c) = c :=
  quoteRows_coefficients c

theorem fromCoordinates_coordinates (a : Section) : fromCoordinates (coordinates a) = a := by
  apply coordinates_injective
  exact coordinates_fromCoordinates _

theorem coordinates_surjective (c : Vector) : ∃ a : Section, coordinates a = c :=
  ⟨fromCoordinates c, coordinates_fromCoordinates c⟩

theorem evaluate_fromCoordinates (c : Vector) : evaluate (fromCoordinates c) = synthesis c := by
  rw [evaluate_coordinates, coordinates_fromCoordinates]

/-- Membership in the actual finite row span is characterized by reconstruction from
the ten sample values, with a canonical ten-row witness when it holds. -/
theorem generated_section_iff (f : Point → Scalar) :
    (∃ rows, f = response rows) ↔ f = synthesis (interpolate (samples f)) := by
  constructor
  · rintro ⟨rows, rfl⟩
    have h : response rows = synthesis (rowCoefficients rows) := funext (rows_expansion rows)
    rw [h, coefficient_recovery]
  · intro h
    refine ⟨quoteRows (interpolate (samples f)), ?_⟩
    exact h.trans (funext (quoteRows_section _)).symm

theorem represented_iff_generated (f : Point → Scalar) :
    (∃ a : Section, evaluate a = f) ↔ ∃ rows, f = response rows := by
  constructor
  · rintro ⟨a, ha⟩
    apply (generated_section_iff f).mpr
    rw [← ha, evaluate_coordinates, coefficient_recovery]
  · rintro ⟨rows, h⟩
    exact ⟨ofRows rows, h.symm⟩

theorem native_generated_iff {Index : Type}
    (s : NativeJointGenericSentence.State (Scalar := Scalar) (Index := Index)) :
    NativeJointGenericSentence.Generated scalarOps true s ↔
      ∀ i, s.2.2.2 i = synthesis (interpolate (samples (s.2.2.2 i))) := by
  constructor
  · intro h i
    exact (generated_section_iff (s.2.2.2 i)).mp (h i)
  · intro h i
    exact (generated_section_iff (s.2.2.2 i)).mpr (h i)

/-- Every admitted coefficient vector has a representative using exactly ten
kernel centres in the actual rational open ball. -/
theorem canonical_interior_representative (a : Section) :
    ∃ rows : List Row, ofRows rows = a ∧ rows.length = 10 ∧
      ∀ r ∈ rows, NativeDatumKernelDomain.Ball r.2 := by
  exact ⟨quoteRows (coordinates a), fromCoordinates_coordinates a,
    quoteRows_length _, quoteRows_inside_ball _⟩

end Concise.NativeCompactSectionIdentification
