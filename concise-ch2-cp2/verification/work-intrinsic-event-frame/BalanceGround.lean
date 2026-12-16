import RayModels

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.SectionArch
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)

/-- In a standard complexification the norm representing an inverse
    square root of the unit diagonal supplies a fourth root of two. -/
theorem ground_fourth_from_norm (F : Type) [Fld F] (real : ∀ a : F, a†=a) :
    letI := Cplx.field real
    (∃ p y : Cplx F, y*y† = p ∧ cu (𝟙+h (pe : Pt (Cplx F)) pe)*(p*p) = 𝟙) →
      ∃ t : F, (t*t)*(t*t) = 𝟙+𝟙 := by
  letI := Cplx.field real
  rintro ⟨_,y,rfl,balance⟩
  obtain ⟨t,ty⟩ := Cplx.norm_as_square real y
  have norm : y*y† = Cplx.ofReal (t*t) := by rw [ty]; exact Cplx.norm_eq y
  have lift (a b : F) : Cplx.ofReal a * Cplx.ofReal b = Cplx.ofReal (a*b) := by
    change Cplx.times (Cplx.ofReal a) (Cplx.ofReal b) = Cplx.ofReal (a*b)
    apply Cplx.ext <;> dsimp only [Cplx.times,Cplx.ofReal] <;> fring
  let d : F := 𝟙+𝟙
  have add : (𝟙+𝟙 : Cplx F) = Cplx.ofReal d := Cplx.ext rfl (add0 _)
  rw [h_pe,norm] at balance
  change cu (𝟙+𝟙) * (Cplx.ofReal (t*t) * Cplx.ofReal (t*t)) = 𝟙 at balance
  unfold cu at balance
  rw [add,lift,lift,lift,lift] at balance
  have eq : d*d*d*((t*t)*(t*t)) = 𝟙 := congrArg Cplx.re balance
  refine ⟨d*t,?_⟩
  calc
    _ = d * (d*d*d*((t*t)*(t*t))) := by fring
    _ = 𝟙+𝟙 := by rw [eq,mul1]

/-- The standard complexification of the bounded Pythagorean tower has
    unique radial closure. Its compact unit diagonal is eight. A norm
    whose square cancels this label would yield a fourth root of two
    in the ground field. -/
theorem ground_obstruction :
    letI := Cplx.field fixed
    Range.Unique (Entries (compactPoint (F:=Cplx Ground))) ∧
      PhaseGrowth.ComplexOverFixed (Cplx Ground) ∧
      ¬ ∃ p y : Cplx Ground, y*y† = p ∧
        cu (𝟙+h (pe : Pt (Cplx Ground)) pe)*(p*p) = 𝟙 := by
  letI := Cplx.field fixed
  refine ⟨?_,PhaseGrowth.complexification Ground fixed,?_⟩
  · obtain ⟨law,eq⟩ := ReflectionExamples.model_frame (Cplx Ground)
    apply (Range.unique_bound law).mpr
    intro x sx
    obtain ⟨_,m,le⟩ := complex_mark fixed PhaseGrowth.ground_bound eq x sx
    exact ⟨_,m,le⟩
  intro bad
  obtain ⟨t,eq⟩ := ground_fourth_from_norm Ground fixed bad
  exact no_fourth t eq

#print axioms ground_fourth_from_norm
#print axioms ground_obstruction
end Concise.FieldModel.SectionArch
