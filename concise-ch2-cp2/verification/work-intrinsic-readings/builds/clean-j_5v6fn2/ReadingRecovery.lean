import ReadingContact
import ReadingSymmetry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- First recover the polar coverage, all live observations, separation
   and stability. Every recovered generator then gives full closure,
   even for printed graphs not supplied with live representatives. -/
theorem readings_force (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (motion : StillReal Q f A) (again : Recurrent Q e A) (contact : Contacts Q e A) :
    TwinRepresentative Q e f ∧ Continuity.Cover Q e ∧ Filled Q e ∧
    Continuity.Separated Q e f ∧ Continuity.Stable Q e ∧ (∃ i, Generator Q e i) ∧
    ∀ i, Generator Q e i → Basis.Full Q e f i := by
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have twin := still_twin h ab g motion
  have m₀ := twin_mobile d twin
  have fill := recurrent_filled h g ab m₀ again
  obtain ⟨cov,one⟩ := contact_cover h g ab m₀ fill contact
  have set := (sight_settled m₀ cov).mpr ⟨fill,one⟩
  have sep := (one_source_iff_separated m₀ cov).mp one
  refine ⟨twin,cov,fill,sep,settled_stable m₀ set,cover_generator m₀ cov,?_⟩
  intro i gi
  have b := generator_basis m₀ cov set gi
  have m' := on_turn m₀ b.turning
  exact ⟨b.geometry,b.orbit,b.cover,(table_limit_iff m' b.turning).mpr
    ⟨fun {_} => recurrent_finish h g ab m' again gi,sep⟩⟩

theorem full_readings (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (b : Basis.Full Q e f i) :
    StillReal Q f A ∧ Recurrent Q e A ∧ Contacts Q e A := by
  have h := d.1.geometry
  have ab : Abelian Q e f := dilation_order h.spine h.anchor d.2
  have u := (restore_grid_tests_iff d).mp (solution_projects.mpr b.intrinsic.inputs.membership)
  have m₀ := on_turn (twin_mobile d u.2) b.intrinsic.turning
  have cov := (cover_iff m₀ b.intrinsic.turning).mpr b.cover
  have set := (settled_iff m₀ b.intrinsic.turning).mpr b.intrinsic.limits
  exact ⟨twin_still h ab g ((generator_iff m₀).mpr b.intrinsic.turning) u.2,
    full_recurrent h g m₀ b,cover_contacts h g ab m₀ cov set⟩

theorem readings_iff (d : DualTests Q e f o) (g : RowGraph Q e f o A) :
    StillReal Q f A ∧ Recurrent Q e A ∧ Contacts Q e A ↔ ∃ i, Basis.Full Q e f i := by
  constructor
  · rintro ⟨act,again,keep⟩
    obtain ⟨_,_,_,_,_,⟨i,gi⟩,all⟩ := readings_force d g act again keep
    exact ⟨i,all i gi⟩
  rintro ⟨i,b⟩
  exact full_readings d g b

theorem readings_address (d : DualTests Q e f o) (g : RowGraph Q e f o A)
    (act : StillReal Q f A) (again : Recurrent Q e A) (keep : Contacts Q e A) :
    (∃ i, Generator Q e i) ∧ ∀ i, Generator Q e i →
      Restore (meaning Q e f i) 1 ∧ InfiniteEquation (unionMeaning Q e f i) ∧
      (∀ n, (levels Q e f i n).assertion Q e f i) := by
  obtain ⟨_,_,_,_,_,gen,all⟩ := readings_force d g act again keep
  refine ⟨gen,fun i gi => ?_⟩
  have t := (all i gi).intrinsic.inputs
  exact ⟨t.2.1,solution_projects.mpr t.membership,fun n => (adequate _ _ _ _ n).justified t⟩

#print axioms readings_force
#print axioms full_readings
#print axioms readings_iff
#print axioms readings_address
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
