import ReturnHalfField


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

open Concise.FieldModel Concise.ClaudeModel Concise.ClaudeModel.Fld

/-- The compact table omitting the doubled unit nevertheless has
    natural bounds for every fixed scalar and a listing of the plane.
    All the history tests hold on these same names. -/
theorem hr_without :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o : X) (S : Nat → X → Prop),
      cu_history K L e f o S ∧ ¬ cb_target K e ∧ hr_bounded (Links K) e f ∧ hr_listed X := by
  obtain ⟨r,heat,asym⟩ := PolarLift.polar_model_total
  let pts := Euclid.complexListing.prod Euclid.complexListing
  obtain ⟨S,hist⟩ := cu_run r heat asym pts.encode pts.back
  have bound := hr_field Euclid.stable Euclid.bounded
    (ReflectionExamples.model_frame Euclid.Complex).2
  refine ⟨_,_,_,_,_,_,S,hist,?_,bound,hr_listing_of pts⟩
  obtain ⟨d,add,miss⟩ := cb_omission (cb_complex (cb_series cb_rational))
  rintro ⟨x,y,w,sum,hit⟩
  have p := r.spine
  have sw := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have eq := (Seed.moves p.incidence p.moves).single p.origin sw add
  exact miss x y (eq ▸ hit)

#print axioms hr_without
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
