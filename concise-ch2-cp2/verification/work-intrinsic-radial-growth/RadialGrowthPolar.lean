import IntrinsicRowsEntry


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

/-- The opposite of the radial reciprocal minimizes the radius among
    all neighbours. The proof needs just five cells of the table. -/
theorem rg_minimal (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) (hit : Links K x z) :
    Range.Precedes K y z := by
  obtain ⟨p,anc,_⟩ := geometry r
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,yy,_⟩ := pair_value p y y
  have sc := (joint_hull_scale r m c xx yy).1
  obtain ⟨v,hv⟩ := r.source.half.2.1 z
  have vx := (pole_cross p anc v x).mp ⟨z,hv,p.symmetric hit⟩
  have yv := scale_pairing_left p sc (exterior_unit_flip p vx) (p.unit_right sc.1)
  obtain ⟨a,_,ky,_⟩ := Release.rises r y
  obtain ⟨b,_,kz,_⟩ := Release.rises r z
  exact ⟨a,b,y,v,ky,kz,ky,(r.source.half.2.2 hv hv b).mpr kz,
    Range.copy_entry r ky yy yv⟩

theorem rg_hit (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) :
    ∃ z, Links K x z ∧ Range.Precedes K z y := by
  obtain ⟨_,z,h,edge⟩ := joint_hull_back r m c
  obtain ⟨_,_,ky,_⟩ := Release.rises r y
  have kz := (r.source.half.2.2 h h _).mp ky
  exact ⟨z,r.spine.symmetric edge,((Range.same_radius r kz ky).mpr rfl).1⟩

/-- The radial closure of a set sees x exactly when it contains
    its reciprocal. -/
theorem rg_hull (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) (S : X → Prop) :
    (∃ z, Range.Hull K S z ∧ Links K x z) ↔ Range.Hull K S y := by
  constructor
  · rintro ⟨z,⟨w,sw,le⟩,hz⟩
    exact ⟨w,sw,Range.chain r (rg_minimal r m c hz) le⟩
  rintro ⟨w,sw,le⟩
  obtain ⟨z,hz,zy⟩ := rg_hit r m c
  exact ⟨z,⟨w,sw,Range.chain r zy le⟩,hz⟩

theorem rg_neighbour (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x) :
    ∃ y, Links K x y := by
  obtain ⟨_,m,c⟩ := joint_hull_polar r nx
  obtain ⟨y,k,_⟩ := rg_hit r m c
  exact ⟨y,k⟩

theorem rg_detect (r : ReturnsAt K e f o) (m : Partner K x y)
    (c : OppositeContact (Links K) x y) {S : X → Prop} (v : Range.Fixed K S) :
    (∃ z, S z ∧ Links K x z) ↔ S y := by
  have down := ((Range.fixed_iff r).mp v).2.1
  constructor
  · rintro ⟨z,sz,hit⟩
    exact down y z sz (rg_minimal r m c hit)
  intro sy
  obtain ⟨z,hz,zy⟩ := rg_hit r m c
  exact ⟨z,down z y sy zy,hz⟩

#print axioms rg_minimal
#print axioms rg_hit
#print axioms rg_hull
#print axioms rg_neighbour
#print axioms rg_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
