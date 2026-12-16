import ReturnDirectionAdd
import ReturnDirectionRigid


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

theorem dr_match (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (mx : M x u) (ny : N y v) (xy : Projective.pairing (Links K) e x y a)
    (uv : Projective.pairing (Links K) e u v b) : ∃ t, K a e t ∧ K b e t := by
  obtain ⟨t,entry⟩ := Escape.table_value r x y
  exact ⟨t,Range.copy_entry r entry xy (r.spine.unit_pair xy.1),
    Range.copy_entry r ((p.2.2 mx ny t).1.mp entry) uv (r.spine.unit_pair uv.1)⟩

/-- Three readings resolve even the collisions of the compact cubic.
    The two legs may be distinct and have no assumed algebraic properties. -/
theorem dr_pairing (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (mx : M x u) (ny : N y v) (xy : Projective.pairing (Links K) e x y a)
    (uv : Projective.pairing (Links K) e u v b) : a=b := by
  have q := r.spine
  have op := Seed.moves q.incidence q.moves
  have sums := (sum_laws q).reversible
  obtain ⟨d,xx⟩ := sums.total x x
  obtain ⟨t,dx⟩ := sums.total d x
  obtain ⟨_,md⟩ := p.1.1 d
  obtain ⟨_,mt⟩ := p.1.1 t
  obtain ⟨_,aa⟩ := op.sum_exists q.origin xy.1 xy.1
  obtain ⟨_,bb⟩ := op.sum_exists q.origin uv.1 uv.1
  obtain ⟨_,ca⟩ := op.sum_exists q.origin aa.1 xy.1
  obtain ⟨_,gb⟩ := op.sum_exists q.origin bb.1 uv.1
  have dy := add_first q xx xy xy aa
  have dv := add_first q (dr_add p mx mx md xx) uv uv bb
  obtain ⟨_,i,i'⟩ := dr_match r p mx ny xy uv
  obtain ⟨_,j,j'⟩ := dr_match r p md ny dy dv
  obtain ⟨_,k,k'⟩ := dr_match r p mt ny (add_first q dx dy xy ca)
    (add_first q (dr_add p md mx mt dx) dv uv gb)
  exact dr_rigid r aa bb ca gb i i' j j' k k'

/-- Preserve both signs with the same two legs. -/
theorem dr_signed (r : ReturnsAt K e f o) (p : dr_pair K M N)
    (mx : M x u) (ny : N y v) (sign : Bool) (z : X) :
    Dual (Links K) e sign x y z ↔ Dual (Links K) e sign u v z := by
  obtain ⟨_,_,xy,_⟩ := pair_value r.spine x y
  obtain ⟨_,_,uv,_⟩ := pair_value r.spine u v
  obtain rfl := dr_pairing r p mx ny xy uv
  constructor
  · rintro ⟨h,⟨_,val,s⟩,c⟩
    obtain rfl := pair_unique r.spine val xy
    exact ⟨h,⟨_,uv,s⟩,c⟩
  rintro ⟨h,⟨_,val,s⟩,c⟩
  obtain rfl := pair_unique r.spine val uv
  exact ⟨h,⟨_,xy,s⟩,c⟩

#print axioms dr_match
#print axioms dr_pairing
#print axioms dr_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
