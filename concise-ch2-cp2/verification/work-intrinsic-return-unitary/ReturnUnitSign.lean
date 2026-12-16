import ReturnMeetTower

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Multiplying a+1 on the left by a returns the same sum. When that
sum is live, cancellation identifies a with the reference. -/
theorem uc_sign (p : Spine Q e f o) (aa : Times Q e f a a e) :
    a=e ∨ Plus Q e f a e o := by
  have ops := Seed.moves p.incidence p.moves
  have ra := (product_axes aa).1
  obtain ⟨s,sum⟩ := ops.sum_exists p.origin ra (b:=e) (.inl rfl)
  rcases p.split sum.1 with zero|live
  · exact .inr (p.pin zero ▸ sum)
  obtain ⟨_,prod⟩ := p.product ra sum.1
  obtain rfl := ops.single p.origin (p.left_dist sum aa (p.unit_right ra) prod)
    (ops.commute p.origin sum)
  exact .inl (p.cancel_right live prod (p.unit_left sum.1))

/-- Both signs of the reference are central before scalar commutativity. -/
theorem uc_sign_commute (p : Spine Q e f o) (aa : Times Q e f a a e)
    (rx : Radial Q e x) : CommutesAt Q e f a x := by
  rcases uc_sign p aa with rfl|opposite
  · exact ⟨_,p.unit_left rx,p.unit_right rx⟩
  have sum := (Seed.moves p.incidence p.moves).commute p.origin opposite
  obtain ⟨_,xa,ax⟩ := commute_remainder p sum ⟨_,p.unit_right rx,p.unit_left rx⟩
    ⟨_,p.times_zero_right rx,p.times_zero_left rx⟩
  exact ⟨_,ax,xa⟩

/-- An involutive simultaneous motion acts by a sign at the reference.
Agreement of the two orders there propagates to every row. -/
theorem uc_sign_motion (p : Spine Q e f o) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y) (d : sc_pair Q D D)
    (sq : ∀ x y z, D x y → D y z → SameRow Q x z) (m : sc_pair Q H J) :
    rs_natural Q D H := by
  obtain ⟨a,ea⟩ := d.1.1 e
  obtain ⟨c,ac⟩ := d.1.1 a
  obtain rfl := sep _ _ (sq e a c ea ac)
  have ra := (p.aligned_axis a).mp (d.1.aligned ea)
  have aa := sc_product p d ea ra ac
  obtain ⟨b,eb⟩ := m.1.1 e
  have rb := (p.aligned_axis b).mp (m.1.aligned eb)
  obtain ⟨_,ab,ba⟩ := uc_sign_commute p aa rb
  obtain ⟨s,bs⟩ := d.1.1 b
  obtain ⟨r,ar⟩ := m.1.1 a
  obtain rfl := p.incidence.rays.single (sc_product p d ea rb bs) ab
  obtain rfl := p.incidence.rays.single (sc_product p m eb ra ar) ba
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have neq : e≠o := fun eq => p.unit (eq.symm ▸ p.origin)
  intro x y u v t xu xy yt uv
  exact ct_faithful sym p.unit neq ax (sc_join m d) (sc_join d m)
    ⟨b,eb,bs⟩ ⟨a,ea,ar⟩ (fun _ => Iff.rfl) ⟨y,xy,yt⟩ ⟨u,xu,uv⟩

#print axioms uc_sign
#print axioms uc_sign_commute
#print axioms uc_sign_motion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
