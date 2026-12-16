import CrossProbe
import CrossWord

/- An incidence-only addition test. All crossings occur inside Prop.
   The second probe is recovered from the vertical mark. -/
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

def CrossAdd (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧
  ((Origin Q x ∧ z=y) ∨ (Origin Q y ∧ z=x) ∨
    (¬ Origin Q x ∧ ¬ Origin Q y ∧ ∃ g, CrossAt Q f f g ∧ Chord Q g f x y z))

theorem cross_exists (h : Three Q e f i) (sw : Sweep Q e) (x y : X) :
    ∃ z, CrossAt Q x y z := pointwise_crossing h sw x y

theorem chord_exists (h : Three Q e f i) (sw : Sweep Q e) (g k x y : X) :
    ∃ z, Chord Q g k x y z := by
  have meet := cross_exists h sw
  obtain ⟨r,r1⟩ := meet x g
  obtain ⟨a,a1⟩ := meet r g
  obtain ⟨s,s1⟩ := meet y k
  obtain ⟨b,b1⟩ := meet s k
  obtain ⟨t,t1⟩ := meet y g
  obtain ⟨c,c1⟩ := meet t g
  obtain ⟨u,u1⟩ := meet x k
  obtain ⟨d,d1⟩ := meet u k
  obtain ⟨v,v1⟩ := meet a b
  obtain ⟨w,w1⟩ := meet c d
  obtain ⟨z,z1⟩ := meet v w
  exact ⟨z,a,b,c,d,r,s,t,u,v,w,r1,a1,s1,b1,t1,c1,u1,d1,v1,w1,z1⟩

theorem CrossAdd.sound (h : Three Q e f i) (a : CrossAdd Q e f x y z) :
    Plus Q e f x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨rx,ry,branch⟩ := a
  rcases branch with ⟨ox,rfl⟩|⟨oy,rfl⟩|⟨nx,ny,g,d,trace⟩
  · exact p.commute ho (p.plus_zero ry ox)
  · exact p.plus_zero rx oy
  obtain ⟨_,neg,_⟩ := h.square
  exact trace.sound h neg ho (cross_probe h neg ho d)
    (p.mark_from_projection pr (p.unit_from_reflection r) ho) rx ry nx ny

theorem cross_add_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossAdd Q e f x y z ↔ Plus Q e f x y z := by
  refine ⟨CrossAdd.sound h,?_⟩
  intro sum
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨rx,ry,_⟩ := ((panel_of_three h).plus_iff _ _ _).mpr sum
  rcases p.origin_split r rx with ox|nx
  · exact ⟨rx,ry,.inl ⟨ox,p.single ho sum (p.commute ho (p.plus_zero ry ox))⟩⟩
  rcases p.origin_split r ry with oy|ny
  · exact ⟨rx,ry,.inr (.inl ⟨oy,p.single ho sum (p.plus_zero rx oy)⟩)⟩
  obtain ⟨g,d⟩ := cross_exists h sw f f
  obtain ⟨w,c⟩ := chord_exists h sw g f x y
  have a : CrossAdd Q e f x y w := ⟨rx,ry,.inr (.inr ⟨nx,ny,g,d,c⟩)⟩
  exact p.single ho (a.sound h) sum ▸ a

#print axioms CrossAdd
#print axioms cross_exists
#print axioms chord_exists
#print axioms CrossAdd.sound
#print axioms cross_add_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
