import CrossAdd
import CrossHua

/- On the two exceptional inputs squaring fixes the input. Else
   the polar of the sum of the polars of x and 1−x is x(1−x).
   Everything tested below is a relation on the original points. -/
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

def CrossSquare (Q : X → X → Prop) (e f x z : X) :=
  ((Origin Q x ∨ x=e) ∧ z=x) ∨
    ∃ y u v w t, CrossAdd Q e f x y e ∧ ¬ Origin Q x ∧ ¬ Origin Q y ∧
      CrossAt Q x x u ∧ CrossAt Q y y v ∧ CrossAdd Q e f u v w ∧
      CrossAt Q w w t ∧ CrossAdd Q e f z t x

theorem CrossSquare.sound (h : Three Q e f i) (g : CrossSquare Q e f x z) :
    Times Q e f x x z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  rcases g with ⟨ox|rfl,rfl⟩ | ⟨y,u,v,w,t,sub,nx,ny,xu,yv,sum,wt,final⟩
  · exact CodeDraw.zero_times h ox (zero_axis ox)
  · exact p.one_times (.inl rfl)
  obtain ⟨_,sq⟩ := p.product_exists r pr sub.1 sub.1
  have law := cross_hua h (sub.sound h) nx ny (xu.mate h sub.1) (yv.mate h sub.2.1)
    (sum.sound h) (wt.mate h (sum.sound h).1) sq
  exact p.cancel ho (p.commute ho law) (p.commute ho (final.sound h)) ▸ sq

theorem cross_square_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossSquare Q e f x z ↔ Times Q e f x x z := by
  refine ⟨CrossSquare.sound h,?_⟩
  intro sq
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have rx := (product_axes sq).1
  have ray := p.full_rays r pr
  rcases p.origin_split r rx with ox|nx
  · exact .inl ⟨.inl ox,ray.single sq (CodeDraw.zero_times h ox rx)⟩
  obtain ⟨y,sub⟩ := p.solve ho rx (.inl rfl)
  have ry := ((p.vertical ho).mpr sub).axes.2.1
  rcases p.origin_split r ry with oy|ny
  · obtain rfl := p.single ho (p.plus_zero rx oy) sub
    exact .inl ⟨.inr rfl,ray.single sq (p.one_times (.inl rfl))⟩
  obtain ⟨u,xu⟩ := cross_exists h sw x x
  obtain ⟨v,yv⟩ := cross_exists h sw y y
  have mx := xu.mate h rx
  have my := yv.mate h ry
  obtain ⟨w,sum⟩ := p.sum_exists ho mx.2.1 my.2.1
  obtain ⟨t,wt⟩ := cross_exists h sw w w
  have law := cross_hua h sub nx ny mx my sum (wt.mate h sum.1) sq
  exact .inr ⟨y,u,v,w,t,(cross_add_iff h sw).mpr sub,nx,ny,xu,yv,
    (cross_add_iff h sw).mpr sum,wt,(cross_add_iff h sw).mpr law⟩

#print axioms CrossSquare
#print axioms CrossSquare.sound
#print axioms cross_square_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
