import NativeGraphDual

/-! Use both orders of a detected comparison. The observation tests specify a symmetric relation even before the graph is known to be a geometric measurement. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def Mutual (A : X → X → X → Prop) (x y : X) :=
  Detected A x y ∧ Detected A y x

theorem mutual_centre (c : TableCentre A o) : Origin (Mutual A) o := by
  rintro y ⟨⟨_,_,t,k⟩,_⟩
  exact t.2 ⟨_,_,c,k⟩

theorem mutual_bridge (d : Transport A D) : Bridge (Mutual A) (Mutual A) D := by
  have step {x y u v} (dx : D x u) (dy : D y v) : Detected A x y ↔ Detected A u v :=
    exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
      (exists_congr fun _ => and_congr Iff.rfl (d.2.2 dx dy _))
  exact ⟨d.1,d.2.1,fun dx dy => and_congr (step dx dy) (step dy dx)⟩

theorem mutual_pair (r : TestPair A x y) (a : A x y z) : Mutual A x y := by
  obtain ⟨_,d,dx,dy,_⟩ := r.1
  exact ⟨⟨x,y,r,z,a,a⟩,⟨x,y,r,z,a,(d.2.2 dx dy _).mp a⟩⟩

theorem mutual_sum (p : Spine (Mutual A) e f o) (r : TableOpposite A x y) :
    IntrinsicSum (Mutual A) x y o := by
  obtain ⟨_,d,u,v,fix⟩ := r
  obtain ⟨z,a⟩ := sum_full p x y
  obtain ⟨w,t⟩ := d.1 z
  have same := (sum_laws p).comm a (push_sum (mutual_bridge d) u v t a)
  have empty : Origin (Mutual A) z := by
    intro b k
    apply p.thin same
    intro eq
    exact mutual_centre (fix z w t (fun _ _ => eq ▸ Iff.rfl)) b k
  exact p.pin empty ▸ a

theorem mutual_anchor (p : Spine (Mutual A) e f o) (t : TestPair A r e)
    (v : Mutual A r e) : Anchor (Mutual A) e := by
  have a := mutual_sum p t.1
  have rev := negate_reverse p a
  have lo := (p.low e).mp (.inl rfl)
  have eq := (sum_laws p).compatible p.upright lo ident
    ((sum_laws p).zero p.origin r).1 rev
  exact ⟨o,r,p.origin,(p.low r).mpr (flip eq),a,v⟩

#print axioms Mutual
#print axioms mutual_centre
#print axioms mutual_bridge
#print axioms mutual_pair
#print axioms mutual_sum
#print axioms mutual_anchor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
