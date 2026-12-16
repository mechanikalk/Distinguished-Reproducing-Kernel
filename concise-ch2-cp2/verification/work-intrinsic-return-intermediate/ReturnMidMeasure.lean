import ReturnMidExchange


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


/-- One exchange identifies the inverse leg on the entire table,
    even in the presence of multiple names for a row. -/
theorem mi_inverse (r : ReturnsAt K e f o) (m : LinkedPair K M N)
    (h : mi_swap (Links K) M N) (xy : M x y) (yz : N y z) :
    SameRow (Links K) z x := by
  obtain ⟨a,b,na,ab,ba⟩ := h
  exact (script_sign_determine r m (linked_reverse m.swap) na ab ba
    (fun _ => Iff.rfl)).2 y z x yz xy

/-- Measuring a comparison between a point and its image gives
    the norm of that image after one multiplication. -/
theorem mi_norm (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a)
    (xy : M x y) (read : Projective.pairing (Links K) e x y t)
    (prod : Times (Links K) e f a t b) : SquareValue (Links K) e f b := by
  have scale := (script_sign_linked_read r m ea).2.2 _ _ xy
  exact diagonal_square r.spine (geometry r).2.1 (scale_pairing_left r.spine scale read prod)

/-- Realize a represented norm by an actual exchange. Both witnesses
    can be taken on the axis even when other rows are duplicated. -/
theorem mi_realize (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a)
    (fa : Adjoint (Links K) e f a a) (prod : Times (Links K) e f a t b)
    (sb : SquareValue (Links K) e f b) :
    ∃ x y, M x y ∧ N y x ∧ Projective.pairing (Links K) e x y t := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨y,k,yk,norm⟩ := sb
  have yy := line_pair p yk.radial yk norm
  obtain ⟨x,xy⟩ := m.1.2.1 y
  have rx := (p.aligned_axis x).mp ((m.1.2.2 xy e).mpr ((p.aligned_axis y).mpr yk.radial))
  obtain ⟨z,yz⟩ := m.2.1.1 y
  have zx := p.axis rx (mi_inverse r m ((mi_fixed r m ea).mpr fa) xy yz)
  obtain ⟨u,_,read,_⟩ := pair_value p x y
  obtain ⟨_,na,scale⟩ := script_sign_linked_read r m ea
  obtain ⟨v,av⟩ := p.product fa.1 read.1
  have eq := pair_unique p (scale_pairing_left p (scale _ _ xy) read av) yy
  have same := p.cancel_right na (ab (show Times (Links K) e f a u b from eq ▸ av)) (ab prod)
  exact ⟨x,y,xy,zx ▸ yz,same ▸ read⟩

#print axioms mi_inverse
#print axioms mi_norm
#print axioms mi_realize
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
