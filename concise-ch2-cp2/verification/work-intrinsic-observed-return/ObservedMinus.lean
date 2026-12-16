import ObservedBase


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

local notation "L" => Links K

/-- The preimage of the origin under a unit slide is necessarily
    a live partner of the unit, even before the return is given. -/
theorem ob_minus (q : ob_frame K e f o) (sl : Slide L f M) (oe : M o e) (xo : M x o) :
    Partner K e x := by
  have rx : Radial L e x := by
    right
    rintro ⟨a,ea,xa⟩
    obtain ⟨i,fi,r⟩ := q.2.2.2.2 _ _ ea
    have s := ob_slide fi sl
    exact ((r.spine.predecessor s oe xo).1.resolve_left (by
      intro eq
      subst x
      exact (lg_miss r s oe xo).2 (lg_predecessor r s oe xo))) ⟨a,ea,xa⟩
  exact (q.2.1 x ⟨x,rx,fun _ => Iff.rfl⟩).resolve_left fun eq =>
    ob_weak q (fun ⟨_,fi,r⟩ => (lg_miss r (ob_slide fi sl) oe xo).1 eq)

/-- A displacement by v from its negative ends at zero. This local
    calculation uses the recovered multiplication and addition on a
    returned frame. -/
theorem ob_cancel (r : ReturnsAt K e f o) (sl : Slide L f M) (oe : M o e) (xo : M x o)
    (m : LinkedPair K D N) (ex : D e x) (vw : D v w)
    (step : PointShift L o v w t) : t=o := by
  have p := r.spine
  have neg := slide_read p sl oe (p.predecessor sl oe xo).1 xo
  have scaled := (script_sign_linked_read r m ex).2.2 v w vw
  obtain ⟨_,_,_,_,_,gv,ac,bd,gw⟩ := (p.incidence.projective_scale p.moves _ _ _).mp scaled
  have sum := (point_shift p _ _ _).mp step
  obtain ⟨_,_,_,_,_,_,hv,hw,a,b,gt⟩ := (p.incidence.intrinsic_sum p.moves _ _ _).mpr sum
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gv hv (fun _ => Iff.rfl)
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gw hw (fun _ => Iff.rfl)
  obtain rfl := p.incidence.single p.moves a
    (p.right_dist neg (p.unit_left gv.1) ac (p.times_zero_left gv.1))
  obtain rfl := p.incidence.single p.moves b
    (p.right_dist neg (p.unit_left gv.2.1) bd (p.times_zero_left gv.2.1))
  exact p.incidence.strip _ _ _ p.origin gt

/-- An available shift supplies the last column operation needed
    to reach the zero panel. The inverse is a partner constructed
    from the unit slide, not an assumed scalar. -/
theorem ob_clear (q : ob_frame K e f o) (s : Productive K e f o)
    (nk : ¬ Origin L k) (a : AlongPencil L k D) (ov : D o v) :
    JointColumn K o v v o := by
  obtain ⟨M,sl,oe⟩ := s.slides
  obtain ⟨x,xo⟩ := sl.onto o
  obtain ⟨P,N,m,ex⟩ := ob_minus q sl oe xo
  obtain ⟨w,vw⟩ := m.1.1 v
  obtain ⟨t,wt⟩ := a.total w
  have z : Origin L t := by
    intro j h
    obtain ⟨_,fi,r⟩ := q.2.2.2.2 _ _ h
    have eq := ob_cancel r (ob_slide fi sl) oe xo m ex vw ⟨k,D,nk,a,ov,wt⟩
    exact r.spine.origin j (eq ▸ h)
  exact ⟨w,.inr ⟨P,N,m,vw⟩,k,D,nk,a,ov,(ob_zero q z) ▸ wt⟩

#print axioms ob_minus
#print axioms ob_cancel
#print axioms ob_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
