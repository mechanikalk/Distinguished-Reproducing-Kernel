import BinaryReturnWeak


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
theorem br_minus (q : br_weak K e f o) (sl : Slide L f M) (oe : M o e) (xo : M x o) :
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
    br_not_empty q (fun ⟨_,fi,r⟩ => (lg_miss r (ob_slide fi sl) oe xo).1 eq)

/-- An available shift supplies the last column operation needed
    to reach the zero panel. The inverse is a partner constructed
    from the unit slide. -/
theorem br_clear (q : br_weak K e f o)
    (nk : ¬ Origin L k) (a : AlongPencil L k D) (ov : D o v) :
    PencilColumn L o v v o := by
  obtain ⟨M,sl,oe⟩ := q.1.2.2
  obtain ⟨x,xo⟩ := sl.onto o
  obtain ⟨P,N,m,ex⟩ := br_minus q sl oe xo
  obtain ⟨w,vw⟩ := m.1.1 v
  obtain ⟨t,wt⟩ := a.total w
  have z : Origin L t := by
    intro j h
    obtain ⟨_,fi,r⟩ := q.2.2.2.2 _ _ h
    have eq := ob_cancel r (ob_slide fi sl) oe xo m ex vw ⟨k,D,nk,a,ov,wt⟩
    exact r.spine.origin j (eq ▸ h)
  exact ⟨w,.inr ⟨P,m.parallel,m.fixes q.2.2.1 (br_zero q),vw⟩,k,D,nk,a,ov,(br_zero q z) ▸ wt⟩

#print axioms br_minus
#print axioms br_clear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
