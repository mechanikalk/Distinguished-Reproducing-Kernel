import StateEntry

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


variable {S T : X → Prop}

local notation "L" => Links K
variable {U V : X → X → Prop}


/-- Compare a single column as its probe varies through linked
    changes. No simultaneous correspondence of the point sets. -/
def on_read (K : X → X → X → Prop) (x a u e : X) :=
  ∀ M N, LinkedPair K M N →
    (ProbeHit (Links K) M x a ↔ ProbeHit (Links K) M u e)

/-- Two column readings, with the same argument at both columns. -/
def on_match (K : X → X → X → Prop) (e f a b x u : X) :=
  on_read K x a u e ∧ on_read K x b u f

theorem on_eval (r : on_read K x a u e) : Links K x a ↔ Links K u e := by
  have m := unit_motion K
  exact (m.probe_row (x:=x) (y:=a) rfl (fun _ => Iff.rfl)).symm.trans
    ((r Eq Eq m).trans (m.probe_row (y:=e) rfl (fun _ => Iff.rfl)))

theorem on_same (r : on_read K x e y e) (p : Partner K e a) :
    Links K x a ↔ Links K y a := by
  obtain ⟨M,N,m,ea⟩ := p
  exact (m.probe_row ea (fun _ => Iff.rfl)).symm.trans
    ((r M N m).trans (m.probe_row ea (fun _ => Iff.rfl)))

theorem on_equal (x : X) (r : on_match K e f a b x u)
    (s : on_match K e f a b x v) : on_match K e f e f u v :=
  ⟨fun M N m => (r.1 M N m).symm.trans (s.1 M N m),
   fun M N m => (r.2 M N m).symm.trans (s.2 M N m)⟩

/-- Varying the first argument is equivalent to varying its probe
    by the inverse of the other leg of the same linked pair. -/
theorem on_shift (m : LinkedPair K M N) (U : X → X → Prop) (xy : M x y) (a : X) :
    ProbeHit L U y a ↔ ProbeHit L (Chain U (Reverse N)) x a := by
  constructor
  · rintro ⟨v,av,yv⟩
    obtain ⟨t,tv⟩ := m.2.1.2.1 v
    exact ⟨t,⟨v,av,tv⟩,(m.link xy tv).mpr yv⟩
  rintro ⟨t,⟨v,av,tv⟩,xt⟩
  exact ⟨v,av,(m.link xy tv).mp xt⟩

theorem on_move (m : LinkedPair K M N) (xy : M x y) (uv : M u v)
    (p : on_read K x a u e) : on_read K y a v e := by
  intro A B n
  exact (on_shift m A xy a).trans ((p _ _ (linked_join n (linked_reverse m.swap))).trans
    (on_shift m A uv e).symm)

theorem on_follow (m : LinkedPair K M N) (xy : M x y) (uv : M u v)
    (p : on_match K e f a b x u) : on_match K e f a b y v :=
  ⟨on_move m xy uv p.1,on_move m xy uv p.2⟩

#print axioms on_read
#print axioms on_match
#print axioms on_eval
#print axioms on_same
#print axioms on_equal
#print axioms on_shift
#print axioms on_move
#print axioms on_follow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
