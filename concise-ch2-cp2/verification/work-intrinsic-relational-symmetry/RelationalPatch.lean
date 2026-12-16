import RelationalSaturate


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

/-- A reverse match is tested only against paired changes.
    This definition uses a binary relation alone. -/
def rl_seen (Q : X → X → Prop) (x y u v : X) :=
  ∀ M N, rl_pair Q M N → (ProbeHit Q M x y ↔ ProbeHit Q M u v)

/-- Only the neighbors of e and f itself are compared. The
    readings must agree under the probes of the binary relation.
    A reverse match can have only one incidence row among the neighbors. -/
def rl_patch (Q : X → X → Prop) (e f : X) :=
  ∀ x, Q e x → ∃ a b, ∀ y, Q e y ∨ y=f →
    (∃ p, SameProbes Q p a y e ∧ SameProbes Q p b y f ∧
      (∀ w, Q e w → rl_seen Q p a w e → rl_seen Q p b w f → SameRow Q w y)) ∧
    ∀ z, Q e z ∨ z=f →
      ∃ u v, SameProbes Q y a u e ∧ SameProbes Q y b u f ∧
        SameProbes Q z a v e ∧ SameProbes Q z b v f ∧ SameProbes Q y z u v ∧
        (y=x → Aligned Q e u)

theorem rl_all_read (r : ReturnsAt K e f o) (h : on_read K x y u v) :
    SameProbes L x y u v := by
  intro D d
  constructor
  · intro hit
    obtain ⟨M,N,m,p⟩ := cl_linked r d hit
    exact (p _ _).mp ((h M N m).mp ((p _ _).mpr hit))
  intro hit
  obtain ⟨M,N,m,p⟩ := cl_linked r d hit
  exact (p _ _).mp ((h M N m).mpr ((p _ _).mpr hit))

theorem rl_patch_of (r : ReturnsAt K e f o) : rl_patch L e f := by
  intro x ex
  obtain ⟨a,b,test⟩ := rn_pivot_of r x ex
  refine ⟨a,b,?_⟩
  intro y hy
  obtain ⟨⟨p,⟨l,h⟩,_⟩,pairs⟩ := test y hy
  refine ⟨⟨p,rl_all_read r l,rl_all_read r h,?_⟩,?_⟩
  · intro w _ a' b'
    have pin := on_marks r.2 (rl_productive r.read (ob_all r)) r.spine.origin ex
      r.1.2.2.1.1 (on_sight_of r)
    have pw : on_match K e f a b p w :=
      ⟨fun M N m => a' M N (rl_old r m),fun M N m => b' M N (rl_old r m)⟩
    exact pin w y (on_equal p pw ⟨l,h⟩)
  intro z hz
  obtain ⟨u,v,⟨p1,p2⟩,⟨q1,q2⟩,s,k⟩ := pairs z hz
  exact ⟨u,v,rl_all_read r p1,rl_all_read r p2,rl_all_read r q1,rl_all_read r q2,
    rl_all_read r s,k⟩

theorem rl_pivot (g : Agree K (JointRead K e f o)) (part : ∀ x, ob_occurs K x)
    (ho : Origin L o) (ax : AxisOrbit K e o) (test : rl_patch L e f) : rn_pivot K e f := by
  have take {x y u v : X} (h : SameProbes L x y u v) : on_read K x y u v :=
    fun _ _ m => rl_probes h m
  intro x ex
  obtain ⟨a,b,terms⟩ := test x ex
  refine ⟨a,b,?_⟩
  intro y hy
  obtain ⟨⟨p,l,h,back⟩,pairs⟩ := terms y hy
  refine ⟨⟨p,⟨take l,take h⟩,?_⟩,?_⟩
  · intro al w ew read
    have row := back w ew (fun M N m => read.1 M N (rl_lift g part m))
      (fun M N m => read.2 M N (rl_lift g part m))
    exact ax.regular (fun z => z x ex) ho al (fun t => (row t).symm)
  intro z hz
  obtain ⟨u,v,p1,p2,q1,q2,s,k⟩ := pairs z hz
  exact ⟨u,v,⟨take p1,take p2⟩,⟨take q1,take q2⟩,take s,k⟩

#print axioms rl_seen
#print axioms rl_patch
#print axioms rl_all_read
#print axioms rl_patch_of
#print axioms rl_pivot
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
