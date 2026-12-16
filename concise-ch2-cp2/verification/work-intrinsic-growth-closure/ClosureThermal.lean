import ClosureSharp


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

/-- Test the local closure with the identity probe alone. -/
def cl_identity (K : X → X → X → Prop) (h : X) :=
  (∃ x u v, K x h u ∧ K h h v ∧ Links K u v) →
    ∃ z s t, K z h s ∧ K h z t ∧ Links K s t

theorem cl_request (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    ∃ x u v, K x h u ∧ K h h v ∧ Links K u v := by
  obtain ⟨x,_,xe,_,de,_⟩ := pp_pole r
  obtain ⟨i,u,v,ih,hh,read⟩ := cl_reduce r nh xe (r.1.1 e)
  exact ⟨i,u,v,ih,hh,(pr_edge read).mp ((compact_link r).mp de)⟩

theorem cl_center (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_identity K h ↔ CentreRoots K := by
  apply Iff.trans _ (Cycle.roots r)
  constructor
  · intro close
    obtain ⟨x,s,t,xh,hx,edge⟩ := close (cl_request r nh)
    exact ⟨s,t,⟨x,h,xh,hx⟩,edge⟩
  rintro ⟨s,t,⟨a,b,ab,ba⟩,edge⟩ _
  obtain ⟨x,xh,hx,_⟩ := cl_at r nh ab ba (Release.single h)
  exact ⟨x,s,t,xh,hx,edge⟩

theorem cl_products (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_identity K h ↔ ∃ d, ordered_products r.spine d :=
  (cl_center r nh).trans (ordered_full r)

theorem cl_cycle (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_identity K h ↔ ordered_cycle K :=
  (cl_center r nh).trans (ordered_cycle_iff r).symm

/-- The identity probe plus one odd-over-even response below the
    ceiling at each point suffices for all the linked probes. The
    indices can vary with the point. -/
theorem cl_thermal (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_star K h ↔ cl_identity K h ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w :=
  ((cl_star_iff r nh).trans ((cl_iff r).trans (script_sign_classify r))).trans
    (and_congr (cl_cycle r nh).symm ⟨fun w x => (joint_closure_temperature r x).mp (w x),
      fun w x => (joint_closure_temperature r x).mpr (w x)⟩)

theorem cl_cycle_ceiling (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_full K ↔ cl_identity K h ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w := by
  constructor
  · intro full
    have hist := cl_history r full
    exact ⟨(cl_cycle r nh).mpr ((script_sign_classify r).mp hist).1,
      ((joint_closure_ceiling r).mp hist).2⟩
  rintro ⟨loop,response⟩
  apply (cl_star_iff r nh).mp
  refine (cl_thermal r nh).mpr ⟨loop,?_⟩
  intro x
  obtain ⟨k,_,w,h⟩ := response x 0
  rw [Nat.pow_succ,Nat.mul_two] at h
  exact ⟨2^k,2^k,w,Nat.pow_pos (Nat.succ_pos _),Nat.le.refl,h⟩

#print axioms cl_identity
#print axioms cl_request
#print axioms cl_center
#print axioms cl_products
#print axioms cl_cycle
#print axioms cl_thermal
#print axioms cl_cycle_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
