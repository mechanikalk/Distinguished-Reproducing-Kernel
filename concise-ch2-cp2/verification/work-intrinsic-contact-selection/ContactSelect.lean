import ContactCollision
import ContactDegree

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
open NativeIncidencePlane (Power)

open Positive ScriptSign PolarThermal

/-- One moved radial input suffices once the repeated diagonals
    are available. No thermal index or proposed phase occurs in the test. -/
theorem contact_history (r : ReturnsAt K e f o) (rx : Radial (Links K) e x)
    (free : ¬ Adjoint (Links K) e f x x) (ladder : positive_ladder K e) :
    script_sign_history K := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have heat := (positive_ladder_iff r).mp ladder
  obtain ⟨y,adj⟩ := adjoint_exists p rx
  have ne : x≠y := fun eq => free (eq.symm ▸ adj)
  obtain ⟨_,i,j,_,ij,s,ni,_⟩ := direction_of_pair p adj ne
  obtain ⟨w,m⟩ := p.product ij.radial ij.1
  have root := polar_thermal_roots r (fun a _ => heat a) w ⟨_,_,ij,m⟩
  obtain ⟨t,ph⟩ := (normalizable p ab ij s ni m).mpr root
  have centre := (centre_roots_iff r.source).mpr (phase_tests_iff.mpr
    ⟨r.source.diagonal.tests,t,phase_generator p anc ph⟩)
  exact (script_sign_history_iff r).mpr ((positive_cycle_iff r).mpr
    ⟨(ordered_cycle_iff r).mpr centre,heat⟩)

/-- Read the mismatch directly in the incidence probes. The axis
    witness is generated in the forward direction from table history. -/
theorem contact_select :
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      DiagonalClosed (Links K) K e f o ∧ joint_bound K e f o ∧
      (∃ x, Radial (Links K) e x ∧ (∀ z, K x e z → z=e) ∧
        ¬ SameProbes (Links K) e x x e) ∧ positive_ladder K e := by
  constructor
  · rintro ⟨r,hist⟩
    obtain ⟨x,rx,ke,free⟩ := contact_collision_of_history r hist
    refine ⟨r.source.diagonal,joint_bound_of_return r,
      ⟨x,rx,fun _ k => datum_functional r.datum _ _ _ _ k ke,?_⟩,
      ((positive_joint_iff r).mp ((script_sign_history_iff r).mp hist)).2⟩
    exact fun h => free ((probe_adjoint_iff r.spine rx rx).mp h)
  rintro ⟨g,cap,⟨x,rx,pin,no⟩,ladder⟩
  have free := fun h => no ((probe_adjoint_iff g.1.spine rx rx).mpr h)
  have r := contact_degree g cap ⟨x,rx,pin,free⟩
  exact ⟨r,contact_history r rx free ladder⟩

#print axioms contact_history
#print axioms contact_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
