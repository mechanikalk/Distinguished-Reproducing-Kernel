import ReturnFocusPoints
import ReturnFocusHeat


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

/-- On any returning chart the second axis is transverse and every
    live point of the first axis is reached by a paired motion. -/
theorem fc_chart_exact (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (ea : M e a) (xz : M x z) (h : fc_trace (Links K) e a x y) :
    SameRow (Links K) y z := by
  have p := r.spine
  have off : ¬ Aligned (Links K) e f :=
    fun al => p.own_probe p.unit ((p.vertical e).mpr (total_aligned_flip al))
  refine fc_trace_unique (fun _ _ => p.symmetric) p.origin p.unit off ?_ m ea xz h
  intro b rb
  exact (rl_one_hit (rl_once_of r) rb).imp id
    (fun ⟨⟨P,T,u,eb⟩,_⟩ => ⟨P,T,sc_basic u,eb⟩)

theorem fc_chart_line (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (ea : M e a) : LineMotion (Links K) (fc_trace (Links K) e a) := by
  refine ⟨fun x => (m.1.1 x).imp fun _ h => fc_trace_of m ea h,
    fun y => (m.1.2.1 y).imp fun _ h => fc_trace_of m ea h,?_⟩
  intro x y xy k
  obtain ⟨z,xz⟩ := m.1.1 x
  exact (m.1.2.2 xz k).trans (fc_aligned (fc_chart_exact r m ea xz xy)).symm

theorem fc_chart_pair (r : ReturnsAt K e f o) (m : sc_pair (Links K) M N)
    (ea : M e a) (eb : N e b) :
    sc_pair (Links K) (fc_trace (Links K) e a) (fc_trace (Links K) e b) := by
  have n := sc_swap (fun _ _ => r.spine.symmetric) m
  refine ⟨fc_chart_line r m ea,fc_chart_line r n eb,?_⟩
  intro x y u v xu yv
  obtain ⟨i,xi⟩ := m.1.1 x
  obtain ⟨j,yj⟩ := n.1.1 y
  have ui := fc_chart_exact r m ea xi xu
  have vj := fc_chart_exact r n eb yj yv
  exact (m.2.2 xi yj).trans ⟨fun ij => (ui v).mpr
    (r.spine.symmetric ((vj i).mpr (r.spine.symmetric ij))),fun uv =>
    r.spine.symmetric ((vj i).mp (r.spine.symmetric ((ui v).mp uv)))⟩

theorem fc_chart_walk (r : ReturnsAt K e f o) (w : fc_path (Links K) e a b D) :
    ∃ d, fc_walk (Links K) e a b d ∧ ∀ x y, D x y → fc_trace (Links K) e d x y := by
  obtain ⟨M,N,z,m,t,ez,bz,ba⟩ := w
  obtain ⟨k,ek⟩ := m.2.1.1 e
  obtain ⟨d,ed⟩ := t.1.1 e
  exact ⟨d,⟨z,k,fc_chart_pair r m ez ek,fc_chart_pair r t ed ed,fc_trace_of m ez ez,
    fc_trace_of (sc_swap (fun _ _ => r.spine.symmetric) m) ek bz,
    fc_trace_of t ed ba⟩,fun _ _ => fc_trace_of t ed⟩

/-- The point meeting condition alone recovers the thermal test. -/
theorem fc_point_heat (r : ReturnsAt K e f o) :
    fc_points (Links K) e o ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  refine ⟨fun h => (fc_heat r).mp (fc_points_read h),?_⟩
  intro heat a t ra rt
  rcases (fc_heat r).mpr heat a t ra rt with eq|eq|⟨b,k,D,C,u,v,w⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨d,i,l⟩ := fc_chart_walk r u
  obtain ⟨j,s,q⟩ := fc_chart_walk r v
  exact .inr (.inr ⟨b,k,d,j,i,s,fun x y =>
    fc_enlarge (fun h => l _ _ h) (fun h => l _ _ h) (fun h => q _ _ h) (w x y)⟩)

/-- The two-step comparison alone recovers the operator pair. -/
theorem fc_point_pair (r : ReturnsAt K e f o) :
    fc_double (Links K) e ↔ ct_pair r.spine := by
  refine ⟨fun h => (fc_loop_iff r).mp (fc_double_read h),?_⟩
  intro pair
  obtain ⟨D,x,y,z,d,xy,yz,zx⟩ := (fc_loop_iff r).mpr pair
  obtain ⟨a,ea⟩ := d.1.1 e
  exact ⟨a,x,y,z,fc_chart_pair r d ea ea,fc_trace_of d ea xy,fc_trace_of d ea yz,zx⟩

#print axioms fc_chart_exact
#print axioms fc_chart_line
#print axioms fc_chart_pair
#print axioms fc_chart_walk
#print axioms fc_point_heat
#print axioms fc_point_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
