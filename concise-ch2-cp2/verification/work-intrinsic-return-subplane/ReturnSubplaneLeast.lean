import ReturnSubplaneClosure
import ReturnSubplaneImage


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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Neither zero nor the skew unit needs to be included as a generator. -/
theorem gp_marks (s : Start Q e f o) (ph : AxialPhase Q e f o i) (u : gp_closed Q e f o U) :
    U o ∧ U i := by
  have p := s.1.spine
  obtain ⟨j,adj,mul,sum⟩ := ph
  obtain ⟨n,ii⟩ := p.product adj.radial adj.radial
  have neg := (Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist sum ii mul (p.times_zero_right adj.radial))
  have v := u.2.2.1 u.1 neg
  exact ⟨u.2.1 u.1 v neg,u.2.2.2.2.2.1 v ii⟩

theorem gp_least (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (u : gp_closed Q e f o U) (a : gp_point Q e f o i x) : U x := by
  obtain ⟨z,j⟩ := gp_marks s ph u
  obtain ⟨one,add,neg,mul,inv,root,grid⟩ := u
  have real {y} (cy : cb_constructible Q e f o y) : U y :=
    cy U z one add neg mul inv (fun a _ h => root a h)
  have scalar {y} (cy : gp_complex Q e f o i y) : U y := by
    obtain ⟨a,b,c,ca,cb⟩ := cy
    obtain ⟨_,v,w⟩ := c.value
    exact add (real ca) (mul j (real cb) v) w
  obtain ⟨_,_,g,l,r⟩ := a
  exact grid (scalar l) (scalar r) g

/-- Intrinsic generation requires no phase choice or separate reference
    field in the statement. The reference in this proof can be any
    returning plane with a generated fixed line. -/
theorem gp_minimal (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O) (a : ge_exhaustive Q e f o) (m : gp_axis Q e f R E F T) (y : Y) :
    (∃ x, gp_grid Q e f R E F T x y) ↔
      ∀ U, gp_closed R E F O U → U y := by
  obtain ⟨_,pk⟩ := cx_phase k t
  exact ⟨fun p _ u => gp_least t pk u ((gp_image h s k t a m pk y).mp p),
    fun all => all _ (gp_grid_closed h s t m)⟩

theorem gp_intrinsic (h : rf_law Q e o) (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (x : X) : gp_point Q e f o i x ↔ ∀ U, gp_closed Q e f o U → U x := by
  obtain ⟨_,_,_,_,_,k,t,a,_⟩ := ge_first
  obtain ⟨T,m⟩ := gp_exists k t h s a
  exact (gp_image k t h s a m ph x).symm.trans (gp_minimal k t h s a m x)

#print axioms gp_marks
#print axioms gp_least
#print axioms gp_minimal
#print axioms gp_intrinsic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
