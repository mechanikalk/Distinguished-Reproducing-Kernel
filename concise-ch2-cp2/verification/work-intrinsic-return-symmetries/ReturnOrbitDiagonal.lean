import ReturnOrbitOperators
import ReturnOrbitHeat
import ReturnOrbitGraph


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

/-- One state starts at the unit. For each diagonal add its value
    and all possible intermediate points of the same motion.
    The test uses neither order, powers, phases nor temperature. -/
def ro_diagonal (K : X → X → X → Prop) (e : X) :=
  ∀ x d, K x x d →
    ro_keep (Links K) (fun y => y=e) (fun y => y=e ∨ y=d ∨
      ∃ M N, sc_pair (Links K) M N ∧ M e y ∧ M y d)

theorem ro_restrict {A B C : X → Prop} (k : ro_keep Q A B)
    (sub : ∀ x, C x → B x) : ro_keep Q A C :=
  fun S s a h old M N m y hy => k S s a h old M N m y (sub _ hy)

/-- On the silent diagonal the antipode is an intermediate point.
    Keeping its observations supplies the operator pair. -/
theorem ro_turn (r : ReturnsAt K e f o) (test : ro_diagonal K e) :
    ∃ d, ordered_products r.spine d := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  obtain ⟨_,_,_,_,_,_,zero,_,_⟩ := Temperature.first r
  obtain ⟨a,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  obtain ⟨fa,aa⟩ := antipode_data p neg
  have edge := (anchor_edge p.incidence p.moves anc fa.1).mpr ⟨_,p.origin,neg⟩
  apply (ro_operators r fa.1 edge).mp
  apply ro_restrict (test o e zero)
  rintro y (h|h)
  · exact .inl h
  subst y
  exact .inr (.inr ((ro_midpoint r p.unit).mp aa))

/-- The diagonal output itself supplies the first root, and the
    observation at a midpoint supplies the second one. -/
theorem ro_response (r : ReturnsAt K e f o) (test : ro_diagonal K e) (x : X) :
    ∃ w, Temperature.Response K e f x 3 2 w := by
  obtain ⟨d,cell⟩ := Escape.table_value r x x
  have k := test x d cell
  obtain ⟨sd,_,nd⟩ := Temperature.diagonal r cell
  have rd := (norm_square_fixed r.spine sd).1
  obtain ⟨t,tt⟩ := (ro_square r rd).mp (ro_restrict k
    (fun _ h => h.imp id (fun eq => .inl eq)))
  apply ro_heat r cell tt
  apply ro_restrict k
  rintro y (h|h)
  · exact .inl h
  subst y
  exact .inr (.inr ((ro_midpoint r nd).mp tt))

theorem ro_joint (r : ReturnsAt K e f o) :
    ro_diagonal K e ↔ ro_law (Links K) := by
  refine ⟨?_,fun law _ _ _ => ro_any law _ _⟩
  intro test
  exact ro_invariant r ((cl_iff r).mpr ((script_sign_history_iff r).mpr
    ((positive_cycle_iff r).mpr ⟨(ordered_cycle_products r).mpr (ro_turn r test),
      ro_response r test⟩)))

theorem ro_tables {L : X → X → X → Prop} (du : Partners K L e f o) :
    ro_diagonal K e ↔ nx_return K L :=
  (ro_joint (datum_returns_at du.1)).trans
    ((ro_iff (datum_returns_at du.1)).trans (nx_full du).symm)

#print axioms ro_diagonal
#print axioms ro_restrict
#print axioms ro_turn
#print axioms ro_response
#print axioms ro_joint
#print axioms ro_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
