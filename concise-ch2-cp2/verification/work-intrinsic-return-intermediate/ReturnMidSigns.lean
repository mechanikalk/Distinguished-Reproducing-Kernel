import ReturnMidPoles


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


/-- An exchange need only be found at one live point. Whether it
    can also be found at a zero of either table measures precisely
    coverage of the fixed scalars by norms and opposite norms. -/
theorem mi_signs (du : Partners K L e f o) :
    mi_test K L o ↔ ∀ a, Adjoint (Links K) e f a a → SquareValue (Links K) e f a ∨
      ∃ b, Plus (Links K) e f a b o ∧ SquareValue (Links K) e f b := by
  have r := datum_returns_at du.1
  have p := r.spine
  constructor
  · intro h a fa
    rcases rl_one_hit (rl_once_of r) fa.1 with eq|⟨⟨M,N,m,ea⟩,_⟩
    · subst a
      exact .inl ⟨o,o,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩
    have l := mi_lift r (sc_basic m)
    exact (h M N (sc_basic m) ((mi_fixed r l ea).mpr fa)).symm.imp
      (mi_hyperbolic du l ea).mp (mi_compact r l ea).mp
  intro signs M N m swap
  have l := mi_lift r m
  obtain ⟨a,ea⟩ := m.1.1 e
  exact (signs a ((mi_fixed r l ea).mp swap)).symm.imp
    (mi_compact r l ea).mpr (mi_hyperbolic du l ea).mpr

theorem mi_comparison (du : Partners K L e f o) :
    mi_test K L o ↔ NormComparison (Links K) e f :=
  (mi_signs du).trans (positive_coverage_signs (datum_returns_at du.1).spine).symm

theorem mi_positive (du : Partners K L e f o) :
    ro_law (Links K) ↔ (∃ x, ordered_grows K x) ∧ mi_test K L o := by
  have r := datum_returns_at du.1
  exact (ro_iff r).trans ((cl_iff r).trans ((script_sign_history_iff r).trans
    ((positive_selection r).trans (and_congr Iff.rfl (mi_signs du).symm))))

theorem mi_complete (du : Partners K L e f o) :
    nx_return K L ↔ (∃ x, ordered_grows K x) ∧ mi_test K L o := by
  have r := datum_returns_at du.1
  exact (nx_full du).trans ((ro_iff r).symm.trans (mi_positive du))

theorem mi_unmarked :
    cl_datum K ↔ ∃ L e f o, Partners K L e f o ∧ (∃ x, ordered_grows K x) ∧ mi_test K L o := by
  refine nx_exact.trans ?_
  constructor
  · rintro ⟨L,e,f,o,du,h⟩
    exact ⟨L,e,f,o,du,(mi_complete du).mp h⟩
  rintro ⟨L,e,f,o,du,h⟩
  exact ⟨L,e,f,o,du,(mi_complete du).mpr h⟩

#print axioms mi_signs
#print axioms mi_comparison
#print axioms mi_positive
#print axioms mi_complete
#print axioms mi_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
