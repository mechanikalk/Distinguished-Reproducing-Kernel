import ReturnGeneratedRigidity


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


/-- Every fixed scalar belongs to the closure under the field operations
    and nonnegative square roots starting at the two marks. -/
def ge_exhaustive (Q : X → X → Prop) (e f o : X) : Prop :=
  ∀ x, Adjoint Q e f x x → cb_constructible Q e f o x

/-- When both lines are generated, the very same graph compares all
    fixed scalars. No choice of representatives is needed. -/
theorem ge_match_full (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) (a : ge_exhaustive Q e f o)
    (b : ge_exhaustive R E F O) : cx_fixed Q e f R E F T :=
  ⟨fun xy => ⟨cb_real s (m.1 xy).1,cb_real t (m.1 xy).2⟩,
    fun x ax => m.2.1 x (a x ax),fun y ay => m.2.2.1 y (b y ay),m.2.2.2⟩

/-- A full comparison transports exhaustiveness in both directions. -/
theorem ge_exhaustive_iff (h : rf_law Q e o) (k : rf_law R E O)
    (s : Start Q e f o) (t : Start R E F O) (m : cx_fixed Q e f R E F T) :
    ge_exhaustive Q e f o ↔ ge_exhaustive R E F O := by
  constructor
  · intro a y ay
    obtain ⟨x,xy⟩ := m.2.2.1 y ay
    exact (cb_transport_iff h k s t m xy).mp (a x (m.1 xy).1)
  intro b x ax
  obtain ⟨y,xy⟩ := m.2.1 x ax
  exact (cb_transport_iff h k s t m xy).mpr (b y (m.1 xy).2)

variable {Z Z' : Type} {P : Z → Z → Prop} {P' : Z' → Z' → Prop}
variable {a₁ : Z} {a₂ : Z'} {K₁ L₁ : Z → Z → Z → Prop} {K₂ L₂ : Z' → Z' → Z' → Prop}

/-- Exhaustiveness is invariant under any correspondence carrying both
    tables, including comparisons between different frames of one solution. -/
theorem ge_preserved (h : rf_solution P a₁ K₁ L₁) (k : rf_solution P' a₂ K₂ L₂)
    (u : cx_frame K₁ a₁ Q e f o) (v : cx_frame K₂ a₂ R E F O)
    (same : ∃ G : Z → Z' → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
      ir_carry G K₁ K₂ ∧ ir_carry G L₁ L₂) :
    ge_exhaustive Q e f o ↔ ge_exhaustive R E F O := by
  obtain ⟨_,m⟩ := (cx_line_iff u.2.1 v.2.1).mpr ((cx_selection h k u v).mpr same)
  exact ge_exhaustive_iff u.1 v.1 u.2.1 v.2.1 m

theorem ge_frame_iff (h : rf_solution P a₁ K₁ L₁)
    (u : cx_frame K₁ a₁ Q e f o) (v : cx_frame K₁ a₁ R E F O) :
    ge_exhaustive Q e f o ↔ ge_exhaustive R E F O := by
  refine ge_preserved h h u v ⟨Eq,fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_,?_⟩
  · rintro _ _ _ _ _ _ rfl rfl rfl
    exact Iff.rfl
  rintro _ _ _ _ _ _ rfl rfl rfl
  exact Iff.rfl

/-- Relative to a generated reference solution, exhaustiveness is exactly
    the condition for a comparison of the generated lines to extend to
    equivalence of the two kernel pairs. -/
theorem ge_criterion (h : rf_solution P a₁ K₁ L₁) (k : rf_solution P' a₂ K₂ L₂)
    (u : cx_frame K₁ a₁ Q e f o) (v : cx_frame K₂ a₂ R E F O)
    (a : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T) :
    ge_exhaustive R E F O ↔
      ∃ G : Z → Z' → Prop, (∀ x, ∃ y, G x y) ∧ (∀ y, ∃ x, G x y) ∧
        ir_carry G K₁ K₂ ∧ ir_carry G L₁ L₂ := by
  constructor
  · intro b
    have full := ge_match_full u.2.1 v.2.1 m a b
    exact (cx_selection h k u v).mp ⟨T,cx_line_of u.2.1 v.2.1 full⟩
  exact fun same => (ge_preserved h k u v same).mp a

#print axioms ge_exhaustive
#print axioms ge_match_full
#print axioms ge_exhaustive_iff
#print axioms ge_preserved
#print axioms ge_frame_iff
#print axioms ge_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
