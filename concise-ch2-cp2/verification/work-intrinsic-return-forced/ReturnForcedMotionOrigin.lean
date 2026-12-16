import ReturnPolarityExample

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

/-- At every ordinary reference the crossed comparison for the
    reference itself supplies a contact, using identity motions. -/
theorem fj_axis_hit (loc : ge_axis Q e o) (neq : e≠o) : ∃ x, Q e x := by
  obtain ⟨_,_,_,_,cross,_⟩ := (loc e (.inl rfl)).resolve_left neq
  obtain ⟨x,_,_,_,_,hit,_⟩ := cross Eq Eq (sc_refl Q)
  exact ⟨x,hit⟩

/-- Axial projection coverage puts a neighbour of the reference on
    its own axis. No displacement or return sign is required. -/
theorem fj_axis_meet (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e o)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (neq : e≠o) :
    ∃ a, Radial Q e a ∧ Q e a := by
  obtain ⟨x,ex⟩ := fj_axis_hit loc neq
  obtain ⟨a,ra,xa⟩ := proj x
  exact ⟨a,ra,sym _ _ ((xa e (.inl rfl)).mp (sym _ _ ex))⟩

/-- Any quiet representative on the axis must be the exception.
    It misses the entire state, since all rows have representatives. -/
theorem fj_projection_zero (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e o)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (neq : e≠o) :
    Origin Q o ∧ ∀ x, Origin Q x → x=o := by
  have hit := fj_axis_meet sym loc proj neq
  obtain ⟨b,_,eb⟩ := id hit
  have ne : ¬ Origin Q e := fun z => z b eb
  obtain ⟨f,_,q⟩ := ge_quiet ne neq loc
  obtain ⟨a,ra,fa⟩ := proj f
  have qa : sx_quiet Q e a := fun t rt h => q _ rt ((fa t rt).mpr h)
  have ao : a=o := by
    rcases ge_target ne loc ra with eq|⟨⟨_,_,d,ea⟩,_⟩
    · exact eq
    obtain ⟨t,r,h⟩ := (rb_contact_move sym d ea).mp hit
    exact (qa t r h).elim
  subst a
  constructor
  · intro x ox
    obtain ⟨u,ru,xu⟩ := proj x
    exact qa u ru (sym _ _ ((xu o ra).mp (sym _ _ ox)))
  intro x zx
  rcases ge_target ne loc (zero_axis zx) with eq|⟨⟨_,_,d,ex⟩,_⟩
  · exact eq
  exact (ne ((sc_origin d ex).mpr zx)).elim

/-- Projection onto the axis resolves whether that projection has
    a contact. The silent branch is decided by the exceptional row. -/
theorem fj_projection_cases (sym : ∀ x y, Q x y → Q y x) (loc : ge_axis Q e o)
    (proj : ∀ x, ∃ a, Radial Q e a ∧ Same Q e x a) (neq : e≠o) (x : X) :
    (∃ t, Radial Q e t ∧ Q x t) ∨ Same Q e x o := by
  have hit := fj_axis_meet sym loc proj neq
  obtain ⟨b,_,eb⟩ := id hit
  have ne : ¬ Origin Q e := fun z => z b eb
  obtain ⟨a,ra,xa⟩ := proj x
  rcases ge_target ne loc ra with eq|⟨⟨_,_,d,ea⟩,_⟩
  · exact .inr (eq ▸ xa)
  obtain ⟨t,r,h⟩ := (rb_contact_move sym d ea).mp hit
  exact .inl ⟨t,r,(xa t r).mpr h⟩

#print axioms fj_axis_hit
#print axioms fj_axis_meet
#print axioms fj_projection_zero
#print axioms fj_projection_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
