import ReturnBasisEntry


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

/-- For a stationary reference with a loop every radial
    point disjoint from the reference must take the exception. -/
theorem rr_axis (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) :
    (¬ ∃ t, Q e t ∧ Q o t) ∧ (∀ x, Radial Q e x → x=e ∨ x=o) ∧
    ∀ x, Aligned Q e x → x=e ∨ x=o := by
  have ne := rb_shift_live h.1 h.2.1
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases r with eq|miss
    · exact .inl eq.symm
    rcases rb_shift_partner ne h.2.2.1 (.inr miss) with eq|⟨_,_,p,ex⟩
    · exact .inr eq
    exact (miss ⟨e,ee,(fixed _ _ p _ ex e).mp ee⟩).elim
  have al (x : X) (r : Aligned Q e x) := axis x (rb_shift_aligned ne neq h.2.2.1 r)
  refine ⟨?_,axis,al⟩
  intro shared
  have one (x : X) (r : Radial Q e x) : x=e := by
    rcases axis x r with eq|eq
    · exact eq
    subst x
    exact ((r.resolve_left neq) shared).elim
  obtain ⟨f,_,q⟩ := rb_shift_quiet ne neq h.2.2.1
  obtain ⟨y,D,d,fy,⟨b,br,row⟩,u,a,ue,ar,same⟩ := h.2.2.2 f
  have re : SameRow Q e y := one b br ▸ row
  obtain ⟨v,ev⟩ := d.1 e
  have hit := (same e (.inl rfl)).mpr (show Q a e from (one a ar).symm ▸ ee)
  exact q e (.inl rfl) ((d.2.2.1 fy ev).mpr ((re v).mp ((d.2.2.1 ue ev).mp hit)))

theorem rr_turn (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e) (x : X) :
    ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o) ∧
      ∃ u a, D u e ∧ Radial Q e a ∧ Same Q e u a := by
  obtain ⟨y,D,d,xy,al,b⟩ := h.2.2.2 x
  exact ⟨D,y,⟨d.1,d.2.1,d.2.2.1⟩,xy,(rr_axis h neq fixed ee).2.2 y al,b⟩

theorem rr_quiet (d : Bridge Q Q D) (xu : D x u) (yv : D y v) (q : sx_quiet Q x y) :
    sx_quiet Q u v := by
  intro t rt vt
  obtain ⟨a,at'⟩ := d.flip.ray xu rt
  exact q a at'.2.2 ((d.edge yv at'.1).mpr vt)

theorem rr_pin (h : rb_constraints Q e o) (neq : e≠o) (fixed : rb_still Q e) (ee : Q e e)
    (r : Radial Q e x) (row : SameRow Q x y) : y=x := by
  have a := rr_axis h neq fixed ee
  rcases a.2.1 x r with eq|eq
  · subst x
    exact ((rb_target (rb_shift_live h.1 h.2.1) h.2.2.1 (.inl rfl)).resolve_left neq).2 y row
  subst x
  exact (a.2.2 y ⟨o,r,row⟩).resolve_left fun eq =>
    a.1 ⟨e,ee,(row e).mpr (show Q y e from eq.symm ▸ ee)⟩

#print axioms rr_axis
#print axioms rr_turn
#print axioms rr_quiet
#print axioms rr_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
