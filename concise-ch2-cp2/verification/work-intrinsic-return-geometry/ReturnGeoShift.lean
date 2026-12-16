import ReturnGeoLift
import ReturnGeoContactSolve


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

/-- On a shift edge either the input meets the reference or the
    output meets its axis. No turn has to carry a chosen address. -/
def ge_shift (Q : X → X → Prop) (e o : X) :=
  ∃ M a, Generation.Parallel Q M ∧ M a o ∧ Q a e ∧ M o e ∧
    (∀ t, sx_quiet Q e t → (∃ x, Q x t) → ∃ u v, M u v ∧ Q u t ∧ Q v t) ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

theorem ge_shift_iff (sym : ∀ x y, Q x y → Q y x) :
    ge_shift Q e o ↔ rb_shift Q e o ∧
      ∀ y, (∃ t, Radial Q e t ∧ Q y t) ∨ Same Q e y o := by
  constructor
  · rintro ⟨M,a,m,ao,ae,oe,q,test⟩
    have sh : rb_shift Q e o := ⟨M,a,m,ao,ae,oe,q⟩
    have ne := rb_shift_live sym sh
    refine ⟨sh,?_⟩
    intro y
    obtain ⟨x,xy⟩ := m.onto y
    rcases test x y xy with xe|hit
    · exact .inr ((m.compare ne xy ao).mp (rb_shift_meet sym xe ae))
    exact .inl hit
  rintro ⟨sh,test⟩
  have ne := rb_shift_live sym sh
  obtain ⟨M,a,m,ao,ae,oe,q⟩ := sh
  refine ⟨M,a,m,ao,ae,oe,q,?_⟩
  intro x y xy
  rcases test y with hit|same
  · exact .inr hit
  exact .inl (((m.compare ne xy ao).mpr same e (.inl rfl)).mpr ae)

theorem ge_turns (sym : ∀ x y, Q x y → Q y x) (live : ¬ Origin Q e)
    (neq : e≠o) (loc : ge_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) :
    ∀ x, ∃ y D, rb_turn Q D ∧ D x y ∧ Aligned Q e y := by
  intro x
  obtain ⟨y,D,d,xy,al,c⟩ := turn x
  obtain ⟨T,t,inc⟩ := rb_saturate sym (ge_turn sym live neq loc d c)
  exact ⟨y,T,t,inc _ _ xy,al⟩

/-- Isolation is already forced before recovering the chart. -/
theorem ge_origin (sym : ∀ x y, Q x y → Q y x)
    (neq : e≠o) (shift : ge_shift Q e o) (loc : ge_axis Q e o)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) :
    Origin Q o := by
  obtain ⟨sh,test⟩ := (ge_shift_iff sym).mp shift
  have live := rb_shift_live sym sh
  have law := ge_local sym live neq loc
  exact ge_contact_origin sym neq sh law (ge_turns sym live neq loc turn)
    (ge_contact_off sym neq sh law test)

#print axioms ge_shift
#print axioms ge_shift_iff
#print axioms ge_turns
#print axioms ge_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
