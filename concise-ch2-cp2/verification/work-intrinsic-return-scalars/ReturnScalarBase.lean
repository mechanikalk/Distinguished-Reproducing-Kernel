import ReturnTurnRecord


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

/-- A total correspondence on the two indicated domains. Only addition
    and multiplication are tested. Functionality and units are conclusions. -/
def cx_ring (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (U : X → Prop) (V : Y → Prop) (T : X → Y → Prop) :=
  (∀ {x y}, T x y → U x ∧ V y) ∧
  (∀ x, U x → ∃ y, T x y) ∧ (∀ y, V y → ∃ x, T x y) ∧
  ir_carry T (Plus Q e f) (Plus R E F) ∧ ir_carry T (Times Q e f) (Times R E F)

def cx_fixed (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  cx_ring Q e f R E F (fun x => Adjoint Q e f x x) (fun y => Adjoint R E F y y) T

def cx_field (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) :=
  cx_ring Q e f R E F (Radial Q e) (Radial R E) T ∧
  ∀ {x y a b}, T x a → T y b → (Adjoint Q e f x y ↔ Adjoint R E F a b)

theorem cx_reverse (m : cx_ring Q e f R E F U V T) :
    cx_ring R E F Q e f V U (Reverse T) :=
  ⟨fun h => (m.1 h).symm,m.2.2.1,m.2.1,
    fun a b c => (m.2.2.2.1 a b c).symm,fun a b c => (m.2.2.2.2 a b c).symm⟩

theorem cx_flip (m : cx_field Q e f R E F T) :
    cx_field R E F Q e f (Reverse T) :=
  ⟨cx_reverse m.1,fun a b => (m.2 a b).symm⟩

theorem cx_restrict (m : cx_field Q e f R E F T) :
    ∃ S, cx_fixed Q e f R E F S := by
  refine ⟨fun x y => T x y ∧ Adjoint Q e f x x,
    fun h => ⟨h.2,(m.2 h.1 h.1).mp h.2⟩,?_,?_,
    fun a b c => m.1.2.2.2.1 a.1 b.1 c.1,fun a b c => m.1.2.2.2.2 a.1 b.1 c.1⟩
  · intro x h
    obtain ⟨y,r⟩ := m.1.2.1 x h.1
    exact ⟨y,r,h⟩
  intro y h
  obtain ⟨x,r⟩ := m.1.2.2.1 y h.1
  exact ⟨x,r,(m.2 r r).mpr h⟩

#print axioms cx_ring
#print axioms cx_fixed
#print axioms cx_field
#print axioms cx_reverse
#print axioms cx_flip
#print axioms cx_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
