import ReturnScalarContact
import ReturnScalarNormalize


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

theorem cx_contacts (s : Start Q e f o) (t : Start R E F O)
    (m : cx_line Q e f R E F T) : cx_unmarked Q e f R E F T := by
  have p := s.1.spine
  have q := t.1.spine
  refine ⟨m.1,m.2.1,m.2.2.1,m.2.2.2.1,?_⟩
  intro x y a b xa yb
  obtain ⟨z,az,yz⟩ := cx_mirror p (m.1 yb).1
  obtain ⟨w,zw⟩ := m.2.1 z az
  have bw := (m.2.2.2.1 yb zw (cx_line_zero p q m)).mp yz
  have zy := (Seed.moves p.incidence p.moves).commute p.origin yz
  have wb := (Seed.moves q.incidence q.moves).commute q.origin bw
  exact (cx_reciprocal s (m.1 xa).1.1 az zy).symm.trans
    ((m.2.2.2.2 xa zw).trans (cx_reciprocal t (m.1 xa).2.1 (m.1 zw).2 wb))

/-- On the fixed line, additive incidence comparison forces either an
    arithmetic isomorphism or its global negative. -/
theorem cx_sign (s : Start Q e f o) (t : Start R E F O)
    (m : cx_line Q e f R E F T) :
    cx_fixed Q e f R E F T ∨ cx_fixed Q e f R E F (cx_negative R E F O T) :=
  cx_normalize_sign s t (cx_contacts s t m)

theorem cx_line_iff (s : Start Q e f o) (t : Start R E F O) :
    (∃ T, cx_fixed Q e f R E F T) ↔ ∃ T, cx_line Q e f R E F T :=
  ⟨fun ⟨T,m⟩ => ⟨T,cx_line_of s t m⟩,
    fun ⟨_,m⟩ => cx_normalize s t (cx_contacts s t m)⟩

#print axioms cx_contacts
#print axioms cx_sign
#print axioms cx_line_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
