import ReturnMidReindex
import ReturnMidCommon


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

variable {R S T U V : X → X → Prop}


theorem mi_chain (Q M U : X → X → Prop) (x y : X) :
    ProbeHit (ProbeHit Q M) U x y ↔ ProbeHit Q (Chain U M) x y :=
  ⟨fun ⟨z,yz,w,zw,xw⟩ => ⟨w,⟨z,yz,zw⟩,xw⟩,
    fun ⟨w,⟨z,yz,zw⟩,xw⟩ => ⟨z,yz,w,zw,xw⟩⟩

theorem mi_undo (sym : ∀ x y, Q x y → Q y x) (m : sc_pair Q M N) (U : X → X → Prop)
    (x y : X) : ProbeHit (ProbeHit Q M) (Chain U (Reverse M)) x y ↔ ProbeHit Q U x y := by
  constructor
  · rintro ⟨z,⟨a,ya,za⟩,h⟩
    exact ⟨a,ya,(mi_read sym m za).mp h⟩
  rintro ⟨a,ya,xa⟩
  obtain ⟨z,za⟩ := m.1.2.1 a
  exact ⟨z,⟨a,ya,za⟩,a,za,xa⟩

theorem mi_turns (st : Start Q e f o) (m : sc_pair Q M N) :
    sc_turn (ProbeHit Q M) D ↔ sc_turn Q D := by
  have sym := (sx_env_of st).1
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    intro x y u v xu yv U V t
    have k := (mi_pairs st m).mpr (sc_join t (ro_inverse m))
    exact (mi_undo sym m U x y).symm.trans ((h.2.2 xu yv _ _ k).trans (mi_undo sym m U u v))
  intro h
  refine ⟨h.1,h.2.1,?_⟩
  intro x y u v xu yv U V t
  have k := sc_join ((mi_pairs st m).mp t) m
  exact (mi_chain Q M U x y).trans ((h.2.2 xu yv _ _ k).trans (mi_chain Q M U u v).symm)

theorem mi_shared (st : Start Q e f o) (m : sc_pair Q M N) :
    (∀ U V, sc_pair (ProbeHit Q M) U V ↔ sc_pair Q U V) ∧
    (∀ D, sc_turn (ProbeHit Q M) D ↔ sc_turn Q D) ∧
    (∀ x y z, IntrinsicSum (ProbeHit Q M) x y z ↔ IntrinsicSum Q x y z) ∧
    ∀ x, mi_grow (ProbeHit Q M) x ↔ mi_grow Q x := by
  have sym := (sx_env_of st).1
  refine ⟨fun _ _ => mi_pairs st m,fun _ => mi_turns st m,
    fun _ _ _ => mi_sum sym m,?_⟩
  intro x
  have reach (y : X) :
      (∃ D, sc_pair (ProbeHit Q M) D D ∧ D x y) ↔ ∃ D, sc_pair Q D D ∧ D x y :=
    exists_congr fun _ => and_congr (mi_pairs st m) Iff.rfl
  constructor
  · intro h A b i g
    obtain ⟨T,z,y,t,xz,zy,ay,fresh⟩ := h A b i (fun v l => (reach v).mpr (g v l))
    exact ⟨T,z,y,(mi_pairs st m).mp t,xz,zy,ay,fun w a row =>
      fresh w a ((mi_rows sym m).mpr row)⟩
  intro h A b i g
  obtain ⟨T,z,y,t,xz,zy,ay,fresh⟩ := h A b i (fun v l => (reach v).mp (g v l))
  exact ⟨T,z,y,(mi_pairs st m).mpr t,xz,zy,ay,fun w a row =>
    fresh w a ((mi_rows sym m).mp row)⟩

#print axioms mi_chain
#print axioms mi_undo
#print axioms mi_turns
#print axioms mi_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
