import SymmetryCoreHalve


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

theorem sc_twice (Q : X → X → Prop) (e : X) :
    sc_run Q e (sx_next Q (sx_quiet Q e)) (fun M => Chain M M) :=
  fun _ first step => step _ _ first

theorem sc_square (rep : sc_repeat Q e o) :
    sc_read Q e o (fun M => Chain M M) := by
  intro a ra
  rcases rep a ra with eq|⟨M,N,m,h⟩
  · exact .inl eq
  refine .inr ⟨_,_,m,?_⟩
  intro U V l b
  exact (h U V l b).trans
    ⟨fun ⟨t,u,v,k,n,p,r⟩ => ⟨t,v,k,⟨u,n,p⟩,r⟩,fun ⟨t,v,k,⟨u,n,p⟩,r⟩ => ⟨t,u,v,k,n,p,r⟩⟩

theorem sc_cycle_of (st : Start Q e f o) (rep : rl_round Q e o) : sc_cycle Q e o := by
  have ne := sx_mark (sx_env_of st)
  exact ⟨_,_,sc_twice Q e,(sn_cycle st e e ne).mpr ⟨_,.inl rfl,fun _ => Iff.rfl⟩,
    fun x => (sn_cycle st e x ne).mp,sc_square (sc_repeat_of st rep)⟩

/-- No fixed period in the left side. Both returns are
    consequences of one synchronized recurrence. -/
theorem sc_recover :
    sc_base Q e o ∧ sc_cycle Q e o ↔ ∃ f, Start Q e f o ∧ rl_round Q e o := by
  constructor
  · rintro ⟨g,c⟩
    exact sc_short.mp ⟨g,sc_collapse g c⟩
  rintro ⟨_,st,rep⟩
  exact ⟨sc_base_of st,sc_cycle_of st rep⟩

def sc_datum (Q : X → X → Prop) :=
  ∃ e o, sc_base Q e o ∧ sc_cycle Q e o

theorem sc_previous : sc_datum Q ↔ sx_datum Q := by
  constructor
  · rintro ⟨e,o,g⟩
    obtain ⟨f,st,r⟩ := sc_recover.mp g
    exact ⟨e,o,sx_env_of st,sx_return_of st,r⟩
  rintro ⟨e,o,h,r,rep⟩
  obtain ⟨f,st⟩ := sx_recover h (sx_single h rep) r
  exact ⟨e,o,sc_recover.mpr ⟨f,st,rep⟩⟩

theorem sc_iff :
    sc_datum Q ↔ ∃ A : X → X → X → Prop, Equivalent Q (Links A) ∧ cl_datum A :=
  sc_previous.trans sx_iff

theorem sc_marked (st : Start Q e f o) :
    sc_cycle Q e o ↔ rl_round Q e o := by
  constructor
  · intro c
    obtain ⟨_,_,r⟩ := sc_recover.mp ⟨sc_base_of st,c⟩
    exact r
  exact sc_cycle_of st

theorem sc_joint (st : Start Q e f o) :
    let A := Dual Q e true
    let r := (sx_dual st).1
    sc_cycle Q e o ↔ (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response A e f x (n+n+1) (m+m) w :=
  (sc_marked st).trans (sx_products st)

#print axioms sc_twice
#print axioms sc_square
#print axioms sc_cycle_of
#print axioms sc_recover
#print axioms sc_datum
#print axioms sc_previous
#print axioms sc_iff
#print axioms sc_marked
#print axioms sc_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
