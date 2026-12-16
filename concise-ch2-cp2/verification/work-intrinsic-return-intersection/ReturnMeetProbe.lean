import ReturnMeetBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- The selected trial extends to all pairs before any growth law. -/
theorem mt_every (g : co_stage Q e o) (d : Bridge Q Q D)
    (t : co_trials Q e o D) (m : sc_pair Q M N) : rs_natural Q D M := by
  obtain ⟨_,step⟩ := g.2.2.1
  have ne := ex_live_e g.1 step
  have neq : e≠o := fun eq => ne (eq.symm ▸ g.2.1)
  have ax := co_axis t
  have out := co_outside g.1 t neq
  obtain ⟨a,ea⟩ := m.1.1 e
  have ra := co_radial ax neq (m.1.aligned ea)
  obtain ⟨H,J,_,_,p,w,_,_,_,c⟩ := (t _ ra).resolve_left
    (fun eq => ne ((sc_origin m ea).mpr (eq.symm ▸ g.2.1)))
  obtain ⟨W,r,ha⟩ := co_trace p w
  have l : rs_natural Q D H := by
    intro x y i j k xi xy yk ij
    exact co_natural g.1 (g.2.1) ne ax out g.2.2.2.1 d p c xi xy yk ij
  have u := sc_pair_run r p
  intro x y i j k xi xy yk ij
  exact rs_transfer d u (fun xy xz => ge_determined g.1
    (fun _ q => (ax _ q).imp id And.left) (fun _ => co_radial ax neq)
    out m u ea ha (fun _ => Iff.rfl) xy xz) (co_iterate d p l r) xi xy yk ij

theorem mt_probes (g : co_stage Q e o) (d : Bridge Q Q D)
    (t : co_trials Q e o D) : sc_turn Q D := by
  refine ⟨d.left,d.right,?_⟩
  intro x y u v xu yv M N m
  obtain ⟨a,ya⟩ := m.1.1 y
  obtain ⟨b,vb⟩ := m.1.1 v
  obtain ⟨c,ac⟩ := d.left a
  have row := mt_every g d t m yv ya ac vb
  have move : Q u c ↔ Q u b :=
    ⟨fun r => g.1 _ _ ((row u).mp (g.1 _ _ r)),fun r => g.1 _ _ ((row u).mpr (g.1 _ _ r))⟩
  exact (rb_hit g.1 m ya x).trans ((d.edge xu ac).trans (move.trans (rb_hit g.1 m vb u).symm))

#print axioms mt_every
#print axioms mt_probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
