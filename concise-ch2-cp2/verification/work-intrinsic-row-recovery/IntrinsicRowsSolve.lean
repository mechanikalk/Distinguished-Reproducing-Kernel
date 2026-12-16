import IntrinsicRowsSpace
import IntrinsicRowsCarry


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

/-- The state of rows carries an exact solution. Both coordinates
    are values read on the given axis. -/
theorem ir_construct (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ D, sc_turn Q D ∧
      let R := ir_graph Q D e
      let G := fun x (p : ir_space Q D e) => ir_coord Q D e x p.val
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧
      (∀ x y p q, G x p → G y q → (SameRow Q x y ↔ p=q)) ∧
      ∃ E O, G e E ∧ G o O ∧ sc_base R E O ∧ sc_cycle R E O := by
  obtain ⟨D,m,cov,eq⟩ := ir_names g c
  have d := ir_bridge g.1 cov eq
  have sep := ir_unique g.1 cov eq
  obtain ⟨E,de⟩ := d.left e
  obtain ⟨O,do'⟩ := d.left o
  refine ⟨D,m,d,sep,?_,E,O,de,do',ir_descend d de do' sep g c⟩
  intro x y p q xp yq
  exact (ir_push_row d xp yq).trans ⟨sep p q,fun h => h ▸ fun _ => Iff.rfl⟩

/-- No quotient, selected row representatives, field, or
    separation assumption on the input names. -/
theorem ir_solve (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
      Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ G e E ∧ G o O ∧
      Start R E F O ∧ rl_round R E O := by
  obtain ⟨D,_,d,sep,_,E,O,de,do',b,cycle⟩ := ir_construct g c
  obtain ⟨F,st,rep⟩ := sc_recover.mp ⟨b,cycle⟩
  exact ⟨ir_space Q D e,_,_,E,F,O,d,sep,de,do',st,rep⟩

theorem ir_iff :
    ir_base Q e o ∧ sc_cycle Q e o ↔ DistinctAxis Q e ∧
      ∃ (Y : Type) (R : Y → Y → Prop) (G : X → Y → Prop) (E F O : Y),
        Bridge Q R G ∧ (∀ p q, SameRow R p q → p=q) ∧ G e E ∧ G o O ∧
        Start R E F O ∧ rl_round R E O := by
  constructor
  · rintro ⟨g,c⟩
    exact ⟨ir_distinct g (ir_shorten g c).2,ir_solve g c⟩
  rintro ⟨p,Y,R,G,E,F,O,d,_,de,do',st,rep⟩
  have h := (ir_relax.mp (sc_base_of st)).2
  exact ⟨ir_base_map d.flip de do' h,ir_cycle_map d.flip de do' p h (sc_cycle_of st rep)⟩

#print axioms ir_construct
#print axioms ir_solve
#print axioms ir_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
