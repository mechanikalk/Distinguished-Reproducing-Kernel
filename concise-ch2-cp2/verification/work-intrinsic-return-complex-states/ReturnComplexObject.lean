import ReturnComplexFaceRecord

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- The two presentations of a single return structure, compared
    entry by entry so no quotient or function equality is needed. -/
def cs_object (K U : X → X → X → Prop) := Agree U K ∨ Agree U (cs_face_other K)

theorem cs_present {U : X → X → X → Prop} (p : rf_solution Q e K L) :
    (cs_object K U ↔ Agree U K ∨ Agree U L) ∧
    (cs_object L U ↔ Agree U K ∨ Agree U L) := by
  obtain ⟨kl,lk⟩ := cs_face_independent p
  have a : Agree U (cs_face_other K) ↔ Agree U L :=
    ⟨fun t x y z => (t x y z).trans (kl x y z),
     fun t x y z => (t x y z).trans (kl x y z).symm⟩
  have b : Agree U (cs_face_other L) ↔ Agree U K :=
    ⟨fun t x y z => (t x y z).trans (lk x y z),
     fun t x y z => (t x y z).trans (lk x y z).symm⟩
  exact ⟨or_congr Iff.rfl a,
    ⟨fun w => w.elim Or.inr (fun t => Or.inl (b.mp t)),
     fun w => w.elim (fun t => Or.inr (b.mpr t)) Or.inl⟩⟩

/-- The same object is recovered from either face. The pole test
    recovers the orientation and either face recovers the same unit. -/
theorem cs_object_read (p : rf_solution Q e K L) (U : X → X → X → Prop) :
    (cs_object K U ↔ cs_object L U) ∧
    (cs_object K U ∧ ¬ Pole U ↔ Agree U K) ∧
    (cs_object K U ∧ Pole U ↔ Agree U L) ∧
    (cs_object K U → ∀ i, (∃ o, ConstantRow U o i) ↔ i=e) := by
  obtain ⟨a,b⟩ := cs_present (U:=U) p
  obtain ⟨k,l,no,yes⟩ := cs_face_unit p
  refine ⟨a.trans b.symm,⟨?_,fun u => ⟨a.mpr (.inl u),fun t => no (u.pole.mp t)⟩⟩,
    ⟨?_,fun u => ⟨a.mpr (.inr u),u.pole.mpr yes⟩⟩,?_⟩
  · exact fun w => (a.mp w.1).resolve_right (fun u => w.2 (u.pole.mpr yes))
  · exact fun w => (a.mp w.1).resolve_left (fun u => no (u.pole.mp w.2))
  intro w i
  rcases a.mp w with u|u
  · exact (exists_congr fun o => u.row o i).trans (k i)
  exact (exists_congr fun o => u.row o i).trans (l i)

/-- Every eligible presentation yields the same object when turned. -/
theorem cs_object_turn (v : cs_face_valid K) (U : X → X → X → Prop) :
    cs_object K U ↔ cs_object (cs_face_other K) U := by
  obtain ⟨_,_,_,_,e,⟨p,_⟩|⟨p,_⟩⟩ := cs_face_cycle v
  · exact (cs_object_read p U).1
  exact (cs_object_read p U).1.symm

#print axioms cs_object
#print axioms cs_present
#print axioms cs_object_read
#print axioms cs_object_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
