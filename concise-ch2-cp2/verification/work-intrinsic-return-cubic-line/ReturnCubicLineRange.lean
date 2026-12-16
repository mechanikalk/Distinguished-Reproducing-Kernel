import ReturnCubicLineSecond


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

variable {S : Nat → X → Prop}

/-- The inputs and their reading all occur in one finite state. -/
def cu_read (K : X → X → X → Prop) (S : Nat → X → Prop) (d : X) :=
  ∃ n x y, S n x ∧ S n y ∧ S n d ∧ K x y d

theorem cu_observed (j : cu_history K L e f o S) (d : X) :
    cu_read K S d ↔ ∃ x y, K x y d := by
  constructor
  · rintro ⟨_,x,y,_,_,_,v⟩
    exact ⟨x,y,v⟩
  rintro ⟨x,y,v⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := j
  obtain ⟨m,p⟩ := cover _ (Release.insert x (Release.insert y (Release.single d)))
  have atM := p m (Nat.le_refl m)
  exact ⟨m,x,y,atM x (.inr rfl),atM y (.inl (.inr rfl)),atM d (.inl (.inl rfl)),v⟩

/-- Every compact scalar reading can be made at a finite stage.
    Exactly the cubes are such readings. -/
theorem cu_image (j : cu_history K L e f o S) (d : X) :
    cu_read K S d ↔ ∃ x y, Times (Links K) e f x x y ∧ Times (Links K) e f y x d := by
  have k := (geometry j.1).2.2.2
  refine (cu_observed j d).trans (Iff.trans ?_ (cb_range j.1.spine d))
  exact ⟨fun ⟨x,y,g⟩ => ⟨x,y,(k _ _ _).mp g⟩,fun ⟨x,y,g⟩ => ⟨x,y,(k _ _ _).mpr g⟩⟩

theorem cu_all (j : cu_history K L e f o S) :
    (∀ d, Radial (Links K) e d → cu_read K S d) ↔
    ∀ d, Radial (Links K) e d →
      ∃ x y, Times (Links K) e f x x y ∧ Times (Links K) e f y x d :=
  ⟨fun a d r => (cu_image j d).mp (a d r),fun a d r => (cu_image j d).mpr (a d r)⟩

theorem cu_double (j : cu_history K L e f o S) :
    ∃ d, Plus (Links K) e f e e d ∧ cb_constructible (Links K) e f o d ∧
      (∃ m, ∀ n, m ≤ n → S n d) ∧ (cu_read K S d ↔ cb_target K e) := by
  have p := j.1.spine
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨d,add⟩ := op.sum_exists p.origin re re
  refine ⟨d,add,cb_add cb_one cb_one add,?_,(cu_observed j d).trans ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := j
    obtain ⟨m,p⟩ := cover _ (Release.single d)
    exact ⟨m,fun n le => p n le d rfl⟩
  have eq := p.incidence.projective_plus p.moves e e
  constructor
  · exact fun ⟨x,y,k⟩ => ⟨x,y,d,(eq d).mpr add,k⟩
  rintro ⟨x,y,u,a,k⟩
  exact ⟨x,y,(op.single p.origin ((eq u).mp a) add) ▸ k⟩

#print axioms cu_read
#print axioms cu_observed
#print axioms cu_image
#print axioms cu_all
#print axioms cu_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
