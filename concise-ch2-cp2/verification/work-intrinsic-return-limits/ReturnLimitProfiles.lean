import ReturnLimitBase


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- At each stage there is a largest radial reading. All earlier readings
    persist and the next stage contains a reading strictly above them all.
    Ask whether one value, allowing the unit endpoint, reproduces the
    entire list of upper comparisons at once. -/
def lim_profile (Q : X → X → Prop) (e o : X) :=
  ∀ S : Nat → X → Prop,
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n, ∃ z, S n z ∧ ∀ w, S n w → NormTest Q e w z) →
    (∀ n z, S n z → S (n+1) z) →
    (∀ n, ∃ z, S (n+1) z ∧ ∀ w, S n w → ¬ NormTest Q e z w) →
    ∃ a, lub_cap Q e o a ∧ ∀ b, lub_cap Q e o b →
      (NormTest Q e a b ↔ ∀ n z, S n z → NormTest Q e z b)

def lim_table (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ lim_profile (Links K) e o

/-- A correspondence need not be functional. Pull back every name for
    every reading, and preserve all comparisons including the strict one. -/
theorem lim_forward (a : DistinctAxis Q e) (b : DistinctAxis R E)
    (d : Bridge Q R T) (g : T e E) (z : T o O)
    (h : lim_profile Q e o) : lim_profile R E O := by
  intro S read top keep grow
  let A := fun n x => ∃ y, T x y ∧ S n y
  have val : ∀ n x, A n x → ∃ u, Projective.quadrance Q e true o u x := by
    rintro n _ ⟨y,i,v⟩
    exact (lub_bridge_read a b d g z i).mpr (read n y v)
  have peak : ∀ n, ∃ x, A n x ∧ ∀ w, A n w → NormTest Q e w x := by
    intro n
    obtain ⟨y,t,ub⟩ := top n
    obtain ⟨x,i⟩ := d.right y
    refine ⟨x,⟨y,i,t⟩,?_⟩
    rintro _ ⟨v,j,u⟩
    exact (lub_bridge_norm a b d g j i).mpr (ub v u)
  have hold : ∀ n x, A n x → A (n+1) x := by
    rintro n x ⟨y,i,v⟩
    exact ⟨y,i,keep n y v⟩
  have up : ∀ n, ∃ x, A (n+1) x ∧ ∀ w, A n w → ¬ NormTest Q e x w := by
    intro n
    obtain ⟨y,t,lt⟩ := grow n
    obtain ⟨x,i⟩ := d.right y
    refine ⟨x,⟨y,i,t⟩,?_⟩
    rintro _ ⟨v,j,u⟩ le
    exact lt v u ((lub_bridge_norm a b d g i j).mp le)
  obtain ⟨l,cap,eq⟩ := h A val peak hold up
  obtain ⟨L,lL⟩ := d.left l
  refine ⟨L,(lub_bridge_cap a b d g z lL).mp cap,?_⟩
  intro B cb
  obtain ⟨r,rB⟩ := d.right B
  apply (lub_bridge_norm a b d g lL rB).symm.trans
  apply (eq r ((lub_bridge_cap a b d g z rB).mpr cb)).trans
  constructor
  · intro bound n y v
    obtain ⟨x,i⟩ := d.right y
    exact (lub_bridge_norm a b d g i rB).mp (bound n x ⟨y,i,v⟩)
  rintro bound n _ ⟨y,i,v⟩
  exact (lub_bridge_norm a b d g i rB).mpr (bound n y v)

#print axioms lim_profile
#print axioms lim_table
#print axioms lim_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
