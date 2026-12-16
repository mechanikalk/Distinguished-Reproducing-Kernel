import ReturnLimitRecord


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

/-- Two consecutive displacements by the same point. -/
def dy_mid (Q : X → X → Prop) (e a b m : X) :=
  ∃ d, Projective.plus Q e a d m ∧ Projective.plus Q e m d b

def dy_step (Q : X → X → Prop) (e a b u v : X) :=
  ∃ m, dy_mid Q e a b m ∧ ((u=a ∧ v=m) ∨ (u=m ∧ v=b))

def dy_in (Q : X → X → Prop) (e a b x : X) :=
  NormTest Q e a x ∧ NormTest Q e x b

/-- The numbered path is used to compare the intrinsic test with
    the earlier increasing sequences. Values are graphs throughout. -/
def dy_path (Q : X → X → Prop) (e o : X) (D : Nat → X → X → Prop) :=
  D 0 o e ∧ (∀ n, ∃ a b, D n a b ∧ ∀ u v, D n u v → u=a ∧ v=b) ∧
  ∀ n a b u v, D n a b → D (n+1) u v → dy_step Q e a b u v

def dy_meets (Q : X → X → Prop) (e : X) (D : Nat → X → X → Prop) (x : X) :=
  ∀ n a b, D n a b → dy_in Q e a b x

def dy_full (Q : X → X → Prop) (e o : X) :=
  ∀ D : Nat → X → X → Prop, dy_path Q e o D →
    ∃ x, dy_meets Q e D x ∧ ∀ y, dy_meets Q e D y → y=x

#print axioms dy_mid
#print axioms dy_step
#print axioms dy_in
#print axioms dy_path
#print axioms dy_meets
#print axioms dy_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
