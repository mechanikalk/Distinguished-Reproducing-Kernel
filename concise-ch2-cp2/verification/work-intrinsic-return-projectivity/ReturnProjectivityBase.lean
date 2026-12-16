import ReturnDirectionFixed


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

/-- Preserve all incidence readings obtained by dilating the second
    point. The two relations on names need only cover both slots. -/
def pj_pair (Q M N : X → X → Prop) :=
  Covers M ∧ Covers N ∧ ∀ {x y u v}, M x u → N y v → SameProbes Q x y u v

def pj_fixes (Q M : X → X → Prop) (x : X) :=
  ∃ u, M x u ∧ Aligned Q x u

/-- Three distinct fixed directions force all directions to be fixed. -/
def pj_three (Q : X → X → Prop) :=
  ∀ M N, pj_pair Q M N → ∀ x y z,
    ¬ Origin Q x → ¬ Origin Q y → ¬ Origin Q z →
    ¬ Aligned Q x y → ¬ Aligned Q x z → ¬ Aligned Q y z →
    pj_fixes Q M x → pj_fixes Q M y → pj_fixes Q M z →
    ∀ w, pj_fixes Q M w

/-- Every such motion has a fixed direction. -/
def pj_one (Q : X → X → Prop) :=
  ∀ M N, pj_pair Q M N → dr_invariant Q M

theorem pj_read (p : Spine Q e f o) (m : pj_pair Q M N)
    (mx : M x u) (ny : N y v) (xy : Projective.pairing Q e x y a) :
    Projective.pairing Q e u v a :=
  (probe_pair p (m.2.2 mx ny) _).mp xy

#print axioms pj_pair
#print axioms pj_fixes
#print axioms pj_three
#print axioms pj_one
#print axioms pj_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
