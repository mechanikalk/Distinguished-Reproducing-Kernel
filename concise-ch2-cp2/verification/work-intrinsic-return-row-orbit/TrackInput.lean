import CoordReturn
import ReturnOrderCounting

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

/-- The next positive row y satisfies y^4 = x d. -/
def trq_move (Q : X → X → Prop) (e o d x y : X) :=
  ro_positive Q e o x ∧ ro_positive Q e o y ∧
    ∃ a b, cq_cube Q e o y a ∧ am_mul Q e o y a b ∧ am_mul Q e o x d b

/-- All names between the unit and d inclusive on the fixed line. -/
def tr_band (Q : X → X → Prop) (e o d x : X) :=
  ro_positive Q e o x ∧ (¬ ro_less Q e o x e) ∧ ¬ ro_less Q e o d x

def trq_orbit (Q : X → X → Prop) (e o d x : X) :=
  ∀ S : X → Prop, (∀ a, SameRow Q a e → S a) →
    (∀ a b, S a → trq_move Q e o d a b → S b) → S x

def tr_marks (Q : X → X → Prop) (e o : X) :=
  ∀ a, ro_positive Q e o a → ∃ n, rc_count Q e o n ∧ ro_less Q e o a n

def tr_free (Q : X → X → Prop) (e o : X) :=
  ¬ ∃ b, cq_upper Q e o (rc_count Q e o) b

#print axioms trq_move
#print axioms tr_band
#print axioms trq_orbit
#print axioms tr_marks
#print axioms tr_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
