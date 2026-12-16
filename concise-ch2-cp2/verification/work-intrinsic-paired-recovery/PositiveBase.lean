import OrderedEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open NativeIncidencePlane (Power)

/-- Positive finite mixtures of unaltered two-step comparison products.
    Pointwise addition and norm weighting use the recovered incidence operations. -/
def positive_mix (K : X → X → X → Prop) (e f : X) (L : X → X → X → Prop) :=
  let Q := Links K
  ∀ P : (X → X → X → Prop) → Prop,
    (∀ z, P (fun x y t => ∃ a b, K x z a ∧ K z y b ∧ Times Q e f a b t)) →
    (∀ A B, P A → P B → P (fun x y t => ∃ a b, A x y a ∧ B x y b ∧ Plus Q e f a b t)) →
    (∀ w A, SquareValue Q e f w → P A → P (fun x y t => ∃ a, A x y a ∧ Times Q e f w a t)) →
    P L

def positive_return (K : X → X → X → Prop) (e f : X) :=
  ∃ L, positive_mix K e f L ∧ Agree K L

/-- Require the same mixture on just the four indicated cells. -/
def positive_four (K : X → X → X → Prop) (e f o : X) :=
  ∃ m L d, Plus (Links K) e f e m o ∧ positive_mix K e f L ∧
    L o o e ∧ L o e e ∧ L o m e ∧ L e e d ∧ K e e d

#print axioms positive_mix
#print axioms positive_return
#print axioms positive_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
