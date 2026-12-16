import PolarEntry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

/-- The two equations tested on the recovered axis, in scalar-code equality. -/
def ordered_phase (p : Spine Q e f o) (a : Sc) :=
  eqc (polar_code_star p a) (polar_code_neg p a) ∧
  eqc (polar_code_mul p a a) (polar_code_neg p (polar_code_one Q e))

def ordered_h (p : Spine Q e f o) (x y : Sc × Sc) :=
  polar_code_add p (polar_code_mul p x.1 (polar_code_star p y.1))
    (polar_code_mul p x.2 (polar_code_star p y.2))

def ordered_scale (p : Spine Q e f o) (a : Sc) (v : Sc × Sc) :=
  (polar_code_mul p a v.1,polar_code_mul p a v.2)

def ordered_eq2 (x y : Sc × Sc) := eqc x.1 y.1 ∧ eqc x.2 y.2

def ordered_eq3 (x y : Sc × Sc × Sc) := eqc x.1 y.1 ∧ ordered_eq2 x.2 y.2

def ordered_boost (p : Spine Q e f o) (v : Sc × Sc) (x : Sc × Sc × Sc) :=
  (ordered_h p x.2 v,ordered_scale p x.1 v)

def ordered_compact (p : Spine Q e f o) (v : Sc × Sc) (x : Sc × Sc × Sc) :=
  (polar_code_neg p (ordered_h p x.2 v),ordered_scale p x.1 v)

def ordered_act (p : Spine Q e f o) (a : Sc) (x : Sc × Sc × Sc) :=
  (polar_code_mul p a x.1,ordered_scale p a x.2)

/-- A single direction map has to work in both identities and
    for every order of the spatial inputs. -/
def ordered_products (p : Spine Q e f o) (d : Sc × Sc → Sc × Sc) :=
  let B := ordered_boost p
  let C := ordered_compact p
  let M := ordered_act p (polar_code_neg p (polar_code_one Q e))
  (∀ v w x, ordered_eq3 (C (d v) (B w x)) (B v (C (d w) x))) ∧
  (∀ v w x, ordered_eq3 (C (d v) (C (d w) x)) (M (B v (B w x))))

#print axioms ordered_phase
#print axioms ordered_h
#print axioms ordered_scale
#print axioms ordered_eq2
#print axioms ordered_eq3
#print axioms ordered_boost
#print axioms ordered_compact
#print axioms ordered_act
#print axioms ordered_products
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
