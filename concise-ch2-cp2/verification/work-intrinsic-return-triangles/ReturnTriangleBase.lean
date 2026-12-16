import ReturnSubplaneRecord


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

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {B₀ : Type} [Fld B₀]

/-- Signed homogeneous pairing on affine lifts. -/
def tg_form (s : Bool) (x y : Pt B₀) : B₀ :=
  match s with
  | true => 𝟙 + Concise.ClaudeModel.h x y
  | false => 𝟙 + -(Concise.ClaudeModel.h x y)

def tg_eta (s : Bool) (x y : Pt B₀) : B₀ :=
  tg_form s x y * (tg_form s x y)† * Fld.inv (tg_form s x x * tg_form s y y)

def tg_diag (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_form s x x * tg_form s y y * tg_form s z z

def tg_omega (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_form s x y * tg_form s y z * tg_form s z x * Fld.inv (tg_diag s x y z)

/-- The signed six-term determinant in row order, before normalization. -/
def tg_gram (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_diag s x y z + tg_form s x y * tg_form s y z * tg_form s z x +
    tg_form s x z * tg_form s y x * tg_form s z y +
    -(tg_form s x z * tg_form s y y * tg_form s z x) +
    -(tg_form s x y * tg_form s y x * tg_form s z z) +
    -(tg_form s x x * tg_form s y z * tg_form s z y)

def tg_det (s : Bool) (x y z : Pt B₀) : B₀ :=
  tg_gram s x y z * Fld.inv (tg_diag s x y z)

theorem tg_star (s : Bool) (x y : Pt B₀) : (tg_form s x y)† = tg_form s y x := by
  cases s <;> dsimp only [tg_form,Concise.ClaudeModel.h] <;> fring

theorem tg_left (s : Bool) (x : Pt B₀) : tg_form s po x = 𝟙 := by
  cases s <;> dsimp only [tg_form,po,Concise.ClaudeModel.h] <;> fring

theorem tg_right (s : Bool) (x : Pt B₀) : tg_form s x po = 𝟙 :=
  (tg_star s po x).symm.trans ((congrArg Fld.conj (tg_left s x)).trans cj1)

#print axioms tg_form
#print axioms tg_eta
#print axioms tg_diag
#print axioms tg_omega
#print axioms tg_gram
#print axioms tg_det
#print axioms tg_star
#print axioms tg_left
#print axioms tg_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
