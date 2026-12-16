import CrossEntry

/- Nonnegative fractions used for finite, certified searches. Fractions
are compared by cross multiplication and need no choice of normal form. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

def Fr := {p : Nat × Nat // 0 < p.2}
def rat (n d : Nat) (p : 0 < d) : Fr := ⟨(n,d),p⟩
def Fr.num (x : Fr) := x.val.1
def Fr.den (x : Fr) := x.val.2
theorem Fr.pos (x : Fr) : 0 < x.den := x.property
def Fr.le (x y : Fr) := x.num * y.den ≤ y.num * x.den
def Fr.mul (x y : Fr) : Fr :=
  rat (x.num*y.num) (x.den*y.den) (Nat.mul_pos x.pos y.pos)
def Fr.sub (x y : Fr) : Fr :=
  rat (x.num*y.den - y.num*x.den) (x.den*y.den) (Nat.mul_pos x.pos y.pos)
def Fr.cube (x : Fr) : Fr := (x.mul x).mul x
def Fr.code (x : Fr) : GaussianCode := Seed.Root.realCode x.num x.den

def one : Fr := rat 1 1 (Nat.succ_pos _)
def lo : Fr := rat 1 2 (Nat.succ_pos _)
def hi : Fr := rat 3 4 (Nat.succ_pos _)
def weight (b : Nat) : Nat := if b=0 then 6 else if b=1 then 9 else 10
def coef (b : Nat) : Fr := rat (weight b) 36 (Nat.succ_pos _)
def step (b : Nat) (u : Fr) : Fr := (one.sub ((coef b).mul u)).cube
def walk (w : List Nat) (u : Fr) : Fr := List.foldr step u w
def inside (u : Fr) := lo.le u ∧ u.le hi
def spans (a b u : Fr) := (a.le u ∧ u.le b) ∨ (b.le u ∧ u.le a)

#print axioms Fr
#print axioms rat
#print axioms Fr.num
#print axioms Fr.den
#print axioms Fr.pos
#print axioms Fr.le
#print axioms Fr.mul
#print axioms Fr.sub
#print axioms Fr.cube
#print axioms Fr.code
#print axioms one
#print axioms lo
#print axioms hi
#print axioms weight
#print axioms coef
#print axioms step
#print axioms walk
#print axioms inside
#print axioms spans
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
