import RHCalibrationClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine

/-- The three residue classes, with tables small enough for case analysis. -/
inductive F where
  | z | p | m
deriving DecidableEq

abbrev Pt := F × F

def neg : F → F
  | .z => .z
  | .p => .m
  | .m => .p

def plus : F → F → F
  | .z, b => b
  | .p, .z => .p
  | .p, .p => .m
  | .p, .m => .z
  | .m, .z => .m
  | .m, .p => .z
  | .m, .m => .p

def times : F → F → F
  | .z, _ => .z
  | .p, b => b
  | .m, b => neg b

def axis (a : F) : Pt := (a,.z)
def O : Pt := axis .z
def I : Pt := axis .p
def J : Pt := (.z,.p)
def D : Pt := (.p,.p)
def add (x y : Pt) : Pt := (plus x.1 y.1,plus x.2 y.2)
def scale (a : F) (x : Pt) : Pt := (times a x.1,times a x.2)
def dot (x y : Pt) := plus (times x.1 y.1) (times x.2 y.2)
def turn (x : Pt) : Pt := (neg x.2,x.1)

theorem zero_plus (a : F) : plus F.z a = a := rfl
theorem plus_zero (a : F) : plus a F.z = a := by cases a <;> rfl
theorem times_zero (a : F) : times a F.z = F.z := by cases a <;> rfl
theorem zero_add (x : Pt) : add O x = x := rfl
theorem add_zero (x : Pt) : add x O = x :=
  Prod.ext (plus_zero x.1) (plus_zero x.2)
theorem scale_zero (a : F) : scale a O = O := Prod.ext (times_zero a) (times_zero a)
theorem scale_i (a : F) : scale a I = axis a := by cases a <;> rfl
theorem dot_zero (x : Pt) : dot O x = F.z := rfl
theorem dot_i (x : Pt) : dot I x = x.1 := plus_zero x.1
theorem dot_j (x : Pt) : dot J x = x.2 := rfl
theorem double_back (x : Pt) : add x (add x x) = O := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> rfl
theorem plus_exchange (a b c d : F) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
theorem times_comm (a b : F) : times a b = times b a := by
  cases a <;> cases b <;> rfl
theorem times_dist (a b c : F) :
    times a (plus b c) = plus (times a b) (times a c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem times_exchange (a b c : F) : times a (times b c) = times b (times a c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem plus_congr {a b c d : F} (h : a=b) (j : c=d) : plus a c = plus b d :=
  (congrArg (fun i => plus i c) h).trans (congrArg (plus b) j)
theorem dot_comm (x y : Pt) : dot x y = dot y x :=
  plus_congr (times_comm x.1 y.1) (times_comm x.2 y.2)
theorem dot_add (k x y : Pt) :
    dot k (add x y) = plus (dot k x) (dot k y) :=
  (plus_congr (times_dist k.1 x.1 y.1) (times_dist k.2 x.2 y.2)).trans (plus_exchange _ _ _ _)
theorem dot_scale (k : Pt) (a : F) (x : Pt) :
    dot k (scale a x) = times a (dot k x) :=
  (plus_congr (times_exchange k.1 a x.1) (times_exchange k.2 a x.2)).trans (times_dist _ _ _).symm

/-- The norm vanishes only at the blank. A quarter-turn is perpendicular. -/
theorem anisotropic (x : Pt) : dot x x = F.z ↔ x = O := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem perpendicular (x : Pt) : dot x (turn x) = F.z := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem turn_zero (x : Pt) : turn x = O ↔ x = O := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

#print axioms F
#print axioms Pt
#print axioms neg
#print axioms plus
#print axioms times
#print axioms axis
#print axioms O
#print axioms I
#print axioms J
#print axioms D
#print axioms add
#print axioms scale
#print axioms dot
#print axioms turn
#print axioms zero_plus
#print axioms plus_zero
#print axioms times_zero
#print axioms zero_add
#print axioms add_zero
#print axioms scale_zero
#print axioms scale_i
#print axioms dot_zero
#print axioms dot_i
#print axioms dot_j
#print axioms double_back
#print axioms plus_exchange
#print axioms times_comm
#print axioms times_dist
#print axioms times_exchange
#print axioms plus_congr
#print axioms dot_comm
#print axioms dot_add
#print axioms dot_scale
#print axioms anisotropic
#print axioms perpendicular
#print axioms turn_zero
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
