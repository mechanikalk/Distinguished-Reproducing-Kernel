import NativePositiveSolution

/-! A script, table and question made of points. Separate relations
below this language compare it with Lean's numbered lists. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.PointCheck
open NativeIncidencePlane (Origin Radial Plus Numeral Both EitherBit)
open NativeClosureProof (Table Rule Question Proof)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}

abbrev Step (X : Type) := List X × X
abbrev Program (X : Type) := List (Step X)

def Same (Q : X → X → Prop) (e x y z : X) :=
  (x=y ∧ z=e) ∨ (x≠y ∧ Origin Q z)

def Contains (Q : X → X → Prop) (e f x : X) : List X → X → Prop
  | [], z => Origin Q z
  | y::ys, z => ∃ a b, Same Q e x y a ∧ Contains Q e f x ys b ∧ EitherBit Q e f a b z

def Covers (Q : X → X → Prop) (e f : X) (xs : List X) : List X → X → Prop
  | [], z => z=e
  | y::ys, z => ∃ a b, Contains Q e f y xs a ∧ Covers Q e f xs ys b ∧ Both Q e f a b z

def Locate (Q : X → X → Prop) (e f : X) : Program X → X → Step X → Prop
  | [], _, _ => False
  | a::t, k, r => (Origin Q k ∧ a=r) ∨
    ∃ j, Plus Q e f j e k ∧ Locate Q e f t j r

def Replay (Q : X → X → Prop) (e f : X) (T : Program X) : List X → List X → List X → Prop
  | xs, [], ys => xs=ys
  | xs, k::ks, ys => ∃ r, Locate Q e f T k r ∧ Covers Q e f xs r.1 e ∧
      Replay Q e f T (r.2::xs) ks ys

def Accept (Q : X → X → Prop) (e f : X) (T : Program X) (xs ys ks : List X) :=
  ∃ zs, Replay Q e f T xs ks zs ∧ Covers Q e f zs ys e

inductive Aligned {A B : Type} (R : A → B → Prop) : List A → List B → Prop where
  | nil : Aligned R [] []
  | cons {a b as bs} : R a b → Aligned R as bs → Aligned R (a::as) (b::bs)

def Coded (Q : X → X → Prop) (e f : X) := Aligned (Numeral Q e f)
def Line (Q : X → X → Prop) (e f : X) (r : Rule) (u : Step X) :=
  Coded Q e f r.1 u.1 ∧ Numeral Q e f r.2 u.2
def Encoded (Q : X → X → Prop) (e f : X) := Aligned (Line Q e f)

end Concise.NativeIncidenceDiagram.LocalBook.PointCheck
