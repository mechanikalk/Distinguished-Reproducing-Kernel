import RHLockCarrier

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:70 " *ᵣ " => TracePivot.mul

/-- Only conjugation can interchange two possible labels of the cube roots. -/
theorem orientation {F G : Four → Scalar w} (f : encodes F) (g : encodes G) :
    (∀ i, F i ≐ G i) ∨ (∀ i, F i ≐ G (four.bar i)) := by
  obtain ⟨fz,fu,fi,fc,_,fb,_⟩ := f
  obtain ⟨gz,gu,_,gc,_,gb,_⟩ := g
  have z := chain fz (rev gz)
  have u := chain fu (rev gu)
  have hit := (fc (F .a)).mpr ⟨.a,refl _⟩
  obtain ⟨j,h⟩ := (gc _).mp hit
  have bar := chain (fb .a) (chain (conjugate_congr h) (rev (gb j)))
  cases j with
  | z => cases (fi .a .z).mp (chain h (rev z))
  | u => cases (fi .a .u).mp (chain h (rev u))
  | a =>
    left
    intro i
    cases i with
    | z => exact z
    | u => exact u
    | a => exact h
    | b => exact bar
  | b =>
    right
    intro i
    cases i with
    | z => exact z
    | u => exact u
    | a => exact h
    | b => exact bar

/-- Given the inherited multiplication, even the new addition is forced
    by the field laws. An inverse of one suffices in this argument. -/
theorem only_addition (plus : Four → Four → Four)
    (zero : ∀ x, plus x .z = x)
    (comm : ∀ x y, plus x y = plus y x)
    (cancel : ∀ x y t, plus x y = plus x t → y = t)
    (neg : ∃ x, plus .u x = .z)
    (dist : ∀ x y t, fourMul x (plus y t) = plus (fourMul x y) (fourMul x t)) :
    ∀ x y, plus x y = fourAdd x y := by
  obtain ⟨r,hr⟩ := neg
  have scale (x : Four) : plus x (fourMul x r) = Four.z := by
    have h := Eq.trans (dist x .u r).symm (congrArg (fourMul x) hr)
    cases x <;> exact h
  have self : fourMul r r = Four.u :=
    cancel r _ _ ((scale r).trans (hr.symm.trans (comm .u r)))
  have ru : r = Four.u := by cases r <;> first | rfl | cases self
  have twice (x : Four) : plus x x = Four.z := by
    have h := (congrArg (fun y => plus x (fourMul x y)) ru).symm.trans (scale x)
    cases x <;> exact h
  have zz (x : Four) : plus .z x = x := (comm _ _).trans (zero x)
  have different (x y : Four) (nx : x ≠ .z) (ny : y ≠ .z) (ne : x ≠ y) :
      plus x y ≠ .z ∧ plus x y ≠ x ∧ plus x y ≠ y := by
    refine ⟨fun h => ne (cancel x _ _ ((twice x).trans h.symm)),
      fun h => ny (cancel x _ _ (h.trans (zero x).symm)),?_⟩
    exact fun h => nx (cancel y _ _ ((comm y x).trans (h.trans (zero y).symm)))
  intro x y
  have other : ∀ t, t ≠ .z → t ≠ x → t ≠ y → x ≠ .z → y ≠ .z → x ≠ y →
      t = fourAdd x y := by
    intro t n h g p q e
    cases x <;> cases y <;> cases t <;> first
      | rfl
      | exact (p rfl).elim
      | exact (q rfl).elim
      | exact (e rfl).elim
      | exact (n rfl).elim
      | exact (h rfl).elim
      | exact (g rfl).elim
  have final (p : x ≠ .z) (q : y ≠ .z) (e : x ≠ y) : plus x y = fourAdd x y := by
    obtain ⟨n,h,g⟩ := different x y p q e
    exact other _ n h g p q e
  cases x <;> cases y <;> first
    | exact zero _
    | exact zz _
    | exact twice _
    | exact final (fun h => (by cases h)) (fun h => (by cases h)) (fun h => (by cases h))

#print axioms orientation
#print axioms only_addition
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
