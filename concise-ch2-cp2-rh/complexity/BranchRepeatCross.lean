import BranchRepeatFiber

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The two-sided return is the same entrywise operation as a
    paired reading crossed back and read through the fixed probe. -/
theorem branch_repeat_cross (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    ∀ S, SameViews Q S → ∀ U, named U →
      equal (tie S U) (ReadThrough Q S (unpack U)) := by
  intro equal opposite cross paired blank named unpack tie
  intro S s U u
  rcases u with live|no
  · have pair := (branch_paired_reading w ee back face sq miss U live).2.2.1
    have flip := branch_commute w ee live (views_product w.1 s live)
    have change := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) pair
    exact fun x y => (flip x y).trans ((views_associate s live live w.1 x y).trans (change x y).symm)
  intro i j
  constructor
  · rintro ⟨_,_,k,_,p⟩
    exact (no k j p).elim
  rintro ⟨_,_,_,_,_,_,k,_,p⟩
  exact (no k j p).elim

#print axioms branch_repeat_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
