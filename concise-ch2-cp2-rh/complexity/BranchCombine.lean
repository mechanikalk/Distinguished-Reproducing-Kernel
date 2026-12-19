import BranchRepeatable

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

/-- Generate a whole operation on the prohibitions. At one remaining
    split, take any unit contact of the parent. At each preceding
    split compose the two operations on the actual children. No
    answer or witness is supplied to this construction. -/
theorem branch_combine (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let combines := fun m R W =>
      ∀ H : X → (X → X → Prop) → ((X → Prop) → X → X → Prop) → Prop,
        (∀ k A j, IntrinsicSum Q e e k → SameViews Q A → A e j →
          H k A (fun B i u => Q i u ∧ B j)) →
        (∀ k l A S T Y Z, IntrinsicSum Q k k l → SameViews Q A →
          root A S → root A T → ¬ equal S T → H k S Y → H k T Z →
          H l A (fun B => ReadThrough Q (Y B) (Z B))) →
        H m R W
    ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∃ W, combines m R W := by
  intro equal root combines t n d m two power
  refine rpow_induct power (fun _ k => ∀ l, IntrinsicSum Q k k l →
    ∀ R, SameViews Q R → ∃ W, combines l R W) ?_ ?_ m
  · intro _ k _ ke l kk R r
    have pair : IntrinsicSum Q e e l := (ag_rows w ke ke am_refl).mp kk
    obtain ⟨j,p⟩ := (branch_identify w ee r).1
    exact ⟨fun B i u => Q i u ∧ B j,fun _ leaf _ => leaf l R j pair r p⟩
  intro _ _ _ h _ ih _ product l hh R r
  have kk := ad_right w (an_group w) two am_one_left am_one_left product
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have s := up R r
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ s.1
  have v : root R (ReadThrough Q (lift R) (Links K)) :=
    ⟨other.1,fun i j => (other.2 i j).trans (s.2 i j)⟩
  obtain ⟨Y,y⟩ := ih h kk _ s.1
  obtain ⟨Z,z⟩ := ih h kk _ v.1
  exact ⟨fun B => ReadThrough Q (Y B) (Z B),fun H leaf step =>
    step h l R _ _ Y Z hh r s v diff (y H leaf step) (z H leaf step)⟩

#print axioms branch_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
