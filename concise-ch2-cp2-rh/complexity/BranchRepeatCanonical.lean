import BranchRepeatNormal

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

/-- Always using the original relation as probe leaves the
    power itself at every recovered depth. -/
theorem branch_repeat_canonical (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∃ J, cycles n J ∧ normalized d Q J := by
  intro equal move stage level blank tie cycles normalized
  intro t n d two power
  have q := views_self Q
  refine rpow_induct power (fun i a => ∃ J, cycles i J ∧ normalized a Q J) ?_ ?_
  · intro i a io ae
    refine ⟨fun U => U,fun _ base _ _ => base i io,q,fun _ no => no,?_⟩
    intro U u
    exact ⟨U,(branch_leaf_row w ee a ae U u U).mpr (fun _ _ => Iff.rfl),
      fun _ _ => (views_through u (fun _ => Iff.rfl)).symm⟩
  intro i j m b prior ih step prod
  obtain ⟨J,path,norm⟩ := ih
  have mm := ad_right w (an_group w) two am_one_left am_one_left prod
  obtain ⟨_,empty,law⟩ := branch_repeat_step w ee m b (branch_power_cancel w two prior).1 mm Q q Q J norm
  refine ⟨fun U => tie Q (J U),fun P base left add =>
    add i j J Q (rpow_count prior) step q (path P base left add),q,empty,?_⟩
  intro U u
  obtain ⟨A,a,eq⟩ := law U u
  have unit : equal (ReadThrough Q Q (ReadThrough Q Q Q)) Q := fun x y =>
    (views_through (views_product w.1 q q) (i:=x) (fun _ => Iff.rfl)).trans (views_right_unit q x y)
  have change := branch_product_congr (Q:=Q) unit (show equal A A from fun _ _ => Iff.rfl)
  exact ⟨A,a,fun x y => (eq x y).trans (change x y)⟩

#print axioms branch_repeat_canonical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
