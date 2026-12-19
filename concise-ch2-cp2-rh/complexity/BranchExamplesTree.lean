import BranchFold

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

/-- The two choices occur at every split and depth. Two unit-row
    questions give the same answer at the parent and opposite answers
    at the children. Each question comes from a genuine terminal. -/
theorem branch_two_questions (w : rw_marked Q e o f M D P) (ee : Q e e)
    (supply : ∀ x, Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ i, Contact.A Q e i →
        (S x i ↔ ReadThrough Q T (ReadThrough Q S T) e i)) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let fold := fun d R i j c =>
      ∀ H : X → (X → X → Prop) → X → Prop,
        (∀ k A b, SameRow Q k e → SameViews Q A →
          ((A i j ∧ SameRow Q b e) ∨ (¬ A i j ∧ SameRow Q b o)) → H k A b) →
        (∀ k l A S T a b z, IntrinsicSum Q k k l → SameViews Q A →
          root A S → root A T → ¬ equal S T →
          H k S a → H k T b → IntrinsicSum Q a b z → H l A z) →
        H d R c
    ∀ R, SameViews Q R →
      ∃ S T, root R S ∧ root R T ∧ ¬ equal S T ∧
        ∀ t n d m, IntrinsicSum Q e e t → rpow_at Q e o t n d → IntrinsicSum Q d d m →
          ∃ j k, fold m R e j e ∧ fold d S e j e ∧ fold d T e j o ∧
            fold m R e k e ∧ fold d S e k o ∧ fold d T e k e ∧ ¬ SameRow Q j k := by
  intro equal root fold R r
  let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
  let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
  let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
  obtain ⟨S,T,s,h,diff,_,all⟩ := branch_subtree w ee supply R r
  refine ⟨S,T,s,h,diff,?_⟩
  intro t n d m two power dd
  have hd := (branch_power_cancel w two power).1
  obtain ⟨⟨U,u⟩,⟨V,v⟩,_,_,_⟩ := all t n d m two power dd
  have add := branch_additive w ee R S T r s h diff d m hd dd e
  have foldAt := branch_fold w ee supply t n d two power
  obtain ⟨l,nl⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨y,prod,_⟩ := am_total w (an_sum_axis w am_unit am_unit two) d
  have dy := ad_right w (an_group w) two am_one_left am_one_left prod
  have tm := am_move w prod am_refl am_refl ((an_group w).single dy dd)
  have parent := branch_fold w ee supply t l m two (rpow_succ power nl tm) R r e
  have live {A B : X → X → Prop} (z : level d A B) : SameViews Q B := by
    obtain ⟨_,_,_,b,_⟩ := z
    exact b
  obtain ⟨j,uj⟩ := (branch_identify w ee (live u)).1
  obtain ⟨k,vk⟩ := (branch_identify w ee (live v)).1
  have left : (∃ W, level d S W ∧ W e j) := ⟨U,u,uj⟩
  have right : (∃ W, level d T W ∧ W e k) := ⟨V,v,vk⟩
  have jno : ¬ (∃ W, level d T W ∧ W e j) := fun x => (add j).2.1 ⟨left,x⟩
  have kno : ¬ (∃ W, level d S W ∧ W e k) := fun x => (add k).2.1 ⟨x,right⟩
  refine ⟨j,k,((parent j).1 e).mpr (.inl ⟨(add j).1.mpr (.inl left),am_refl⟩),
    ((foldAt S s.1 e j).1 e).mpr (.inl ⟨left,am_refl⟩),
    ((foldAt T h.1 e j).1 o).mpr (.inr ⟨jno,am_refl⟩),
    ((parent k).1 e).mpr (.inl ⟨(add k).1.mpr (.inr right),am_refl⟩),
    ((foldAt S s.1 e k).1 o).mpr (.inr ⟨kno,am_refl⟩),
    ((foldAt T h.1 e k).1 e).mpr (.inl ⟨right,am_refl⟩),?_⟩
  intro jk
  obtain ⟨x,ex,_⟩ := branch_scale w (live u)
  have xj := (branch_entry w ee x j).mp ((ex j).mp uj)
  have xk := (branch_entry w ee x k).mpr (ap_compat w xj am_refl jk am_refl)
  exact kno ⟨U,u,(ex k).mpr xk⟩

#print axioms branch_two_questions
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
