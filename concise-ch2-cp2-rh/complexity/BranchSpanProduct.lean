import BranchSpanStep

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

/-- The two full levels together are exactly the level at the sum
    of the depths. The product of the two sizes and both directions
    of the correspondence follow from the same doubling. The first
    projection is the ancestor at the indicated depth. -/
theorem branch_span_product (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let rectangle := fun b c a
        (pack : (X → X → Prop) → (X → X → Prop) → X → X → Prop)
        (left right : (X → X → Prop) → X → X → Prop) =>
      (∀ U V, level b Q U → level c Q V → level a Q (pack U V)) ∧
      (∀ W, level a Q W → level b Q (left W) ∧ level c Q (right W)) ∧
      ∀ U V W, level b Q U → level c Q V → level a Q W →
        (equal (pack U V) W ↔ equal U (left W) ∧ equal V (right W))
    ∀ t i b j c h a, IntrinsicSum Q e e t → rpow_at Q e o t i b → rpow_at Q e o t j c →
      IntrinsicSum Q i j h → rpow_at Q e o t h a →
        am_mul Q e o b c a ∧ ∃ pack left right, rectangle b c a pack left right ∧
          ∀ W, level a Q W → level c (left W) W := by
  intro equal move stage level rectangle
  intro t i b j c h a two first second
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨name,up,read⟩ := branch_report w ee face sq miss turn
  have full : ∀ x y, IntrinsicSum Q i j x → rpow_at Q e o t x y →
      ∃ pack left right, rectangle b c y pack left right ∧
        ∀ W, level y Q W → level c (left W) W := by
    refine rpow_induct second (fun k m => ∀ x y, IntrinsicSum Q i k x →
      rpow_at Q e o t x y → ∃ pack left right, rectangle b m y pack left right ∧
        ∀ W, level y Q W → level m (left W) W) ?_ ?_
    · intro k m zero one x y add power
      have agree := rpow_congr w first power am_refl ((rc_add_zero w zero).mp add)
      have move := branch_level_move w b y agree Q
      have leaf := branch_leaf_row w ee m one Q (views_self Q)
      refine ⟨fun U _ => U,fun W => W,fun _ => Q,⟨fun U _ u _ => (move U).mp u,
        fun W z => ⟨(move W).mpr z,(leaf Q).mpr (fun _ _ => Iff.rfl)⟩,?_⟩,fun W f =>
        (branch_leaf_row w ee m one W (branch_last Q e o y Q W f) W).mpr (fun _ _ => Iff.rfl)⟩
      intro U V W _ v _
      exact ⟨fun eq => ⟨eq,fun r s => ((leaf V).mp v r s).symm⟩,fun eq => eq.1⟩
    intro k l m v prior ih step prod x y add power
    obtain ⟨s,sum⟩ := (an_group w).reversible.toProbeSum.total i k
    have next := (rc_add_step w step sum).mp add
    have hs := branch_add w (rpow_count first) (rpow_count prior) sum
    obtain ⟨z,_,total,_⟩ := rpow_total w ht hs
    obtain ⟨u,zu,_⟩ := am_total w ht z
    have same := rpow_congr w (rpow_succ total next zu) power am_refl am_refl
    have zy := am_move w zu am_refl am_refl same
    have mm := ad_right w (an_group w) two am_one_left am_one_left prod
    have zz := ad_right w (an_group w) two am_one_left am_one_left zy
    obtain ⟨pack,left,right,law,parent⟩ := ih s z sum total
    refine ⟨_,_,_,branch_span_step w ee back face sq miss name ⟨up,read⟩ b m z v y
      (branch_power_cancel w two prior).1 mm (branch_power_cancel w two total).1 zz
      pack left right law,?_⟩
    intro W f
    have projected := (branch_project w z y (branch_power_cancel w two total).1 zz Q W).mp f
    exact (branch_project w m v (branch_power_cancel w two prior).1 mm _ W).mpr
      ⟨projected.1,parent _ projected.2⟩
  intro add power
  exact ⟨(rpow_add_iff w first second add).mp power,full h a add power⟩

#print axioms branch_span_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
