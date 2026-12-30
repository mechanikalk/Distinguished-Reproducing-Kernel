import BPyTurn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Start at powers zero and one. The same prime and the same
    depth bound work for all subsequent pairs of powers. -/
theorem bpy_floor (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (pp : am_mul Q e o p p d) (rr : am_mul Q e o r r l)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (ij : Within Q e o i J)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p)
    (pa : rpow_at Q e o p k a) (rb : rpow_at Q e o r k b)
    (ax : G a x) (bz : G b z) :
    (rc_count Q e o x ∧ Within Q e o z x) ∨
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q x u o ∧ Within Q e o z u) := by
  have src := bu_reading w hA hB mask
  obtain ⟨hi,data⟩ := bo_layer w src.1 path
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have he := count_one w
  have ne := am_one_live w
  have one := bk_unit w unit path
  let R := fun k => ∀ a b x z, rpow_at Q e o p k a → rpow_at Q e o r k b →
    G a x → G b z → (rc_count Q e o x ∧ Within Q e o z x) ∨
      (∃ u, rc_count Q e o u ∧ IntrinsicSum Q x u o ∧ Within Q e o z u)
  have start : ∀ k, SameRow Q k o → R k ∧ ∀ j, IntrinsicSum Q k e j → R j := by
    intro k ko
    constructor
    · intro a b x z pa rb ax bz
      have ae := (rpow_zero_iff w (cd_axis w hp.1) ko).mp pa
      have be := (rpow_zero_iff w (cd_axis w hr.1) ko).mp rb
      have ex := data.2.2 e a e x he ne (am_rev ae) one ax
      have ez := data.2.2 e b e z he ne (am_rev be) one bz
      exact .inl ⟨count_move w he ex,o,rc_null am_refl,
        (rc_add_zero w am_refl).mpr (am_trans (am_rev ez) ex)⟩
    intro j kj a b x z pa rb ax bz
    have ej := (rc_add_zero w ko).mp (an_swap w kj)
    have pp' := rpow_congr w (rpow_one w (cd_axis w hp.1)) pa am_refl ej
    have rr' := rpow_congr w (rpow_one w (cd_axis w hr.1)) rb am_refl ej
    obtain ⟨u,pu⟩ := data.1 p hp.1 hp.2.1
    obtain ⟨v,rv⟩ := data.1 r hr.1 hr.2.1
    obtain ⟨t,rt⟩ := src.1.1 r hr.1 hr.2.1
    have to' := (src.2.1 r hr).2 cut r t (cd_self w hr.1) rt
    have iu := (rc_add_zero w am_refl).mp (an_swap w (bo_prime w src.1 unit path hp blank pu))
    have iv := (rc_add_zero w to').mp (an_swap w (bo_prime w src.1 unit path hr rt rv))
    have ix := am_trans iu (data.2.2 p a u x hp.1 hp.2.1 pp' pu ax)
    have iz := am_trans iv (data.2.2 r b v z hr.1 hr.2.1 rr' rv bz)
    exact .inl ⟨count_move w hi ix,o,rc_null am_refl,
      (rc_add_zero w am_refl).mpr (am_trans (am_rev iz) ix)⟩
  have both : rc_count Q e o k ∧ R k ∧ ∀ j, IntrinsicSum Q k e j → R j := by
    refine rpow_count pa (fun i => rc_count Q e o i ∧ R i ∧ ∀ j, IntrinsicSum Q i e j → R j)
      (fun i io => ⟨rc_null io,start i io⟩) ?_
    rintro k j ⟨hk,atK,more⟩ kj
    refine ⟨rc_succ hk kj,more j kj,?_⟩
    intro n jn c t y s pc rt cy ts
    obtain ⟨a,_,pa,_⟩ := rpow_total w (cd_axis w hp.1) hk
    obtain ⟨b,_,rb,_⟩ := rpow_total w (cd_axis w hr.1) hk
    obtain ⟨m,_,pm,_⟩ := rpow_total w (cd_axis w hp.1) (rc_succ hk kj)
    obtain ⟨v,_,rv,_⟩ := rpow_total w (cd_axis w hr.1) (rc_succ hk kj)
    have da := am_compose w pp ((rpow_step w pa kj).mp pm) ((rpow_step w pm jn).mp pc)
    have lb := am_compose w rr ((rpow_step w rb kj).mp rv) ((rpow_step w rv jn).mp rt)
    obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hp pa p).1 am_refl)
    obtain ⟨hb,nb⟩ := tally_input w ((multiplicity_power w hr rb r).1 am_refl)
    obtain ⟨x,ax⟩ := data.1 a ha na
    obtain ⟨z,bz⟩ := data.1 b hb nb
    exact (bpy_turn w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap
      pa rb da lb ax bz cy ts (atK a b x z pa rb ax bz)).1
  exact both.2.1 a b x z pa rb ax bz

#print axioms bpy_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
