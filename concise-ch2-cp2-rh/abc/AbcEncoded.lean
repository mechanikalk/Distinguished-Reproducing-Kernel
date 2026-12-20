import AbcLayout
import AbcSlots
import AbcSlot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- Retain the same products and digit expansions, recording the
    leading positions in order by the recovered division graph.
    k is the alphabet size for positions, B the base for factor digits. -/
def AbcEncoded (Q : X → X → Prop) (e o B k l n s u v m : X) : Prop :=
  ∀ F : X → X → X → X → X → X → Prop,
    (∀ j a b, SameRow Q j o → SameRow Q a e → SameRow Q b e → F j a b o o o) →
    (∀ j i a b c d g p h t x y z r A C, F j a b x y A → IntrinsicSum Q j e i →
      rc_count Q e o g → (¬ SameRow Q g o) → rpow_at Q e o g i p →
      am_mul Q e o p a c → am_mul Q e o g b d → AbcDigits Q e o B g h →
      am_mul Q e o h i t → IntrinsicSum Q x t z → IntrinsicSum Q y h r →
      CountDivision Q e o k C A h → F i c d z r C) →
    F l n s u v m

theorem abc_encoded_layout (enc : AbcEncoded Q e o B k l n s u v m) :
    AbcLayout Q e o B l n s u v := by
  intro F start step
  exact enc (fun j a b x y _ => F j a b x y) start
    (fun j i a b c d g p h t x y z r _ _ old ji hg ng gp pa gb dig hi xt yh _ =>
      step j i a b c d g p h t x y z r old ji hg ng gp pa gb dig hi xt yh)

/-- All positions in one column fit when even their sum is below k.
    The code for l slots is strictly below k^l. -/
theorem abc_encode (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (lay : AbcLayout Q e o B l n s u v) (vk : Smaller Q e o v k)
    (kp : rpow_at Q e o k l p) :
    ∃ m, rc_count Q e o m ∧ Smaller Q e o m p ∧ AbcEncoded Q e o B k l n s u v m := by
  refine (lay (fun j a b x y => rc_count Q e o j ∧ rc_count Q e o y ∧
    ∀ q, Smaller Q e o y k → rpow_at Q e o k j q →
      ∃ z, rc_count Q e o z ∧ Smaller Q e o z q ∧ AbcEncoded Q e o B k j a b x y z)
    ?_ ?_).2.2 p vk kp
  · intro j a b jo ae be
    refine ⟨rc_null jo,rc_null am_refl,?_⟩
    intro q _ kq
    have eq' := am_rev ((rpow_zero_iff w (cd_axis w hk) jo).mp kq)
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact ⟨o,rc_null am_refl,⟨e,count_one w,am_one_live w,(ag_rows w am_refl am_refl eq').mp oe⟩,
      fun _ start _ => start j a b jo ae be⟩
  rintro j i a b c d g U h t x y z r ⟨hj,hy,old⟩ ji hg ng gp pa gb dig hi xt yh
  have hh := (abc_digits_range w hB eB dig).1
  refine ⟨rc_succ hj ji,count_add w hy hh yh,?_⟩
  intro q rk kq
  obtain ⟨yk,lh⟩ := abc_slot_split w hk hy hh yh rk
  obtain ⟨P',_,prev,_⟩ := rpow_total w (cd_axis w hk) hj
  obtain ⟨A,hA,ap,enc⟩ := old P' yk prev
  obtain ⟨C,hC,code,cq⟩ := abc_append w hk hA hh ap lh ((rpow_step w prev ji).mp kq)
  exact ⟨C,hC,cq,fun F start step => step j i a b c d g U h t x y z r A C
    (enc F start step) ji hg ng gp pa gb dig hi xt yh code⟩

theorem abc_encode_bound (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (lay : AbcLayout Q e o B l n s u v) (vk : Smaller Q e o v k)
    (lk : Within Q e o l k) (kp : rpow_at Q e o k k p) :
    ∃ m, rc_count Q e o m ∧ Within Q e o m p ∧ AbcEncoded Q e o B k l n s u v m := by
  have hl := (abc_groups_power w (abc_layout_groups lay)).1
  obtain ⟨q,kq,hq,_⟩ := abc_power w hk nk hl
  obtain ⟨m,hm,⟨g,hg,_,mg⟩,enc⟩ := abc_encode w hk hB eB lay vk kq
  obtain ⟨i,hi,li⟩ := lk
  obtain ⟨t,kt,ht,_⟩ := abc_power w hk nk hi
  have qp := divisor_within w hq (abc_power_live w hk nk kp)
    (show CountDvd Q e o q p from ⟨t,ht,(rpow_add_iff w kq kt li).mp kp⟩)
  exact ⟨m,hm,within_trans w ⟨g,hg,mg⟩ qp,enc⟩

#print axioms AbcEncoded
#print axioms abc_encoded_layout
#print axioms abc_encode
#print axioms abc_encode_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
