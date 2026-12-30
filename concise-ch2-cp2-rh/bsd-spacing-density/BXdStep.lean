import BXdRoom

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
variable {E₀ : X → Prop}

/-- Combining the two signed readings reduces the radius by one. -/
theorem bxd_step (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : rc_count Q e o k) (hn : rc_count Q e o n)
    (hq : rc_count Q e o q) (qg : IntrinsicSum Q q e g) (gs : IntrinsicSum Q g e s)
    (sr : IntrinsicSum Q s e r) (re : IntrinsicSum Q r e i)
    (qq : IntrinsicSum Q q q j) (room : Within Q e o i j)
    (orig : BOTotal Q e o (BODiv Q e o F) n u)
    (pick : BXdHit Q e o F k n)
    (delta : ∀ t m x l v z, rc_count Q e o t → ¬ SameRow Q t o →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      am_mul Q e o m k x → rc_count Q e o l →
      (∀ a b c d, am_mul Q e o t r a → am_mul Q e o m r b →
        IntrinsicSum Q a t c → IntrinsicSum Q b l d → Within Q e o c d) →
      BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v →
      IntrinsicSum Q v z u → BEBox Q e o x l n z) : BEBox Q e o k s n u := by
  have hg := rc_succ hq qg
  have hs := rc_succ hg gs
  have hr := rc_succ hs sr
  obtain ⟨t,m,v,ht,nt,_,_,base,dense,hit,small⟩ := pick
  obtain ⟨hm,nm⟩ := bge_scan w ht nt base
  obtain ⟨z,sub⟩ := (an_group w).reversible.onto v u
  obtain ⟨x,hx,mk⟩ := cd_mul w hm hk
  obtain ⟨l,hl,mg⟩ := cd_mul w hm hg
  obtain ⟨y,_,ms⟩ := cd_mul w hm hs
  have gap := delta t m x l v z ht nt base mk hl
    (fun _ _ _ _ => bxd_room w hm hr dense hq qg re qq room mg) hit sub
  have both := be_add w hx hm hl (be_extend w hm mk (am_one_right w (cd_axis w hm)) small)
    gap sub (an_swap w (ag_distrib w gs mg (am_one_right w (cd_axis w hm)) ms))
  exact be_reduce w hm nm hk hs hn (bo_signed w (bo_sum_data w (bo_repeat_data w data)) orig)
    mk ms both

/-- Four units below q suffice. This is just addition on the rows. -/
theorem bxd_space (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e a)
    (four : IntrinsicSum Q a a b) (bq : Within Q e o b q)
    (qg : IntrinsicSum Q q e g) (gs : IntrinsicSum Q g e s)
    (sr : IntrinsicSum Q s e r) (re : IntrinsicSum Q r e i)
    (qq : IntrinsicSum Q q q j) : Within Q e o i j := by
  have qs := az_rotate w qg two gs
  have si := az_rotate w sr two re
  exact bds_harmonic_add w (bo_inside w) bq (az_rotate w qs four si) qq

#print axioms bxd_step
#print axioms bxd_space
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
