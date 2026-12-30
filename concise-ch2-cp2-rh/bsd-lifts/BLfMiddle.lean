import BLfHead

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

/-- Subtract the prefix through l from the prefix through z.
    The same remainder a determines both cuts. -/
def BLfMiddle (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (p a l z m : X) : Prop :=
  ∃ s t u v, rc_count Q e o s ∧ IntrinsicSum Q a e t ∧ IntrinsicSum Q s t p ∧
    BLfPart Q e o G p s l z u ∧ BLfPart Q e o G p s z l v ∧ IntrinsicSum Q u m v

theorem blf_whole (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hp : rc_count Q e o p)
    (hs : rc_count Q e o s) (hz : rc_count Q e o z)
    (part : BLfPart Q e o G p s l z v) : Whole Q e o v := by
  obtain ⟨_,_,_,_,_,_,left,base,zx,yh,pu,sx,gap⟩ := part
  have hx := bo_signed w data left
  have hu := whole_add w (bo_signed w (bo_sum_data w data) base)
    (whole_mul w (.inl hz) hx zx) yh
  exact bpo_diff w (whole_mul w (.inl hp) hu pu) (whole_mul w (.inl hs) hx sx) gap

theorem blf_one (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (st : SameRow Q s t)
    (first : BLfPart Q e o G p s l z a) (second : BLfPart Q e o G p t l z b) :
    SameRow Q a b := by
  obtain ⟨_,_,_,_,_,_,left,base,zx,yh,pu,sx,gap⟩ := first
  obtain ⟨_,_,_,_,_,_,right,next,zw,vk,pt,tw,other⟩ := second
  have grp := an_group w
  have sums := bo_sum_data w data
  have xw := bo_forward w data (fun x _ _ hx nx => data.2.2 x x _ _ hx nx am_refl) left right
  have yv := bo_forward w sums (fun x _ _ hx nx => sums.2.2 x x _ _ hx nx am_refl) base next
  have ut := grp.single ((ag_rows w yv (am_congr w zx zw am_refl xw) am_refl).mp yh) vk
  exact grp.cancel (an_swap w ((ag_rows w am_refl (am_congr w sx tw st xw) am_refl).mp gap))
    (an_swap w other) (am_congr w pu pt am_refl ut)

/-- The cut does not introduce another signed choice. -/
theorem blf_same (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (first : BLfMiddle Q e o G p a l z x)
    (second : BLfMiddle Q e o G p a l z y) : SameRow Q x y := by
  obtain ⟨_,_,_,_,_,ae,st,L,R,dx⟩ := first
  obtain ⟨_,_,_,_,_,ab,uv,U,V,dy⟩ := second
  have grp := an_group w
  have same := grp.cancel (an_swap w ((ag_rows w am_refl (grp.single ae ab) am_refl).mp st))
    (an_swap w uv) am_refl
  exact grp.cancel ((ag_rows w (blf_one w data same L U) am_refl am_refl).mp dx) dy
    (blf_one w data same R V)

#print axioms BLfMiddle
#print axioms blf_whole
#print axioms blf_one
#print axioms blf_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
