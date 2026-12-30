import BGbEstimate
import BGbFar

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

theorem bgb_down (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hm : rc_count Q e o m)
    (hJ : rc_count Q e o J) (nJ : ¬ SameRow Q J o) (hb : rc_count Q e o b)
    (jm : am_mul Q e o J m t) (mb : Within Q e o t b)
    (limit : ∃ s, rc_count Q e o s ∧ ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o s n → BOTotal Q e o H n x → am_mul Q e o b x y →
      am_mul Q e o n n z → ∀ r, am_mul Q e o J z r → Box Q e o y r) :
    ∃ s, rc_count Q e o s ∧ ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o s n → BOTotal Q e o H n x → am_mul Q e o m x y →
      am_mul Q e o n n z → Box Q e o y z := by
  obtain ⟨s,hs,lim⟩ := limit
  refine ⟨s,hs,?_⟩
  intro n x y z hn nn sn tx mx nz
  have hx := bo_signed w (bo_sum_data w data) tx
  obtain ⟨v,bx,_⟩ := am_total w (cd_axis w hb) x
  obtain ⟨u,Jy,_⟩ := am_total w (cd_axis w hJ) y
  obtain ⟨r,_,Jz⟩ := cd_mul w hJ (count_mul w hn hn nz)
  exact be_drop w hJ nJ (count_mul w hn hn nz) (whole_mul w (.inl hm) hx mx) Jy Jz
    (bgb_shrink w (count_mul w hJ hm jm) hb hx (am_compose w jm mx Jy) bx mb
      (lim n x v z hn nn sn tx bx nz r Jz))

#print axioms bgb_down
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
