import BZdModel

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

/-- Compare the three magnitudes before multiplying by the column
    coefficients. A single radius pays for 1+h+g copies in total. -/
theorem bze_room (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (hg : rc_count Q e o g)
    (he : IntrinsicSum Q h e i) (ig : IntrinsicSum Q i g u)
    (first : BZcRoom Q e o j s u c n x) (second : BZcRoom Q e o j s u c n y)
    (third : BZcRoom Q e o j s u c n z)
    (ah : Box Q e o a h) (bg : Box Q e o b g)
    (ay : am_mul Q e o a y l) (bz : am_mul Q e o b z m)
    (xl : IntrinsicSum Q x l r) (tm : IntrinsicSum Q t m r) :
    BZcSize Q e o j s c n t := by
  obtain ⟨d,v,hd,xd,yd,ud,old⟩ := bzc_pair w first second
  obtain ⟨q,p,hq,dq,zq,uq,k,f₁,f₂,f₃,hk,pk,kf,nf,cf,le⟩ :=
    bzc_pair w (show BZcRoom Q e o j s u c n d from ⟨d,v,hd,be_self w hd,ud,old⟩) third
  obtain ⟨v₁,_,hq'⟩ := cd_mul w hh hq
  obtain ⟨v₂,_,gq⟩ := cd_mul w hg hq
  obtain ⟨v₃,_,iq⟩ := cd_mul w (rc_succ hh he) hq
  have sum := ad_right w (an_group w) he hq' am_one_left iq
  have more := ad_right w (an_group w) ig iq gq uq
  have xq := be_extent w (bk_upper w dq) xd
  have lq := bq_box_mul w ah (be_extent w (bk_upper w dq) yd) ay hq'
  have mq := bq_box_mul w bg zq bz gq
  have tp := bq_box_diff w (be_plus w xq lq xl (an_swap w sum)) mq tm more
  exact ⟨k,f₁,f₂,f₃,hk,be_extent w (bk_upper w pk) tp,kf,nf,cf,le⟩

#print axioms bze_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
