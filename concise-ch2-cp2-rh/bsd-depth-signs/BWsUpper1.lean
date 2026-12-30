import BMdReturn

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

/-- Each early weighted total costs at most the clearing times
    the magnified bound on the original finite prefix. -/
theorem bws_upper_early (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hl : rc_count Q e o l) (hm : rc_count Q e o m)
    (early : ∀ v, BOTotal Q e o G i v → Box Q e o v h)
    (part : BCnPart Q e o G l i t) (mt : am_mul Q e o m t x)
    (mh : am_mul Q e o m h a) (al : am_mul Q e o a l E) :
    Box Q e o x E := by
  obtain ⟨b,c,u,v,q,y,ib,bc,ic,bu,hq,vq,read,qy⟩ := part
  have hb := rc_succ hi ib
  have hv := count_mul w hb (count_mul w hi (rc_succ hb bc) ic) bu
  have nv := aq_live w bu (roc_live w hi ib) (aq_live w ic ni (roc_live w hb bc))
  have ql := be_mono w hq (be_pos w hv nv) (am_one_right w (cd_axis w hq))
    (aq_comm w vq (cd_axis w hq))
  obtain ⟨s,my,_⟩ := am_total w (cd_axis w hm) y
  exact bq_box_mul w ⟨q,hq,ql,.inl am_refl⟩ (bq_box_mul w (be_self w hm) (early y read) my mh)
    (packet_commute w my qy mt) (aq_comm w al (cd_axis w hl))

/-- When the magnified total is in the square, the weighted
    contribution fits inside the harmonic entry at the same index. -/
theorem bws_upper_late (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hm : rc_count Q e o m) (hy : rc_count Q e o y) (iy : am_mul Q e o i y l)
    (late : ∀ v x s, BOTotal Q e o G i v → am_mul Q e o m v x →
      am_mul Q e o i i s → Box Q e o x s)
    (part : BCnPart Q e o G l i t) (mt : am_mul Q e o m t x) : Box Q e o x y := by
  obtain ⟨b,c,u,v,q,r,ib,bc,ic,bu,hq,vq,read,qr⟩ := part
  have hb := rc_succ hi ib
  have hc := rc_succ hb bc
  obtain ⟨d,hd,prod⟩ := cd_mul w hb hc
  obtain ⟨j,hj,dq⟩ := cd_mul w hd hq
  have ij := bhc_assoc w (packet_commute w prod ic bu) dq vq
  have jy := be_order w hi ni hj hy ij iy (bo_inside w)
  obtain ⟨s,_,ii⟩ := cd_mul w hi hi
  obtain ⟨g,mr,_⟩ := am_total w (cd_axis w hm) r
  have le : Within Q e o i b := ⟨e,count_one w,ib⟩
  have sd := bmo_mul w hi hc le (within_trans w le ⟨e,count_one w,bc⟩) ii prod
  exact be_extent w jy (bq_box_mul w (be_self w hq)
    (be_extent w sd (late r g s read mr ii)) (packet_commute w mr qr mt)
    (aq_comm w dq (cd_axis w hq)))

#print axioms bws_upper_early
#print axioms bws_upper_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
