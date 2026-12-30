import BUlReturn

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

/-- If both coordinates are read with the same multiplier d, the
    cleared error is bounded by two copies of r³ + r⁴. The four
    terms are a³, (d² A) a, d³ B and the opposite of d b². -/
theorem bce_scale (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (dr : Within Q e o d r) (hr : rc_count Q e o r)
    (ar : Box Q e o A r) (br : Box Q e o B r)
    (dx : am_mul Q e o d x a) (dy : am_mul Q e o d y b)
    (xr : Box Q e o a r) (yr : Box Q e o b r)
    (err : BUError Q e o A B x y z)
    (rr : am_mul Q e o r r q) (qs : am_mul Q e o r q s)
    (sj : am_mul Q e o r s j) (jk : IntrinsicSum Q s j k)
    (kt : IntrinsicSum Q k k t)
    (dd : am_mul Q e o d d l) (dl : am_mul Q e o d l m)
    (du : am_mul Q e o m z u) : Box Q e o u t := by
  obtain ⟨c,v,i,p,n,⟨g,xx,xg⟩,Ax,cv,iB,yy,nz⟩ := err
  have hl := count_mul w hd hd dd
  have axl := cd_axis w hl
  have axm := cd_axis w (count_mul w hd hl dl)
  have qr := aq_comm w qs (cd_axis w (count_mul w hr hr rr))
  have sr := aq_comm w sj (cd_axis w (count_mul w hr (count_mul w hr hr rr) qs))
  have bd := be_extent w dr (be_self w hd)
  have bl := bq_box_mul w bd bd dd rr
  have bm := bq_box_mul w bd bl dl qs
  obtain ⟨a₂,lg,_⟩ := am_total w axl g
  obtain ⟨a₃,mc,_⟩ := am_total w axm c
  have ba₂ := bq_box_mul w xr xr (rr_square_product w dd xx dx lg) rr
  have ba₃ := bq_box_mul w xr ba₂ (aq_quad w dl xg dx lg mc) qs
  obtain ⟨v₁,lA,_⟩ := am_total w axl A
  obtain ⟨v₂,mv,_⟩ := am_total w axm v
  have bv₁ := bq_box_mul w bl ar lA qr
  have bv₂ := bq_box_mul w bv₁ xr (aq_quad w (aq_comm w dl axl) Ax lA dx mv) sr
  obtain ⟨i₁,mi,_⟩ := am_total w axm i
  have bi := be_plus w ba₃ bv₂ (ag_distrib w cv mc mv mi) jk
  obtain ⟨B₁,mB,_⟩ := am_total w axm B
  obtain ⟨p₁,mp,_⟩ := am_total w axm p
  have bB := bq_box_mul w bm br mB sr
  obtain ⟨b₂,ln,_⟩ := am_total w axl n
  obtain ⟨n₁,mn,_⟩ := am_total w axm n
  have bb₂ := bq_box_mul w yr yr (rr_square_product w dd yy dy ln) rr
  have bn := bq_box_mul w bd bb₂ (bhc_assoc w dl ln mn) qs
  obtain ⟨h₁,neg,_⟩ := (an_group w).inverse n₁
  obtain ⟨h₂,diff⟩ := (an_group w).reversible.toProbeSum.total B₁ h₁
  have bh := be_plus w bB (be_neg w neg bn) diff (an_swap w jk)
  have pu := ro_back w (an_swap w (ag_distrib w nz mn du mp)) neg
  exact be_plus w bi bh (az_rotate w (ag_distrib w iB mi mB mp) diff pu) kt

#print axioms bce_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
