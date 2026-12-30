import BZkBox
import BZkMark
import BSqReturnGrid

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


/-- Use the original common clearing for each coordinate separately. -/
theorem blo_pair (pair : BCeIn Q e o r x y) :
    BCeIn Q e o r x x ∧ BCeIn Q e o r y y := by
  obtain ⟨d,a,b,hd,nd,dr,dx,dy,ar,br⟩ := pair
  exact ⟨⟨d,a,a,hd,nd,dr,dx,dx,ar,ar⟩,⟨d,b,b,hd,nd,dr,dy,dy,br,br⟩⟩

/-- One bound works for both operations, uniformly in the original box. -/
theorem blo_bound (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r) :
    ∃ s, rc_count Q e o s ∧ Within Q e o r s ∧
      ∀ x y, BCeIn Q e o r x x → BCeIn Q e o r y y →
        (∀ z, IntrinsicSum Q x y z → BCeIn Q e o s z z) ∧
        (∀ z, am_mul Q e o x y z → BCeIn Q e o s z z) := by
  obtain ⟨q,hq,rr⟩ := cd_mul w hr hr
  obtain ⟨t,qq⟩ := (an_group w).reversible.toProbeSum.total q q
  obtain ⟨s,hs,rs,ts⟩ := bzk_gather w hr (count_add w hq hq qq)
  have qs := within_trans w (show Within Q e o q t from ⟨q,hq,qq⟩) ts
  refine ⟨s,hs,rs,?_⟩
  rintro x y ⟨a,u,_,ha,na,ar,ax,_,ur,_⟩ ⟨b,v,_,hb,nb,br,by',_,vr,_⟩
  obtain ⟨d,hd,ab⟩ := cd_mul w ha hb
  have ds := within_trans w (bmo_mul w ha hr ar br ab rr) qs
  have nd := aq_live w ab na nb
  constructor
  · intro z xy
    obtain ⟨l,bu,_⟩ := am_total w (cd_axis w hb) u
    obtain ⟨k,av,_⟩ := am_total w (cd_axis w ha) v
    obtain ⟨n,dz,_⟩ := am_total w (cd_axis w hd) z
    have dx := am_compose w (aq_comm w ab (cd_axis w hb)) ax bu
    have dy := am_compose w ab by' av
    have lq := bq_box_mul w (be_extent w br (be_self w hb)) ur bu rr
    have kq := bq_box_mul w (be_extent w ar (be_self w ha)) vr av rr
    have ns := be_extent w ts (be_plus w lq kq (ag_distrib w xy dx dy dz) qq)
    exact ⟨d,n,n,hd,nd,ds,dz,dz,ns,ns⟩
  intro z xy
  obtain ⟨n,uv,_⟩ := am_total w (am_star_axis w (whole_real w (be_integer w ur))) v
  have dz := aq_quad w ax by' ab xy uv
  have ns := be_extent w qs (bq_box_mul w ur vr uv rr)
  exact ⟨d,n,n,hd,nd,ds,dz,dz,ns,ns⟩

theorem blo_equal (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r) (wide : BCeWide Q e o r p)
    (x' : BCeIn Q e o r x x) (y' : BCeIn Q e o r y y)
    (xa : BVAt Q e o p x a) (ya : BVAt Q e o p y a) : SameRow Q x y := by
  obtain ⟨_,q,_,_,_,_,t,rr,_,_,_,_,_,qq,small⟩ := wide
  obtain ⟨_,_,_,hd,nd,dr,dx,_,ar,_⟩ := x'
  obtain ⟨_,_,_,hf,nf,fr,fy,_,br,_⟩ := y'
  exact bce_separate w hp hr rr qq small hd nd dr dx ar hf nf fr fy br xa ya

#print axioms blo_pair
#print axioms blo_bound
#print axioms blo_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
