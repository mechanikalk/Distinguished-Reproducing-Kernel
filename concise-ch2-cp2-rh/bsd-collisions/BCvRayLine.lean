import BCvRayLive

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


/-- Changing the ordinate to its value on the line leaves the
    conic test unchanged at this prime. -/
theorem bcv_ray_pair (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : rc_count Q e o x) (hz : Whole Q e o z)
    (pair : BCvPair Q e o A p x y) (yz : BVAt Q e o p y z) :
    BCvPair Q e o A p x z := by
  obtain ⟨a,b,c,d,g,h,xx,xy,yy,ab,dc,ga,nh⟩ := pair
  have rz := am_star_axis w (whole_real w hz)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,xz,_⟩ := am_total w (cd_axis w hx) z
  obtain ⟨s,zz,_⟩ := am_total w rz z
  obtain ⟨t,ar⟩ := plus a r
  obtain ⟨u,ts⟩ := plus t s
  obtain ⟨v,ua⟩ := plus u A
  have br := bv_mul w hp (.inl hx) hz (bv_equal w hp am_refl) yz xy xz
  have cs := bv_mul w hp hz hz yz yz yy zz
  have dt := bv_add w hp (bv_equal w hp am_refl) br ab ar
  have gu := bv_add w hp dt cs dc ts
  obtain ⟨l,vl,nl⟩ := bv_add w hp gu (bv_equal w hp (a:=A) am_refl) ga ua
  exact ⟨a,r,s,t,u,v,xx,xz,zz,ar,ts,ua,bv_null_diff w hp nl nh (an_swap w vl)⟩

/-- On the line y = s x + t, the factor x² + y(x+y) + A has
    coefficients 1+s(s+1), (2s+1)t, t²+A. -/
theorem bcv_ray_line (w : rw_marked Q e o f M D P)
    (pair : BCvPair Q e o A p x y) (sx : am_mul Q e o s x r)
    (rt : IntrinsicSum Q r t y) (se : IntrinsicSum Q s e i)
    (si : IntrinsicSum Q s i l) (prod : am_mul Q e o s i m)
    (me : IntrinsicSum Q m e u) (lt : am_mul Q e o l t v)
    (tt : am_mul Q e o t t k) (ka : IntrinsicSum Q k A n) :
    BCvRay Q e o p u v n x := by
  obtain ⟨a,b,c,d,g,h,xx,xy,yy,ab,dc,ga,nh⟩ := pair
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rx := ad_axis w xx
  have rs := ad_axis w sx
  have rh := an_sum_axis w rs (cd_axis w (count_one w)) se
  have ri := am_closed w prod rh
  have rt' := ad_axis w tt
  obtain ⟨D₁,xy'⟩ := plus x y
  have rD := an_sum_axis w rx (ad_axis w yy) xy'
  obtain ⟨I₁,ix,_⟩ := am_total w rh x
  obtain ⟨M₁,mx,_⟩ := am_total w ri x
  obtain ⟨S₁,st,_⟩ := am_total w rs t
  obtain ⟨T₁,it,_⟩ := am_total w rh t
  obtain ⟨j,ux,_⟩ := am_total w (an_sum_axis w ri (cd_axis w (count_one w)) me) x
  obtain ⟨q,jv⟩ := plus j v
  have rq := an_sum_axis w (am_closed w ux rx) (am_closed w lt rt') jv
  obtain ⟨J₁,qx,_⟩ := am_total w rq x
  have ix' := an_swap w (ad_right w grp se sx am_one_left ix)
  have iT := defect_assoc w ix' rt xy'
  obtain ⟨P₁,sD,_⟩ := am_total w rs D₁
  have mp := ag_distrib w iT (bhc_assoc w prod ix mx) st sD
  obtain ⟨L₁,pt⟩ := plus P₁ T₁
  have mv := az_rotate w mp (ad_right w grp si st it lt) pt
  have xL := az_rotate w (an_swap w (ad_right w grp me mx am_one_left ux)) mv jv
  obtain ⟨l₁,Lx,_⟩ := am_total w (an_sum_axis w (am_closed w sD rD) (am_closed w it rt') pt) x
  obtain ⟨p₁,Px,_⟩ := am_total w (am_closed w sD rD) x
  obtain ⟨t₁,Tx,_⟩ := am_total w (am_closed w it rt') x
  obtain ⟨z,Dt,_⟩ := am_total w rD t
  obtain ⟨w₁,Dy,_⟩ := am_total w rD y
  have Dr := packet_commute w (aq_comm w sx rx) (aq_comm w sD rD) (aq_comm w Px rx)
  have tI := bhc_assoc w (aq_comm w it rt') ix Tx
  have Tk := ag_distrib w iT tI tt (aq_comm w Dt rt')
  have Lk := defect_assoc w (ad_right w grp pt Px Tx Lx) Tk (ag_distrib w rt Dr Dt Dy)
  have yg := az_rotate w ab (ad_right w grp xy' xy yy Dy) dc
  have Jk := defect_assoc w (ad_right w grp xL xx Lx qx) Lk yg
  exact ⟨j,q,J₁,h,ux,jv,qx,az_rotate w Jk ka ga,nh⟩

#print axioms bcv_ray_pair
#print axioms bcv_ray_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
