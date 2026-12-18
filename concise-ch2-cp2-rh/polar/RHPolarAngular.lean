import RHPolarAngularParts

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
variable {h g A B C U V T : X}


/-- At the unit e, the linear term of the squared norm in direction a is
    the sum of these two ordered comparisons. -/
def PolarAngularTangent (Q : X → X → Prop) (e o a : X) :=
  ∃ z y, ap_value Q e o a e z ∧ ap_value Q e o e a y ∧ IntrinsicSum Q z y o

/-- In the returned frame the first probe is i u and the second is v + i t.
    The fixed scalars u, v, t are the three real coordinates. -/
def PolarAngularAt (Q : X → X → Prop) (e o f i a u v t : X) :=
  am_star Q e o u u ∧ am_star Q e o v v ∧ am_star Q e o t t ∧
    ∃ p q h, ap_value Q e o a e p ∧ am_mul Q e o i u p ∧
      ap_value Q e o a f q ∧ am_mul Q e o i t h ∧ IntrinsicSum Q v h q

/-- The reverse comparison is forced to be the adjoint. -/
theorem polar_angular_trace (w : rw_marked Q e o f M D P)
    (ae : ap_value Q e o a e z) (zy : am_star Q e o z y) :
    PolarAngularTangent Q e o a ↔ IntrinsicSum Q z y o := by
  have ea := ap_swap w ae zy
  constructor
  · rintro ⟨p,q,ap,aq,pq⟩
    exact (ag_rows w (ap_unique w ap ae) (ap_unique w aq ea) am_refl).mp pq
  exact fun zero => ⟨z,y,ae,ea,zero⟩

/-- Tangency removes exactly the fixed part of the e probe.
    Division by any quarter turn recovers its remaining coordinate. -/
theorem polar_angular_tangent (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    PolarAngularTangent Q e o a ↔ ∃ u v t, PolarAngularAt Q e o f i a u v t := by
  constructor
  · intro ha
    obtain ⟨p,q,b,rp,rq,bf,pb⟩ := av_coordinates w a
    obtain ⟨ae,af⟩ := ap_coordinates w pb bf rp
    obtain ⟨y,_,py,_⟩ := am_star_total w rp
    obtain ⟨u,su,iu⟩ := (polar_angular_imaginary w hi py).mp ((polar_angular_trace w ae py).mp ha)
    obtain ⟨v,t,h,sv,st,it,vh⟩ := polar_angular_split w hi rq
    exact ⟨u,v,t,su,sv,st,p,q,h,ae,iu,af,it,vh⟩
  rintro ⟨u,v,t,su,_,_,p,_,_,ae,iu,_⟩
  obtain ⟨y,_,py,_⟩ := am_star_total w ae.1
  exact (polar_angular_trace w ae py).mpr ((polar_angular_imaginary w hi py).mpr ⟨u,su,iu⟩)

/-- Every real triple occurs. The reconstructed row is i u + (v + i t) f. -/
theorem polar_angular_exist (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (su : am_star Q e o u u) (sv : am_star Q e o v v) (st : am_star Q e o t t) :
    ∃ a, PolarAngularTangent Q e o a ∧ PolarAngularAt Q e o f i a u v t := by
  have ri := turn_axis w hi
  obtain ⟨p,iu,_⟩ := am_total w ri u
  obtain ⟨h,it,_⟩ := am_total w ri t
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,vh⟩ := add v h
  have rq := an_sum_axis w (am_star_axis w sv) (am_closed w it (am_star_axis w st)) vh
  obtain ⟨b,bf,_⟩ := am_total w rq f
  obtain ⟨a,pb⟩ := add p b
  obtain ⟨ae,af⟩ := ap_coordinates w pb bf (am_closed w iu (am_star_axis w su))
  have coord : PolarAngularAt Q e o f i a u v t := ⟨su,sv,st,p,q,h,ae,iu,af,it,vh⟩
  exact ⟨a,(polar_angular_tangent w hi).mpr ⟨u,v,t,coord⟩,coord⟩

/-- Equality of the scalar coordinates is literal, while arbitrary
    tangent vectors are identified only by their full rows. -/
theorem polar_angular_same (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (ha : PolarAngularAt Q e o f i a u v t)
    (hb : PolarAngularAt Q e o f i b x y z) :
    SameRow Q a b ↔ u = x ∧ v = y ∧ t = z := by
  obtain ⟨su,sv,st,p,q,h,ae,iu,af,it,vh⟩ := ha
  obtain ⟨sx,sy,sz,r,s,k,be,ix,bf,iz,yk⟩ := hb
  constructor
  · intro ab
    obtain ⟨n,en,ii⟩ := hi
    have ni : ¬ SameRow Q i o :=
      fun h => (an_axis w en).2 ((am_zero w ii).mpr (.inl h))
    have pr := ap_unique w (ap_compat w ae ab am_refl am_refl) be
    have qs := ap_unique w (ap_compat w af ab am_refl am_refl) bf
    obtain ⟨g,_,sg,_⟩ := am_star_total w bf.1
    obtain ⟨l,sum⟩ := (an_group w).reversible.toProbeSum.total s g
    have vs := (ag_rows w am_refl am_refl qs).mp vh
    have vv := polar_angular_double w ⟨n,en,ii⟩ sg sum sv st it vs
    have yy := polar_angular_double w ⟨n,en,ii⟩ sg sum sy sz iz yk
    have vy := ri_half_unique w vv yy am_refl
    have hk := (an_group w).cancel ((ag_rows w vy am_refl am_refl).mp vs) yk am_refl
    have tz := (am_cancel w ni it iz).mpr hk
    exact ⟨pin (rw_exact pin (am_star_axis w sx)) ((am_cancel w ni iu ix).mpr pr),
      pin (rw_exact pin (am_star_axis w sy)) vy,pin (rw_exact pin (am_star_axis w sz)) tz⟩
  rintro ⟨rfl,rfl,rfl⟩
  have pr := am_congr w iu ix am_refl am_refl
  have hk := am_congr w it iz am_refl am_refl
  have qs := (an_group w).single ((ag_rows w am_refl hk am_refl).mp vh) yk
  have ne : ¬ Origin Q e := fun g => am_one_live w ((am_is_zero w).mp g)
  exact av_separate w
    (ap_equal w ne (ap_compat w ae am_refl am_refl pr) be)
    (ap_equal w (af_live w) (ap_compat w af am_refl am_refl qs) bf)

#print axioms PolarAngularTangent
#print axioms PolarAngularAt
#print axioms polar_angular_trace
#print axioms polar_angular_tangent
#print axioms polar_angular_exist
#print axioms polar_angular_same
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
