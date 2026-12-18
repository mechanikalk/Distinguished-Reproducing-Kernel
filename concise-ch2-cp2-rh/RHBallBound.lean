import RHTraceBalance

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

theorem partner_complement (w : rw_marked Q e o f M D P)
    (xy : hs_pair Q e o false e x e y a) :
    ∃ z, ap_value Q e o x y z ∧ IntrinsicSum Q a z e := by
  obtain ⟨z,_,h,neg,add⟩ := (hs_affine w).mp xy
  exact ⟨z,h,ro_back w add (an_swap w neg)⟩

/-- On the negative affine chart it is the mixed trace that exceeds
    the diagonal sum. Their difference is the original squared distance. -/
theorem partner_trace (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o false e x e x i) (yy : hs_pair Q e o false e y e y j)
    (xy : hs_pair Q e o false e x e y a) (yx : hs_pair Q e o false e y e x b)
    (sum : IntrinsicSum Q i j u) (tr : IntrinsicSum Q a b t) :
    ∃ d, IntrinsicSum Q u d t ∧ ro_real_square Q e o d ∧
      (SameRow Q d o ↔ SameRow Q x y) := by
  obtain ⟨n,xn,ix⟩ := partner_complement w xx
  obtain ⟨m,ym,jy⟩ := partner_complement w yy
  obtain ⟨p,xp,ap⟩ := partner_complement w xy
  obtain ⟨q,yq,bq⟩ := partner_complement w yx
  have all := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,nm⟩ := all n m
  obtain ⟨_,pq⟩ := all p q
  obtain ⟨_,ee⟩ := all e e
  obtain ⟨v,d,yv,vv,zero⟩ := plane_distance w x y
  have gap := plane_gap w xn ym yv vv xp yq nm pq
  have diag := raq_medial w ix jy sum nm ee
  have mixed := raq_medial w ap bq tr pq ee
  exact ⟨d,az_difference w (an_swap w diag) (an_swap w mixed) gap,ro_diag w vv,zero⟩

/-- With the first point in the ball, |h(x,y)|² minus h(x,x)h(y,y)
    is h(x,x) times the squared distance plus |h(x,y)−h(x,x)|².
    The other point need not lie in the ball. -/
theorem ball_cauchy (w : rw_marked Q e o f M D P)
    (ball : rball Q e o x)
    (xx : hs_pair Q e o false e x e x i) (yy : hs_pair Q e o false e y e y j)
    (xy : hs_pair Q e o false e x e y a) (yx : hs_pair Q e o false e y e x b)
    (ij : am_mul Q e o i j r) (ab : am_mul Q e o a b s) :
    ∃ g, IntrinsicSum Q r g s ∧ ro_real_square Q e o g ∧
      (SameRow Q g o ↔ SameRow Q x y) := by
  have all := (an_group w).reversible.toProbeSum.total
  have ri := hs_axis w xx
  have pi := (hs_ball w xx).mp ball
  obtain ⟨u,sum⟩ := all i j
  obtain ⟨t,tr⟩ := all a b
  obtain ⟨d,dist,nd,zero⟩ := partner_trace w xx yy xy yx sum tr
  obtain ⟨k,ii,_⟩ := am_total w ri i
  obtain ⟨l,it,_⟩ := am_total w ri t
  obtain ⟨m,iu,_⟩ := am_total w ri u
  obtain ⟨n,id',_⟩ := am_total w ri d
  obtain ⟨v,sk⟩ := all s k
  obtain ⟨p,np,lp,eq⟩ := diagonal_offset w (ro_self w pi.1) (hs_adjoint w xy yx) ii ab tr it sk
  obtain ⟨g,ng⟩ := all n p
  have mg := az_rotate w (ag_distrib w dist iu id' it) ng lp
  have gr := az_difference w mg (an_swap w sk) (ag_distrib w sum ii ij iu)
  have nn := ro_product w pi.1 nd id'
  refine ⟨g,an_swap w gr,ro_add w nn np ng,?_,?_⟩
  · intro go
    have no := (ro_proper w nn np ((ag_rows w am_refl am_refl go).mp ng)).1
    exact zero.mp (((am_zero w id').mp no).resolve_left pi.2)
  intro same
  have po := eq.mpr (hs_unique w xy (hs_move w xx am_refl am_refl am_refl same))
  exact am_trans (am_rev ((rc_add_zero w po).mp ng)) ((am_zero w id').mpr (.inr (zero.mpr same)))

#print axioms partner_complement
#print axioms partner_trace
#print axioms ball_cauchy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
