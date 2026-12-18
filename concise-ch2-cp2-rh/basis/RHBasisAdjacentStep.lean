import RHBasisAdjacentScale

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- The original step gives u b = −g a where u = j(j+1) and
    g = (n+1−j)(n+1+j). No comparison of j and n is needed. -/
theorem basis_adjacent_raw (w : rw_marked Q e o f M D P)
    (label : ZLabel Q e o n l) (step : ZStep Q e o l i j a b)
    (jk : IntrinsicSum Q j e k) (nm : IntrinsicSum Q n e m)
    (jd : IntrinsicSum Q j d m) (js : IntrinsicSum Q j m s)
    (ds : am_mul Q e o d s g) (prod : am_mul Q e o j k u)
    (ga : am_mul Q e o g a y) (ub : am_mul Q e o u b z) :
    IntrinsicSum Q z y o := by
  obtain ⟨k',t,q,r,v,ij,jk',ik',lq,qa,jk'',vb⟩ := step
  have group := an_group w
  have tg := basis_adjacent_gap w ⟨j,k',ij,jk',ik'⟩ label ij nm jd js ds
  obtain ⟨p,qp⟩ := group.reversible.toProbeSum.total q g
  have po := group.cancel (az_rotate w lq qp tg)
    (group.reversible.toProbeSum.zero (ra_origin w) l).2 am_refl
  have qg := (ag_rows w am_refl am_refl po).mp qp
  have ry := ad_right w group qg qa ga am_zero_left
  have vu := am_congr w jk'' prod am_refl (group.single jk' jk)
  exact (ag_rows w (am_congr w vb ub vu am_refl) am_refl am_refl).mp ry

/-- It is legitimate to use the very same coefficient equation for
    the scaled bands, including the initial zero of the tail. -/
theorem basis_scaled_step (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (hi : rc_count Q e o i)
    (ij : IntrinsicSum Q i e j) (jk : IntrinsicSum Q j e k)
    (nm : IntrinsicSum Q n e m) (jd : IntrinsicSum Q j d m) (js : IntrinsicSum Q j m s)
    (ds : am_mul Q e o d s g) (prod : am_mul Q e o j k u)
    (first : BasisScaled Q e o n i a) (second : BasisScaled Q e o n j b)
    (ga : am_mul Q e o g a y) (ub : am_mul Q e o u b z) :
    IntrinsicSum Q z y o := by
  obtain ⟨_,x,nm',⟨l,label,path⟩,mx'⟩ := first
  obtain ⟨_,v,nm'',entry,mv'⟩ := second
  have mx := am_move w mx' ((an_group w).single nm' nm) am_refl am_refl
  have mv := am_move w mv' ((an_group w).single nm'' nm) am_refl am_refl
  have rl := am_star_axis w (rc_self w (zlabel_count w hn label))
  obtain ⟨c,rc,step⟩ := zstep_total w rl hi (zcoeff_axis path) ij
  have eq := basis_entry_unique w pin hn entry ⟨l,label,zcoeff_next hi rc path step⟩
  subst c
  obtain ⟨p,gx,_⟩ := am_total w (ad_axis w ga) x
  obtain ⟨q,uv,_⟩ := am_total w (ad_axis w ub) v
  have qp := basis_adjacent_raw w label step jk nm jd js ds prod gx uv
  exact ag_distrib w qp (raq_cross w uv mv ub) (raq_cross w gx mx ga)
    (am_zero_right w (ad_axis w mx))

/-- Two adjacent steps have a common multiple. Only u is cancelled,
    so a vanishing degree difference never obstructs transport. -/
theorem basis_adjacent_cancel (w : rw_marked Q e o f M D P)
    (nu : ¬ SameRow Q u o) (rd : Aligned Q e d) (rs : Aligned Q e s)
    (st : am_mul Q e o s t a) (dt : am_mul Q e o d t b)
    (ux : am_mul Q e o u x p) (uy : am_mul Q e o u y q)
    (pa : IntrinsicSum Q p a o) (qb : IntrinsicSum Q q b o)
    (dx : am_mul Q e o d x z) : am_mul Q e o s y z := by
  obtain ⟨v,sy,_⟩ := am_total w rs y
  obtain ⟨i,dp,_⟩ := am_total w rd p
  obtain ⟨j,sq,_⟩ := am_total w rs q
  obtain ⟨l,da,_⟩ := am_total w rd a
  have il := ag_distrib w pa dp da (am_zero_right w rd)
  have jl := ag_distrib w qb sq (raq_cross w dt st da) (am_zero_right w rs)
  have ji := an_unique w (an_swap w jl) (an_swap w il)
  have vz := (am_cancel w nu (raq_cross w sy uy sq) (raq_cross w dx ux dp)).mpr ji
  exact am_move w sy am_refl am_refl vz

#print axioms basis_adjacent_raw
#print axioms basis_scaled_step
#print axioms basis_adjacent_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
