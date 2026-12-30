import RHColumns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n z u v h g x y j k r s p q : X}

/-- The sum of two scalar multiples on the recovered axis. -/
def Combination (Q : X → X → Prop) (e o a b u v t : X) : Prop :=
  ∃ m n, am_mul Q e o a u m ∧ am_mul Q e o b v n ∧ IntrinsicSum Q m n t

theorem combine_total (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (u v : X) :
    ∃ t, Combination Q e o a b u v t := by
  obtain ⟨m,au,_⟩ := am_total w ra u
  obtain ⟨n,bv,_⟩ := am_total w rb v
  obtain ⟨t,mn⟩ := (an_group w).reversible.toProbeSum.total m n
  exact ⟨t,m,n,au,bv,mn⟩

/-- The initial columns (1,1) and (0,1) give (a,a+b). -/
theorem combine_start (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (sum : IntrinsicSum Q a b c) :
    Combination Q e o a b e o a ∧ Combination Q e o a b e e c :=
  ⟨⟨a,o,am_one_right w ra,am_zero_right w rb,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).2⟩,
    ⟨a,b,am_one_right w ra,am_one_right w rb,sum⟩⟩

/-- A common step preserves every linear combination of the columns.
    All four representatives can be chosen independently. -/
theorem combine_step (w : rw_marked Q e o f M D P)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k)
    (cu : Combination Q e o a b u v r) (ch : Combination Q e o a b h g s)
    (cx : Combination Q e o a b x y p) (cj : Combination Q e o a b j k q) :
    NormStep Q e o z n r s p q := by
  obtain ⟨U,M,zu,hj,nu,mx⟩ := one
  obtain ⟨V,N,zv,gk,nv,ny⟩ := two
  obtain ⟨_,_,au,bv,uv⟩ := cu
  obtain ⟨_,_,ah,bg,hg⟩ := ch
  obtain ⟨_,_,ax,by',xy⟩ := cx
  obtain ⟨_,_,aj,bk,jk⟩ := cj
  have ra := ad_axis w au
  have rb := ad_axis w bv
  obtain ⟨_,aU,_⟩ := am_total w ra U
  obtain ⟨_,bV,_⟩ := am_total w rb V
  obtain ⟨_,aM,_⟩ := am_total w ra M
  obtain ⟨_,bN,_⟩ := am_total w rb N
  obtain ⟨Z,zr,_⟩ := am_total w (ad_axis w zu) r
  obtain ⟨T,nr,_⟩ := am_total w (ad_axis w nu) r
  have splitZ := ag_distrib w uv (packet_commute w au zu aU) (packet_commute w bv zv bV) zr
  have splitN := ag_distrib w uv (packet_commute w au nu aM) (packet_commute w bv nv bN) nr
  exact ⟨Z,T,zr,raq_medial w (ag_distrib w hj ah aU aj) (ag_distrib w gk bg bV bk) hg splitZ jk,
    nr,raq_medial w (ag_distrib w mx aM aj ax) (ag_distrib w ny bN bk by') splitN jk xy⟩

#print axioms Combination
#print axioms combine_total
#print axioms combine_start
#print axioms combine_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
