import AbcVolume

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {B H R : X}

/-- Three independent count parameters. Widths are measured in places
    at a common base. Reserve one place for the omitted term. -/
def AbcSpan (Q : X → X → Prop) (e o l p q h u d k : X) : Prop :=
  am_mul Q e o q l h ∧ ∃ a t i j z, IntrinsicSum Q p p a ∧ IntrinsicSum Q a p u ∧
    IntrinsicSum Q p q t ∧ IntrinsicSum Q t t d ∧ IntrinsicSum Q l l i ∧
    IntrinsicSum Q i i j ∧ IntrinsicSum Q d j z ∧ IntrinsicSum Q z e k

theorem abc_span (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (hp : rc_count Q e o p) (hq : rc_count Q e o q) :
    ∃ h u d k, AbcSpan Q e o l p q h u d k ∧ rc_count Q e o h ∧ rc_count Q e o u ∧
      rc_count Q e o d ∧ rc_count Q e o k := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,hh,ql⟩ := cd_mul w hq hl
  obtain ⟨a,pp⟩ := plus p p
  obtain ⟨u,ap⟩ := plus a p
  obtain ⟨t,pq⟩ := plus p q
  obtain ⟨d,tt⟩ := plus t t
  obtain ⟨i,ll⟩ := plus l l
  obtain ⟨j,ii⟩ := plus i i
  obtain ⟨z,dj⟩ := plus d j
  obtain ⟨k,zk⟩ := plus z e
  have ht := count_add w hp hq pq
  have hd := count_add w ht ht tt
  have hi := count_add w hl hl ll
  exact ⟨h,u,d,k,⟨ql,a,t,i,j,z,pp,ap,pq,tt,ll,ii,dj,zk⟩,hh,
    count_add w (count_add w hp hp pp) hp ap,hd,
    rc_succ (count_add w hd (count_add w hi hi ii) dj) zk⟩

/-- Read the same product first by its factors' leading positions
    and then by the height and radical ceilings. -/
theorem abc_volume_width (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (cost : AbcCost Q e o l n r s)
    (nl : ¬ SameRow Q l o) (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (ql : am_mul Q e o q l h) (pp : IntrinsicSum Q p p i) (ip : IntrinsicSum Q i p u)
    (pq : IntrinsicSum Q p q t) (tt : IntrinsicSum Q t t d) (dt : IntrinsicSum Q d t g)
    (hq : rc_count Q e o q) (bh : rpow_at Q e o B h H) (br : rpow_at Q e o B u R)
    (cH : Within Q e o c H) (rR : Within Q e o r R) (floor : AbcFloorPower Q e o B s v) :
    Within Q e o v g := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,qq⟩ := plus q q
  obtain ⟨m,jq⟩ := plus j q
  have ij := raq_medial w pq pq pp qq tt
  have um := raq_medial w ij pq ip jq dt
  have nB := abc_digits_base_live w eB
  obtain ⟨Y,by',hY,nY,_⟩ := abc_power w hB nB hq
  obtain ⟨z,hz,yy⟩ := cd_mul w hY hY
  obtain ⟨x,hx,zy⟩ := cd_mul w hz hY
  have hR := abc_power_count w hB br
  obtain ⟨T,_,Rx⟩ := cd_mul w hR hx
  have bt := rpow_add w br (rpow_add w (rpow_add w by' by' qq yy) by' jq zy) um Rx
  obtain ⟨_,_,_,sl,_⟩ := cost.2.2
  obtain ⟨Z,_,yz,_⟩ := rpow_total w (cd_axis w hY) (rpow_count sl)
  have yH := rpow_move w yz am_refl am_refl (rpow_unique w (abc_power_iterate w by' yz ql) bh)
  have st := abc_volume w point cost hY nY yH hR (abc_power_live w hB nB br) cH rR yy zy Rx nl
  obtain ⟨_,_,bv,bs⟩ := floor
  exact (abc_index_order w hB eB bv bt).mpr (within_trans w bs st)

#print axioms AbcSpan
#print axioms abc_span
#print axioms abc_volume_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
