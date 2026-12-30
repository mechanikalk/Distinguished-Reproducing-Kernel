import BVNull

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c p x y z : X}

theorem bv_add (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (xa : BVAt Q e o p x a) (yb : BVAt Q e o p y b)
    (xy : IntrinsicSum Q x y z) (ab : IntrinsicSum Q a b c) : BVAt Q e o p z c := by
  obtain ⟨u,au,nu⟩ := xa
  obtain ⟨v,bv,nv⟩ := yb
  obtain ⟨t,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  exact ⟨t,bp_grid w au bv xy ab uv,bv_null_add w hp nu nv uv⟩

theorem bv_diff (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (xa : BVAt Q e o p x a) (yb : BVAt Q e o p y b)
    (xz : IntrinsicSum Q x z y) (ac : IntrinsicSum Q a c b) : BVAt Q e o p z c := by
  have grp := an_group w
  obtain ⟨u,au,nu⟩ := xa
  obtain ⟨v,bv,nv⟩ := yb
  obtain ⟨t,ut⟩ := grp.reversible.onto u v
  obtain ⟨_,ct⟩ := grp.reversible.toProbeSum.total c t
  have eq := grp.cancel (bp_grid w ac ut bv au ct) xz am_refl
  exact ⟨t,(ag_rows w am_refl am_refl eq).mp ct,bv_null_diff w hp nu nv ut⟩

/-- Scaling by a whole row preserves the original clearing denominator. -/
theorem bv_null_scale (w : rw_marked Q e o f M D P)
    (ha : Whole Q e o a) (hx : BVNull Q e o p x)
    (ax : am_mul Q e o a x z) : BVNull Q e o p z := by
  obtain ⟨d,b,_,hd,pd,hb,dx,pb⟩ := hx
  obtain ⟨t,dz,_⟩ := am_total w (cd_axis w hd) z
  obtain ⟨u,ab,_⟩ := am_total w (ad_axis w ax) b
  exact ⟨d,u,t,hd,pd,whole_mul w ha hb ab,dz,
    packet_commute w ab pb (packet_commute w dx ax dz)⟩

theorem bv_null_mul (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hx : BVNull Q e o p x) (hy : BVNull Q e o p y)
    (xy : am_mul Q e o x y z) : BVNull Q e o p z := by
  obtain ⟨d,b,_,hd,pd,hb,dx,pb⟩ := hx
  obtain ⟨a,_,_,ha,pa,hc,ay,pc⟩ := hy
  obtain ⟨l,hl,da⟩ := cd_mul w hd ha
  have pl : ¬ CountDvd Q e o p l := fun hit =>
    pa ((count_euclid w hp hd ha da hit).resolve_left pd)
  obtain ⟨t,lz,_⟩ := am_total w (cd_axis w hl) z
  obtain ⟨u,hu,pu⟩ := bp_even_times w ⟨b,hb,pb⟩ (whole_mul w (.inl hp.1) hc pc)
    (aq_quad w da xy dx ay lz)
  exact ⟨l,u,t,hl,pl,hu,lz,pu⟩

/-- With x = a + u and y = b + v the product changes by
    a v + (b u + u v). Each summand clears to a multiple of p. -/
theorem bv_mul (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ha : Whole Q e o a) (hb : Whole Q e o b)
    (xa : BVAt Q e o p x a) (yb : BVAt Q e o p y b)
    (xy : am_mul Q e o x y z) (ab : am_mul Q e o a b c) : BVAt Q e o p z c := by
  have grp := an_group w
  obtain ⟨u,au,nu⟩ := xa
  obtain ⟨v,bv,nv⟩ := yb
  have ru := az_diff_axis w (ad_axis w ab) (ad_axis w xy) au
  obtain ⟨r,av,_⟩ := am_total w (ad_axis w ab) v
  obtain ⟨_,bu,_⟩ := am_total w (am_star_axis w (whole_real w hb)) u
  obtain ⟨_,uv,_⟩ := am_total w ru v
  obtain ⟨s,uy,_⟩ := am_total w ru y
  obtain ⟨_,ay,_⟩ := am_total w (ad_axis w ab) y
  obtain ⟨t,rs⟩ := grp.reversible.toProbeSum.total r s
  have ct := az_rotate w (ag_distrib w bv ab av ay) rs (ad_right w grp au ay uy xy)
  have ns := bv_null_add w hp (bv_null_scale w hb nu bu) (bv_null_mul w hp nu nv uv)
    (ag_distrib w bv (aq_comm w bu ru) uv uy)
  exact ⟨t,ct,bv_null_add w hp (bv_null_scale w ha nv av) ns rs⟩

#print axioms bv_add
#print axioms bv_diff
#print axioms bv_null_scale
#print axioms bv_null_mul
#print axioms bv_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
