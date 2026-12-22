import OPScanSizes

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

/-- One common multiple gives both scan lengths and bounds the
    two final norms by g^g. Five squarings give g^32 below that power. -/
theorem op_scan_parameters (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b) :
    ∃ g a z t h m l q x p y c j k n v,
      rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ Smaller Q e o b g ∧ Smaller Q e o d g ∧
      (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i b → CountDvd Q e o i g) ∧
      am_mul Q e o d g a ∧ am_mul Q e o g g z ∧ am_mul Q e o z z t ∧
      am_mul Q e o t t h ∧ am_mul Q e o t h m ∧ am_mul Q e o h h l ∧
      am_mul Q e o g z q ∧ Smaller Q e o q t ∧ am_mul Q e o a m x ∧
      am_mul Q e o x g p ∧ Smaller Q e o p l ∧ am_mul Q e o d h y ∧
      am_mul Q e o x x c ∧ IntrinsicSum Q c e j ∧ am_mul Q e o y y k ∧
      IntrinsicSum Q k e n ∧ rpow_at Q e o g g v ∧
      Within Q e o j v ∧ Within Q e o n v ∧ Smaller Q e o b h := by
  obtain ⟨i,j',k',r,g,dd,ii,jj,kk,hg,ng,bg,dg,rg,all⟩ := op_scan_scale w two hb
  have hd := rc_succ (count_one w) two
  obtain ⟨a,ha,da⟩ := cd_mul w hd hg
  obtain ⟨z,hz,gg⟩ := cd_mul w hg hg
  obtain ⟨t,ht,zz⟩ := cd_mul w hz hz
  obtain ⟨h,hh',tt⟩ := cd_mul w ht ht
  obtain ⟨m,hm,th⟩ := cd_mul w ht hh'
  obtain ⟨l,hl,hh⟩ := cd_mul w hh' hh'
  obtain ⟨q,_,gq⟩ := cd_mul w hg hz
  obtain ⟨x,hx,ax⟩ := cd_mul w ha hm
  obtain ⟨p,_,xp⟩ := cd_mul w hx hg
  obtain ⟨y,hy,dy⟩ := cd_mul w hd hh'
  obtain ⟨qt,pl,xl,yl,gh⟩ := op_scan_sizes w two hg ng dg da gg zz tt th hh gq ax xp dy
  have bh := (op_bound w hh' hb).resolve_left (fun h' => read_no_back w bg (within_trans w gh h'))
  obtain ⟨c,_,xx⟩ := cd_mul w hx hx
  obtain ⟨k,_,yy⟩ := cd_mul w hy hy
  obtain ⟨j,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  obtain ⟨n,ke⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨u,_,ll⟩ := cd_mul w hl hl
  obtain ⟨v,_,gv,_⟩ := rpow_total w (cd_axis w hg) hg
  have gz := rpow_succ (rpow_one w (cd_axis w hg)) two gg
  have gt := rpow_add w gz gz dd zz
  have gh' := rpow_add w gt gt ii tt
  have gl := rpow_add w gh' gh' jj hh
  have gu := rpow_add w gl gl kk ll
  obtain ⟨s,hs,_,us⟩ := op_pow_rise w hg (read_smaller_back w two dg) gu gv rg
  have uv : Within Q e o u v := ⟨s,hs,us⟩
  have nl := op_pow_live w ng gl
  exact ⟨g,a,z,t,h,m,l,q,x,p,y,c,j,k,n,v,hg,ng,bg,dg,all,da,gg,zz,tt,th,hh,gq,qt,ax,xp,pl,dy,
    xx,ce,yy,ke,gv,within_trans w (op_scan_norm w hx hl nl xl xx ce ll) uv,
    within_trans w (op_scan_norm w hy hl nl yl yy ke ll) uv,bh⟩

#print axioms op_scan_parameters
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
