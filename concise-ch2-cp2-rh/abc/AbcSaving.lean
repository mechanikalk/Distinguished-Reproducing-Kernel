import AbcColumns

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

variable {A B C E F G H I J K L N R S T U V W Y Z : X}

/-- The length deficit in a short description gives a strict
    exception at the same index. No minimality of bases is used. -/
theorem abc_short_exception (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (short : AbcShort Q e o k a b c)
    (kd : IntrinsicSum Q k e d) (cx : rpow_at Q e o c k x) (ry : rpow_at Q e o r d y) :
    Smaller Q e o y x := by
  obtain ⟨D',j,B,l,p,q,s,v,z,kD,_,⟨hB,eB,i,_,bi,_,ic,_⟩,lp,pq,cols,vz,zk⟩ := short
  obtain ⟨groups,_,t,u,vt,bu,su⟩ := abc_columns_bounds w hB eB lp pq cols
  obtain ⟨_,ns,rs⟩ := abc_group_radical w point groups
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have hk := rpow_count cx
  have hd := rpow_count ry
  have nd := roc_live w hk kd
  have nb := abc_digits_base_live w eB
  obtain ⟨A,bA,hA,nA,_⟩ := abc_power w hB nb hk
  have bz := rpow_move w bu am_refl ((an_group w).single vt vz) am_refl
  have uA := (abc_index_strict w hB eB bz bA).mp zk
  have rA := (abc_order w hA hr).resolve_left (fun ar =>
    read_no_back w uA (within_trans w ar (within_trans w (divisor_within w hr ns rs) su)))
  obtain ⟨E,ae,_,_,_⟩ := abc_power w hA nA hd
  have ye := abc_power_strict w hr nr hA nA rA nd ry ae
  have bd := rpow_move w bi am_refl ((an_group w).single kD kd) am_refl
  have hi := abc_power_count w hB bd
  obtain ⟨G,_,ig,_⟩ := rpow_total w (cd_axis w hi) hk
  obtain ⟨H,_,kh⟩ := cd_mul w hk hd
  have ge := rpow_unique w (abc_power_iterate w bd ig (aq_comm w kh (cd_axis w hd)))
    (abc_power_iterate w bA ae kh)
  have ex := abc_power_mono w hi hc ic (rpow_move w ig am_refl am_refl ge) cx
  exact (abc_order w (abc_power_count w hc cx) (abc_power_count w hr ry)).resolve_left
    (fun xy => read_no_back w ye (within_trans w ex xy))

theorem abc_tail_digits (w : rw_marked Q e o f M D P) (bound : AbcTail Q e o) :
    AbcDigitBound Q e o := by
  intro k hk nk
  obtain ⟨h,hh,nh,check⟩ := bound k hk nk
  refine ⟨h,hh,nh,?_⟩
  intro a b c ha hb na nb cop sum short
  have hc := count_add w ha hb sum
  have nc := fun co => na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
    ((ag_rows w am_refl am_refl co).mp sum)).1
  obtain ⟨t,ht,ab⟩ := cd_mul w ha hb
  obtain ⟨n,hn,tc⟩ := cd_mul w ht hc
  obtain ⟨r,rad⟩ := abc_radical_exists w hn (aq_live w tc (aq_live w ab na nb) nc)
  have point : AbcPoint Q e o a b c n r := ⟨ha,hb,na,nb,cop,sum,⟨t,ab,tc⟩,rad⟩
  obtain ⟨d,kd⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨x,cx,_⟩ := abc_power w hc nc hk
  obtain ⟨y,_,ry,_⟩ := rpow_total w (cd_axis w rad.1) (rc_succ hk kd)
  exact check _ _ _ _ _ _ _ _ point kd cx ry (abc_short_exception w point short kd cx ry)

#print axioms abc_short_exception
#print axioms abc_tail_digits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
