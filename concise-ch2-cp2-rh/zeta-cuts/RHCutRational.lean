import RHCutNested
import RHZonalRational

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

theorem cut_rat_power (w : rw_marked Q e o f M D P) (rx : ZRational Q e o x) (pow : rpow_at Q e o x k y) :
    ZRational Q e o y := by
  refine rpow_induct pow (fun _ y => ZRational Q e o y) ?_
    (fun _ _ _ _ _ ih _ mul => zr_mul w rx ih mul)
  intro _ u _ ue
  exact zr_whole w (.inl (count_move w (count_one w) (am_rev ue)))

theorem cut_rat_term (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (cx : rc_count Q e o x) (px : ro_positive Q e o x)
    (read : K x x c) (term : CutWeight Q e o K k j c t) : ZRational Q e o t := by
  obtain ⟨u,v,a,b,g,h,xu,uv,uk,vj,ab,uu,hg⟩ := cut_decode w kval px read term
  have ru : ZRational Q e o u := ⟨x,e,cx,px.2,.inl (count_one w),xu⟩
  have rv := zr_sub w (zr_whole w (.inl (count_one w))) ru uv
  exact zr_mul w (zr_mul w ru ru uu)
    (zr_mul w (cut_rat_power w ru uk) (cut_rat_power w rv vj) ab) hg

theorem cut_rat_ends (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (one : CutInterval Q e o K k j n s h) :
    ZRational Q e o s ∧ ZRational Q e o h := by
  obtain ⟨cn,pn,_⟩ := cut_data w kval one
  obtain ⟨sum,r,nr,sr⟩ := one
  have rs : ZRational Q e o s := by
    refine cut_induct sum (fun _ x => ZRational Q e o x)
      (fun _ _ _ yo => zr_whole w (.inl (rc_null yo))) ?_
    intro x y _ _ _ _ cx _ prev xy read term add
    have py := ro_rise w (roc_nonnegative w cx) (ro_unit w) xy
    exact zr_add w prev (cut_rat_term w kval (rc_succ cx xy) py read term) add
  exact ⟨rs,zr_add w rs ⟨n,e,cn,pn.2,.inl (count_one w),nr⟩ sr⟩

#print axioms cut_rat_power
#print axioms cut_rat_term
#print axioms cut_rat_ends
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
