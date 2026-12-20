import AbcGroupHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m l : X}

/-- Set q = 3l, t = q + 1 and d = m + lt. The identity
    m(d + 1) + lt = ld turns lv < m(d + 1) into v + t < d.
    Removing one unit on both sides leaves v + q < k. -/
theorem abc_budget (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (ml : IntrinsicSum Q m e l) :
    ∃ p q k d j, IntrinsicSum Q l l p ∧ IntrinsicSum Q p l q ∧
      rc_count Q e o k ∧ (¬ SameRow Q k o) ∧ IntrinsicSum Q k e d ∧
      IntrinsicSum Q d e j ∧
      ∀ v z x y, rc_count Q e o v → IntrinsicSum Q v q z →
        am_mul Q e o l v x → am_mul Q e o m j y → Smaller Q e o x y → Smaller Q e o z k := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hl := rc_succ hm ml
  obtain ⟨p,ll⟩ := plus l l
  obtain ⟨q,pl⟩ := plus p l
  have hq := count_add w (count_add w hl hl ll) hl pl
  obtain ⟨t,qt⟩ := plus q e
  obtain ⟨r,hr,lt⟩ := cd_mul w hl (rc_succ hq qt)
  have nr := aq_live w lt (roc_live w hm ml) (roc_live w hq qt)
  obtain ⟨s,hs,sr⟩ := (rc_cases hr).resolve_left nr
  obtain ⟨k,ms⟩ := plus m s
  have hk := count_add w hm hs ms
  have nk : ¬ SameRow Q k o := fun ko => nm (ro_proper w
    (roc_nonnegative w hm) (roc_nonnegative w hs) ((ag_rows w am_refl am_refl ko).mp ms)).1
  obtain ⟨d,kd⟩ := plus k e
  obtain ⟨j,dj⟩ := plus d e
  have hd := rc_succ hk kd
  have mr := (rc_add_step w sr ms).mpr kd
  obtain ⟨a,_,md⟩ := cd_mul w hm hd
  obtain ⟨b,_,ld⟩ := cd_mul w hl hd
  have ad := ad_right w law ml md am_one_left ld
  refine ⟨p,q,k,d,j,ll,pl,hk,nk,kd,dj,?_⟩
  rintro v z x y hv vz lv mj ⟨g,hg,ng,xg⟩
  have am := ag_distrib w dj md (am_one_right w (cd_axis w hm)) mj
  have ry := az_rotate w (an_swap w mr) (an_swap w am) (an_swap w ad)
  obtain ⟨u,zu⟩ := plus z e
  have hu := rc_succ (count_add w hv hq vz) zu
  obtain ⟨c,_,lu⟩ := cd_mul w hl hu
  have xr := ag_distrib w ((rc_add_step w qt vz).mpr zu) lv lt lu
  have cb : Smaller Q e o c b := ⟨g,hg,ng,an_swap w (az_rotate w (an_swap w xg) xr (an_swap w ry))⟩
  obtain ⟨h,hh,nh,uh⟩ := smaller_cancel w hu hd hl lu ld cb
  obtain ⟨i,zh⟩ := plus z h
  have id' := (rc_add_step w zu (an_swap w zh)).mp (an_swap w uh)
  exact ⟨h,hh,nh,(ag_rows w am_refl am_refl (rc_injective w id' kd am_refl)).mp zh⟩

#print axioms abc_budget
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
