import BKSign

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop}

/-- At every sufficiently large d, the first d spacings evaluated
    at 2d have sum less than −(2d)²/16. -/
def BKCancel (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ a b m k, IntrinsicSum Q e e a ∧ am_mul Q e o a a b ∧ am_mul Q e o b b m ∧
    rc_count Q e o k ∧
    ∀ d n, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o k d → IntrinsicSum Q d d n →
      ∃ u s x p, BOScan Q e o (BKAt Q e o F n) o d u ∧ am_mul Q e o n n s ∧
        am_mul Q e o m u x ∧ rc_count Q e o p ∧ Smaller Q e o s p ∧ IntrinsicSum Q x p o

theorem bk_cancel (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e)
    (thin : BOThin Q e o (BODiv Q e o F)) : BKCancel Q e o F := by
  obtain ⟨a,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have ha := rc_succ (count_one w) two
  obtain ⟨b,hb,four⟩ := cd_mul w ha ha
  have na := ri_two_live w two
  have nb := aq_live w four na na
  obtain ⟨m,hm,mag⟩ := cd_mul w hb hb
  obtain ⟨k,hk,all⟩ := thin m hm (aq_live w mag nb nb)
  refine ⟨a,b,m,k,two,four,mag,hk,?_⟩
  intro d n hd nd kd dn
  have hn := count_add w hd hd dn
  have nz : ¬ SameRow Q n o := fun no => nd (ro_proper w (roc_nonnegative w hd)
    (roc_nonnegative w hd) ((ag_rows w am_refl am_refl no).mp dn)).1
  obtain ⟨u,scan⟩ := bo_exists w (bk_at_data w data hn) (rc_null am_refl) hd
  obtain ⟨v,total⟩ := (bo_sum_data w (bo_sum_data w (bo_repeat_data w data))).1 n hn nz
  obtain ⟨x,mu,_⟩ := am_total w (cd_axis w hm) u
  obtain ⟨y,mv,_⟩ := am_total w (cd_axis w hm) v
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  have test := all n v y s hn nz (within_trans w kd ⟨d,hd,dn⟩) total mv nn
  obtain ⟨p,hp,sp,xp⟩ := bk_force w two four mag data unit hd nd dn nn scan total mu mv test
  exact ⟨u,s,x,p,scan,nn,mu,hp,sp,xp⟩

theorem bk_sign (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (cancel : BKCancel Q e o F) : ∃ n, BKDown Q e o F n := by
  obtain ⟨a,b,m,k,two,four,mag,hk,all⟩ := cancel
  have ha := rc_succ (count_one w) two
  have hb := count_mul w ha ha four
  have hm := count_mul w hb hb mag
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,kd⟩ := plus k e
  obtain ⟨n,dn⟩ := plus d d
  have hd := rc_succ hk kd
  have hn := count_add w hd hd dn
  obtain ⟨u,s,x,p,scan,nn,mu,hp,sp,xp⟩ :=
    all d n hd (roc_live w hk kd) ⟨e,count_one w,kd⟩ dn
  refine ⟨n,(bk_search w data hn).resolve_left ?_⟩
  intro up
  have hx := count_mul w hm (bk_positive w data hn up scan) mu
  have po := (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hp) xp).2
  exact read_no_back w sp ⟨s,count_mul w hn hn nn,an_swap w ((rc_add_zero w po).mpr am_refl)⟩

/-- The unit remains one at every depth. -/
theorem bk_unit (w : rw_marked Q e o f M D P)
    (unit : F e e) (path : BORepeat Q e o F j G) : G e e := by
  refine path (fun _ H => H e e) (fun _ _ => unit) ?_
  intro _ _ _ old _
  have first := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  exact bo_next (rc_null am_refl) (bo_start am_refl am_refl) first
    (.inl ⟨cd_self w (count_one w),e,old,first⟩)

#print axioms BKCancel
#print axioms bk_cancel
#print axioms bk_sign
#print axioms bk_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
