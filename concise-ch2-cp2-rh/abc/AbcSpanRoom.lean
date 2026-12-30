import AbcSpanScale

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

/-- A common dilation m acts on all three terms. The allowance t at
    that dilation must satisfy t^d ≤ m^l h^d. -/
def AbcPowerRoom (Q : X → X → Prop) (e o a b c l d h : X) : Prop :=
  ∃ m t x y z v p r i, rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ rc_count Q e o t ∧
    am_mul Q e o m a x ∧ am_mul Q e o m b y ∧ am_mul Q e o m c z ∧
    AbcPowerSpan Q e o x y z d t ∧ rpow_at Q e o t d v ∧ rpow_at Q e o m l p ∧
    rpow_at Q e o h d r ∧ am_mul Q e o p r i ∧ Within Q e o v i

theorem abc_span_room (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hl : rc_count Q e o l)
    (ld : IntrinsicSum Q l e d) (hh : rc_count Q e o h)
    (room : AbcPowerRoom Q e o a b c l d h)
    (cl : rpow_at Q e o c l u) (hd : rpow_at Q e o h d v) : Within Q e o u v := by
  obtain ⟨m,t,x,y,z,s,p,R,i,hm,nm,ht,ma,mb,mc,span,td,ml,hR,pR,si⟩ := room
  exact abc_span_scale w point.1 point.2.1 point.2.2.2.2.2.1 (abc_positive w point).2.1
    hm nm ht ma mb mc hl ld span td (abc_power_count w hh hd) ml
    (am_move w pR am_refl (rpow_unique w hR hd) am_refl) si cl

/-- The unscaled interval is always an admissible choice when its
    two powers fit. No scale has to be supplied as a premise. -/
theorem abc_span_unscaled (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (ld : IntrinsicSum Q l e d) (hh : rc_count Q e o h)
    (span : AbcPowerSpan Q e o a b c d h) : AbcPowerRoom Q e o a b c l d h := by
  have el : rpow_at Q e o e l e :=
    hl (fun i => rpow_at Q e o e i e)
      (fun _ io => rpow_null am_unit io am_refl)
      (fun _ _ prev step => rpow_succ prev step am_one_left)
  obtain ⟨v,_,hd,_⟩ := rpow_total w (cd_axis w hh) (rc_succ hl ld)
  exact ⟨e,h,a,b,c,v,e,v,v,count_one w,am_one_live w,hh,am_one_left,am_one_left,
    am_one_left,span,hd,el,hd,am_one_left,abc_within_self w v⟩

#print axioms AbcPowerRoom
#print axioms abc_span_room
#print axioms abc_span_unscaled
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
