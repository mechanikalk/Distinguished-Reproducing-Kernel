import AbcCommonColumn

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

/-- Use the four readings at any positive iterate. The competing
    rows are reached from c in k steps and from the base in k+1. -/
def AbcEarlyHeight (Q : X → X → Prop) (e o k c : X) : Prop :=
  ∃ a b s l x y j,
    rc_count Q e o a ∧ rc_count Q e o b ∧ (¬ SameRow Q a o) ∧ (¬ SameRow Q b o) ∧
    IntrinsicSum Q a b c ∧ rc_count Q e o s ∧ (¬ SameRow Q s o) ∧
    IntrinsicSum Q k e l ∧ rpow_at Q e o c k x ∧ rpow_at Q e o s l y ∧
    Smaller Q e o y x ∧ (¬ SameRow Q j o) ∧ AbcWindowHit Q e o j a b c s

/-- Identify the selected heights in both directions. Moving a hit
    to the endpoint c supplies coprimality and the least base.
    Conversely that base gives a hit at this very endpoint. -/
theorem abc_common_height (w : rw_marked Q e o f M D P) :
    AbcEarlyHeight Q e o k c ↔
      ∃ a b n r l x y, AbcPoint Q e o a b c n r ∧ IntrinsicSum Q k e l ∧
        rpow_at Q e o c k x ∧ rpow_at Q e o r l y ∧ Smaller Q e o y x := by
  constructor
  · rintro ⟨a,b,s,l,x,y,j,ha,hb,na,nb,sum,hs,ns,kl,ck,sl,yx,nj,hit⟩
    have hc := count_add w ha hb sum
    obtain ⟨t,clock⟩ := abc_window_clock w hc
    have cc := abc_within_self w c
    have now := abc_window_early w ha hb na nb sum hs nj hit clock cc
    obtain ⟨n,r,point,rs⟩ := (abc_window_hit w clock ha hb na nb sum cc hs).mp now
    obtain ⟨_,_,_,_,hr,nr,_⟩ := abc_positive w point
    obtain ⟨z,rl,hz,_⟩ := abc_power w hr nr (rpow_count sl)
    have zy := abc_power_mono w hr hs (divisor_within w hr ns rs) rl sl
    exact ⟨a,b,n,r,l,x,z,point,kl,ck,rl,abc_smooth_above w hz (abc_power_count w hc ck) zy yx⟩
  rintro ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨t,clock⟩ := abc_window_clock w hc
  exact ⟨a,b,r,l,x,y,t,point.1,point.2.1,point.2.2.1,point.2.2.2.1,
    point.2.2.2.2.2.1,hr,nr,kl,ck,rl,yx,clock.2.1,
    (abc_window_first w clock point (abc_within_self w c)).1⟩

/-- One column per index. Each image can supply its own incident
    name. There is no height cutoff in this condition. -/
def AbcCommonTest (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ k, rc_count Q e o k → (¬ SameRow Q k o) →
    ∃ v, AbcCommonColumn Q e o (AbcEarlyHeight Q e o k) v

theorem abc_common_test (w : rw_marked Q e o f M D P) :
    AbcUniform Q e o ↔ AbcCommonTest Q e o := by
  refine (abc_tail_iff w).trans ⟨?_,?_⟩
  · intro tail k hk nk
    obtain ⟨h,hh,nh,all⟩ := tail k hk nk
    refine (abc_common_column_iff w _).mpr ⟨h,hh,nh,?_⟩
    intro c _ _ hit
    obtain ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩ := (abc_common_height w).mp hit
    exact all a b c n r l x y point kl ck rl yx
  intro test k hk nk
  obtain ⟨h,hh,nh,all⟩ := (abc_common_column_iff w _).mp (test k hk nk)
  refine ⟨h,hh,nh,?_⟩
  intro a b c n r l x y point kl ck rl yx
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  exact all c hc nc ((abc_common_height w).mpr ⟨a,b,n,r,l,x,y,point,kl,ck,rl,yx⟩)

#print axioms AbcEarlyHeight
#print axioms abc_common_height
#print axioms AbcCommonTest
#print axioms abc_common_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
