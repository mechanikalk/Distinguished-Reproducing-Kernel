import BRmReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Translating by the fixed linear coefficient leaves a positive count
    as soon as the initial count covers its negative part and a unit. -/
theorem bor_rise (w : rw_marked Q e o f M D P) (hA : Whole Q e o A) :
    ∃ b, rc_count Q e o b ∧ ¬ SameRow Q b o ∧
      ∀ y, Within Q e o b y → ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧
        IntrinsicSum Q y A v := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have start : ∃ b r, rc_count Q e o b ∧ ¬ SameRow Q b o ∧ rc_count Q e o r ∧
      ¬ SameRow Q r o ∧ IntrinsicSum Q b A r := by
    rcases hA with ha|⟨a,ha,aA⟩
    · obtain ⟨r,ar⟩ := plus A e
      exact ⟨e,r,count_one w,am_one_live w,rc_succ ha ar,roc_live w ha ar,an_swap w ar⟩
    obtain ⟨b,ae⟩ := plus a e
    have oe := (grp.reversible.toProbeSum.zero (ra_origin w) e).1
    exact ⟨b,e,rc_succ ha ae,roc_live w ha ae,count_one w,am_one_live w,bp_swap w aA oe ae⟩
  obtain ⟨b,r,hb,nb,hr,nr,br⟩ := start
  refine ⟨b,hb,nb,?_⟩
  rintro y ⟨d,hd,bd⟩
  obtain ⟨v,rd⟩ := plus r d
  refine ⟨v,count_add w hr hd rd,?_,bp_swap w br rd bd⟩
  intro vo
  exact nr (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hd)
    ((ag_rows w am_refl am_refl vo).mp rd)).1

/-- At x = l g the linear and cubic terms together have the form x v
    with v a positive count. If x is blank we can take v to be the unit.
    Otherwise the nonzero square x² covers its positive divisor l. -/
theorem bor_factor (w : rw_marked Q e o f M D P) (hA : Whole Q e o A)
    (hl : rc_count Q e o l) (hg : Whole Q e o g) (lg : am_mul Q e o l g x)
    (late : ∀ y, Within Q e o l y → ∃ v, rc_count Q e o v ∧ ¬ SameRow Q v o ∧
      IntrinsicSum Q y A v) :
    ∃ r s j v, hs_cube Q e o x r ∧ am_mul Q e o A x s ∧ IntrinsicSum Q r s j ∧
      rc_count Q e o v ∧ ¬ SameRow Q v o ∧ am_mul Q e o x v j := by
  have hx := whole_mul w (.inl hl) hg lg
  have rx := am_star_axis w (whole_real w hx)
  have rg := am_star_axis w (whole_real w hg)
  obtain ⟨y,xx,_⟩ := am_total w rx x
  obtain ⟨r,xy,_⟩ := am_total w rx y
  obtain ⟨s,Ax,_⟩ := am_total w (am_star_axis w (whole_real w hA)) x
  rcases hs_row_cases w x o with xo|nx
  · have ro := (am_zero w xy).mpr (.inl xo)
    have so := (am_zero w Ax).mpr (.inr xo)
    exact ⟨r,s,x,e,⟨y,xx,xy⟩,Ax,(rc_add_zero w so).mpr (am_trans ro (am_rev xo)),
      count_one w,am_one_live w,am_one_right w rx⟩
  obtain ⟨b,gg,_⟩ := am_total w rg g
  obtain ⟨k,hk,lb⟩ := cd_mul w hl (whole_square w hg gg)
  have dv : CountDvd Q e o l y := ⟨k,hk,
    bhc_assoc w lg (packet_commute w lg gg lb) xx⟩
  obtain ⟨v,hv,nv,yA⟩ := late y (divisor_within w hl (aq_live w xx nx nx) dv)
  obtain ⟨j,xv,_⟩ := am_total w rx v
  exact ⟨r,s,j,v,⟨y,xx,xy⟩,Ax,ag_distrib w yA xy (aq_comm w Ax rx) xv,hv,nv,xv⟩

#print axioms bor_rise
#print axioms bor_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
