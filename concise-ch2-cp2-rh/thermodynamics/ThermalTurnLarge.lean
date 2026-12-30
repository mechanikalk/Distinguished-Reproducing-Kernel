import ThermalPairedReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Compare the two factors successively, allowing equality or zero. -/
theorem thermal_turn_le_mul (w : rw_marked Q e o f M D P)
    (px : ro_real_square Q e o x) (pb : ro_real_square Q e o b)
    (xa : RadialLe Q e o x a) (yb : RadialLe Q e o y b)
    (xy : am_mul Q e o x y z) (ab : am_mul Q e o a b c) :
    RadialLe Q e o z c := by
  have rb := am_star_axis w (ro_self w pb)
  obtain ⟨_,xb,_⟩ := am_total w (ad_axis w xy) b
  exact thermal_le_trans w (thermal_le_scale w px yb xy xb)
    (thermal_le_scale w pb xa (aq_comm w xb rb) (aq_comm w ab rb))

/-- If 2n² reaches the unit, then
    t² ≥ 2n gives t⁴ ≥ 2 and the nonnegative trace exceeds one. -/
theorem thermal_turn_fourth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (nn : IntrinsicSum Q n n i)
    (nn' : am_mul Q e o n n j) (jj : IntrinsicSum Q j j k)
    (pn : ro_real_square Q e o n) (high : RadialLe Q e o e k)
    (pt : ro_real_square Q e o t) (tt : am_mul Q e o t t d)
    (id' : RadialLe Q e o i d) (dd : am_mul Q e o d d l) :
    RadialLe Q e o r l ∧ ro_less Q e o e t := by
  have group := an_group w
  have pi := ro_add w pn pn nn
  have pd := ro_product w pt pt tt
  obtain ⟨_,ni,_⟩ := am_total w (ad_axis w nn') i
  have nk := am_move w ni am_refl am_refl (group.single (ag_distrib w nn nn' nn' ni) jj)
  obtain ⟨_,ii,_⟩ := am_total w (am_star_axis w (ro_self w pi)) i
  have kk := ad_right w group nn nk nk ii
  have rl := thermal_le_trans w (thermal_le_add w high high two kk)
    (thermal_turn_le_mul w pi pd id' id' ii dd)
  have bad : RadialLe Q e o t e → False := by
    intro te
    have de := thermal_turn_le_mul w pt (ro_unit w).1 te te tt am_one_left
    have le := thermal_turn_le_mul w pd (ro_unit w).1 de de dd am_one_left
    exact ro_strict w (thermal_strict_weak w (roc_next w two) (thermal_le_trans w rl le)) am_refl
  refine ⟨rl,?_⟩
  rcases ro_total w (ro_self w (ro_unit w).1) (ro_self w pt) with eq|lt|gt
  · exact (bad (thermal_le_same w (am_rev eq))).elim
  · exact lt
  exact (bad (thermal_weak gt)).elim

/-- On the interval from one to two, factor t⁴ − 1 twice.
    The product (1 + t²)(1 + t) is at most the count (1 + 2²)(1 + 2). -/
theorem thermal_turn_factor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (pt : ro_real_square Q e o t)
    (tt : am_mul Q e o t t d) (dd : am_mul Q e o d d l)
    (rl : RadialLe Q e o r l) (tr : RadialLe Q e o t r)
    (eg : IntrinsicSum Q e g t) (pg : ro_positive Q e o g) :
    ∃ B v, rc_count Q e o B ∧ am_mul Q e o B g v ∧ RadialLe Q e o e v := by
  have group := an_group w
  have add := group.reversible.toProbeSum.total
  have pu := (ro_unit w).1
  have pr := ro_add w pu pu two
  have pd := ro_product w pt pt tt
  have same : RadialLe Q e o e e := thermal_le_same w am_refl
  obtain ⟨c,rr,_⟩ := am_total w (am_star_axis w (ro_self w pr)) r
  have dc := thermal_turn_le_mul w pt pr tr tr tt rr
  obtain ⟨s,es⟩ := add e t
  obtain ⟨h,eh⟩ := add e d
  obtain ⟨x,ex⟩ := add e r
  obtain ⟨y,ey⟩ := add e c
  obtain ⟨a,ea⟩ := group.reversible.onto e d
  obtain ⟨b,eb⟩ := group.reversible.onto e l
  have sg := thermal_square_change w pu pt am_one_left tt es eg ea
  have ha := thermal_square_change w pu pd am_one_left dd eh ea eb
  obtain ⟨_,hs,_⟩ := am_total w (ad_axis w ha) s
  have cr := rc_succ (count_one w) two
  have cx := count_add w (count_one w) cr ex
  have cy := count_add w (count_one w) (count_mul w cr cr rr) ey
  obtain ⟨B,yx,_⟩ := am_total w (am_star_axis w (ro_self w (roc_nonnegative w cy))) x
  have bound := thermal_turn_le_mul w (ro_add w pu pd eh) (roc_nonnegative w cx)
    (thermal_le_add w same dc eh ey) (thermal_le_add w same tr es ex) hs yx
  obtain ⟨v,bg,_⟩ := am_total w (am_closed w yx (am_star_axis w (ro_self w (roc_nonnegative w cx)))) g
  have rg := am_star_axis w (ro_self w pg.1)
  have bv := thermal_le_scale w pg.1 bound (aq_comm w (am_compose w hs sg ha) rg) (aq_comm w bg rg)
  exact ⟨B,v,count_mul w cy cx yx,bg,thermal_le_trans w (thermal_le_cancel w two eb rl) bv⟩

/-- The positive excess of the trace over one can be amplified
    to at least one by a recovered count. -/
theorem thermal_turn_large (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (nn : IntrinsicSum Q n n i)
    (nn' : am_mul Q e o n n j) (jj : IntrinsicSum Q j j k)
    (pn : ro_real_square Q e o n) (high : RadialLe Q e o e k)
    (pt : ro_real_square Q e o t) (tt : am_mul Q e o t t d)
    (id' : RadialLe Q e o i d) :
    ∃ g B v, IntrinsicSum Q e g t ∧ ro_positive Q e o g ∧ rc_count Q e o B ∧
      am_mul Q e o B g v ∧ RadialLe Q e o e v := by
  obtain ⟨_,dd,_⟩ := am_total w (am_closed w tt (ad_axis w tt)) d
  obtain ⟨rl,g,pg,eg⟩ := thermal_turn_fourth w two nn nn' jj pn high pt tt id' dd
  have pr := ro_add w (ro_unit w).1 (ro_unit w).1 two
  have cases' : RadialLe Q e o t r ∨ RadialLe Q e o r t := by
    rcases ro_total w (ro_self w pt) (ro_self w pr) with eq|lt|gt
    · exact .inl (thermal_le_same w eq)
    · exact .inl (thermal_weak lt)
    exact .inr (thermal_weak gt)
  rcases cases' with tr|rt
  · obtain ⟨B,v,cb,bg,ev⟩ := thermal_turn_factor w two pt tt dd rl tr eg pg
    exact ⟨g,B,v,eg,pg,cb,bg,ev⟩
  exact ⟨g,e,g,eg,pg,count_one w,am_one_left,thermal_le_cancel w two eg rt⟩

#print axioms thermal_turn_le_mul
#print axioms thermal_turn_fourth
#print axioms thermal_turn_factor
#print axioms thermal_turn_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
