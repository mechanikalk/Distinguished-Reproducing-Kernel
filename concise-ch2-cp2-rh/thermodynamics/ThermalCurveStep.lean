import ThermalSubdivision
import ThermalRatioGap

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

/-- Compare the two curvature components at successive form diagonals.
    Writing H=h+1 the two increases are h+H and h+3c respectively.
    Only the two shell identities enter. -/
theorem thermal_curve_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) (cj : IntrinsicSum Q c j d)
    (HH : am_mul Q e o H H C) (HC : am_mul Q e o H C E) (CJ : IntrinsicSum Q C J E)
    (he : IntrinsicSum Q h e H) :
    ∃ l v t, IntrinsicSum Q h H l ∧ IntrinsicSum Q c l C ∧
      am_mul Q e o s c v ∧ IntrinsicSum Q h v t ∧ IntrinsicSum Q j t J := by
  have plus := (an_group w).reversible.toProbeSum.total
  have rh := ad_axis w hh
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨g,hH,_⟩ := am_total w rh H
  have ch := ag_distrib w he hh (am_one_right w rh) hH
  have gH := ad_right w (an_group w) he hH am_one_left HH
  obtain ⟨l,hL⟩ := plus h H
  have cl := az_rotate w ch hL gH
  obtain ⟨a,ra,_⟩ := am_total w rr c
  have cc := ad_right w (an_group w) two am_one_left am_one_left ra
  obtain ⟨v,sc,_⟩ := am_total w (an_sum_axis w rr am_unit three) c
  have ac := ad_right w (an_group w) three ra am_one_left sc
  obtain ⟨p,hl,_⟩ := am_total w rh l
  have cp := ag_distrib w hL hh hH hl
  have ha := az_rotate w (an_swap w ch) cc (an_swap w cp)
  obtain ⟨_,hC,_⟩ := am_total w rh C
  have j' := (an_group w).cancel (an_swap w (ad_right w (an_group w) he hC am_one_left HC)) CJ am_refl
  have dp := ag_distrib w cl hc hl (am_move w hC am_refl am_refl j')
  obtain ⟨t,pc⟩ := plus p c
  exact ⟨l,v,t,hL,cl,sc,az_rotate w ha ac pc,az_rotate w (an_swap w cj) (an_swap w pc) dp⟩

/-- The response C of the spread channel is a square. A strict
    increase in its nonnegative side is detected even at zero. -/
theorem thermal_side_rise (w : rw_marked Q e o f M D P)
    (nx : ro_real_square Q e o x) (xx : am_mul Q e o x x a)
    (yy : am_mul Q e o y y b) (xy : ro_less Q e o x y) : ro_less Q e o a b := by
  obtain ⟨g,pg,xg⟩ := xy
  have py := ro_rise w nx pg xg
  obtain ⟨u,yx,_⟩ := am_total w (ad_axis w yy) x
  obtain ⟨v,xv,_⟩ := am_total w (ad_axis w xx) g
  have xu := ag_distrib w xg xx xv (aq_comm w yx (ad_axis w xx))
  exact thermal_le_lt w ⟨v,ro_product w nx pg.1 xv,xu⟩
    ((ro_dilate w py yx yy).mp ⟨g,pg,xg⟩)

/-- Testing the same curvature difference against a single reading
    and its ordered pairs fixes both quantities at once. -/
theorem thermal_curve_only (w : rw_marked Q e o f M D P)
    (ps : ro_positive Q e o s) (nh : ro_real_square Q e o h)
    (hh : am_mul Q e o h h c) (sc : am_mul Q e o s c v)
    (hv : IntrinsicSum Q h v t) (nx : ro_real_square Q e o x)
    (xx : am_mul Q e o x x y) (sy : am_mul Q e o s y u)
    (xu : IntrinsicSum Q x u a) (eq : SameRow Q a t) :
    SameRow Q x h ∧ SameRow Q y c := by
  rcases ro_total w (ro_self w nx) (ro_self w nh) with xh|xh|hx
  · exact ⟨xh,am_congr w xx hh xh xh⟩
  · have uv := (ro_dilate w ps sy sc).mp (thermal_side_rise w nx xx hh xh)
    exact False.elim (ro_strict w (thermal_add_lt w xh uv xu hv) eq)
  have vu := (ro_dilate w ps sc sy).mp (thermal_side_rise w nh hh xx hx)
  exact False.elim (ro_strict w (thermal_add_lt w hx vu hv xu) (am_rev eq))

#print axioms thermal_curve_step
#print axioms thermal_side_rise
#print axioms thermal_curve_only
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
