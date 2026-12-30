import BExUnit

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f r j p q a : X} {Y : X → X → Prop}

/-- If the only initial contribution is the unit, subtracting the
    stopped ones makes both running sums blank through the cutoff. -/
theorem bex_blank (w : rw_marked Q e o f M D P) (data : BOData Q e o Y)
    (unit : Y e e)
    (blank : ∀ d y, rc_count Q e o d → ¬ SameRow Q d o → ¬ SameRow Q d e →
      Within Q e o d r → Y d y → SameRow Q y o) :
    ∀ i v, rc_count Q e o i → Within Q e o i r →
      BOTotal Q e o (BSzRest Q e o (BAOnes Q e) Y) i v → SameRow Q v o := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have keep := bsz_keep w (ba_ones w) (ba_ones w)
  have start : BSzKeep Q e o (BAOnes Q e) (BAOnes Q e) e e :=
    .inl ⟨⟨o,⟨o,rc_null am_refl,(zero e).1,bo_start am_refl am_refl⟩,am_refl⟩,am_refl⟩
  intro i v _ ir total
  refine bsg_late_total w (fun b => SameRow Q b o) (fun _ bo => bo)
    (fun _ _ _ uo vo uv => am_trans (am_rev ((rc_add_zero w vo).mp uv)) uo) ?_ ir total
  rintro d u hd nd dr ⟨x,y,dx,dy,xu⟩
  have yx : SameRow Q y x := by
    rcases hs_row_cases w d e with de|ne
    · exact am_trans (data.2.2 d e y e hd nd de dy unit)
        (am_rev (keep.2.2 d e x e hd nd de dx start))
    have xo := (dx.resolve_left (fun yes => ne (bsz_first w hd nd yes.1))).2
    exact am_trans (blank d y hd nd ne dr dy) (am_rev xo)
  exact grp.cancel xu (zero x).2 yx

/-- A successful positive depth supplies an endpoint where four
    times the first divisor total is at most the square. Removing
    the unit subtracts the full triangular count, so the opposite
    signed total at that endpoint strictly exceeds the square. -/
theorem bex_small (w : rw_marked Q e o f M D P)
    (data : BOData Q e o Y) (unit : Y e e) (nj : ¬ SameRow Q j o)
    (fade : BOFades Q e o Y j) (two : IntrinsicSum Q e e p)
    (four : am_mul Q e o p p q) (neg : IntrinsicSum Q q a o) :
    ∃ n v x s, rc_count Q e o n ∧ ¬ SameRow Q n o ∧
      BOTotal Q e o (BODiv Q e o (BSzRest Q e o (BAOnes Q e) Y)) n v ∧
      am_mul Q e o a v x ∧ am_mul Q e o n n s ∧ Smaller Q e o s x := by
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hq := count_mul w hp hp four
  have nq := aq_live w four np np
  obtain ⟨n,t,y,s,hn,nn,full,qt,sq,ys⟩ := ba_small w data unit nj fade hq nq
  have keep := bsz_keep w (ba_ones w) (ba_ones w)
  have rest := bsz_rest w (ba_ones w) data
  obtain ⟨u,left⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w keep)) (rc_null am_refl) hn
  obtain ⟨v,right⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w rest)) (rc_null am_refl) hn
  have uv := bmo_loss_totals w keep rest data (fun _ _ _ _ => bsz_add w (ba_ones w) data)
    left right full
  have ha := whole_neg w (.inl hq) neg
  obtain ⟨x,av,_⟩ := am_total w (am_star_axis w (whole_real w ha)) v
  refine ⟨n,v,x,s,hn,nn,right,av,sq,?_⟩
  obtain ⟨b,uu,sn⟩ := bex_div_unit w hn sq left
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,bb⟩ := plus b b
  have qu := am_compose w four ((ri_double w two).mpr uu) ((ri_double w two).mpr bb)
  have yx := bds_reverse w neg uv qu qt av
  obtain ⟨l,yb⟩ := plus y b
  have lc := bds_harmonic_add w (within_trans w ys ⟨n,hn,sn⟩) (bo_inside w) yb bb
  exact bh_up w ⟨n,hn,nn,sn⟩ (bmo_loss_cancel w (an_swap w yb) (an_swap w yx) lc)

#print axioms bex_blank
#print axioms bex_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
