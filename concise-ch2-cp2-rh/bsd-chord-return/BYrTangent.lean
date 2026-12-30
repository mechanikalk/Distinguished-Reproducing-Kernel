import BYqModel

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B r ρ : X}

/-- Keep the ordinate and intercept of the tangent constructed in
    bpo_tangent_line. The slope in the chord itself satisfies
    a (ρ + ρ) = 3 r² + A, even if its third position also equals r. -/
theorem byr_tangent (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B r ρ) (ny : ¬ SameRow Q ρ o) :
    ∃ i j a c g p, BCuChord Q e o A B r ρ r ρ i j a c ∧
      BCuQuot Q e o A r r g ∧ IntrinsicSum Q ρ ρ p ∧ am_mul Q e o a p g := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rr := pt.1
  have ry := pt.2.1
  obtain ⟨g,form⟩ := bcu_quot w (zr_axis w rr) (zr_axis w rr) A
  obtain ⟨x,l,b,d,rx,rl,rb,bx,dA⟩ := id form
  have ratB := zr_mul w rr (zr_add w rr rr rl) rb
  have rg := zr_add w (zr_add w ratB (zr_mul w rr rr rx) bx) (zr_whole w hA) dA
  obtain ⟨p,yy⟩ := plus ρ ρ
  have rp := zr_add w ry ry yy
  have np : ¬ SameRow Q p o := fun po =>
    ny (ri_half_unique w yy (grp.reversible.toProbeSum.zero (ra_origin w) o).1 po)
  obtain ⟨a,ap⟩ := ap_divide w (zr_axis w rp) (zr_axis w rg) np
  have ra := bp_div w rp rg np (aq_comm w ap (zr_axis w rp))
  obtain ⟨u,ar,_⟩ := am_total w (ad_axis w ap) r
  obtain ⟨c,uc⟩ := grp.reversible.onto u ρ
  have rc := zr_sub w ry (zr_mul w ra rr ar) uc
  have base : BPLineAt Q e o o a c r ρ :=
    ⟨r,u,(rc_add_zero w am_refl).mpr am_refl,ar,uc⟩
  obtain ⟨z,aa,_⟩ := am_total w (ad_axis w ap) a
  obtain ⟨i,li⟩ := grp.reversible.onto l z
  have ri := zr_sub w (zr_mul w ra ra aa) (zr_add w rr rr rl) li
  obtain ⟨v,ai,_⟩ := am_total w (ad_axis w ap) i
  obtain ⟨j,vc⟩ := plus v c
  have rj := zr_add w (zr_mul w ra ri ai) rc vc
  have line : BPLineAt Q e o o a c i j :=
    ⟨i,v,(rc_add_zero w am_refl).mpr am_refl,ai,vc⟩
  obtain ⟨k,third⟩ := bcu_quot w (zr_axis w rr) (zr_axis w ri) A
  obtain ⟨s,yj⟩ := plus ρ j
  obtain ⟨h,rh⟩ := grp.reversible.onto r i
  obtain ⟨t,yt⟩ := grp.reversible.onto ρ j
  have ah := bp_line_gap w base line rh yt
  obtain ⟨_,at',_⟩ := am_total w (ad_axis w ap) t
  obtain ⟨_,as',_⟩ := am_total w (ad_axis w ap) s
  have hz := aq_comm w (am_compose w aa ah at') (zr_axis w (zr_sub w ri rr rh))
  have step := bcu_quot_step w form third rl li rh hz
  have eq := grp.single (ag_distrib w (bp_sum w yy yj yt) ap at' as') step
  have last := (bcu_quot_test w hA hB pt ri rj base line third yj).2
    (am_move w as' am_refl am_refl eq)
  exact ⟨i,j,a,c,g,p,⟨pt,pt,last,ra,rc,base,base,line,l,z,rl,li,aa⟩,form,yy,ap⟩

#print axioms byr_tangent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
