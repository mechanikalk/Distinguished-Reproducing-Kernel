import BCnReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B x y : X}

/-- Read the divided difference at the repeated abscissa. Its quotient
    by the doubled ordinate gives a line whose third position also
    passes the original point test, even when all positions agree. -/
theorem bpo_tangent_line (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (pt : BUPoint Q e o A B x y) (ny : ¬ SameRow Q y o) :
    ∃ z m l u h p, BULine Q e o A B x x z ∧
      IntrinsicSum Q x x l ∧ IntrinsicSum Q l z u ∧ am_mul Q e o m m u ∧
      BCuQuot Q e o A x x h ∧ IntrinsicSum Q y y p ∧ am_mul Q e o m p h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have rx := pt.1
  have ry := pt.2.1
  obtain ⟨h,form⟩ := bcu_quot w (zr_axis w rx) (zr_axis w rx) A
  obtain ⟨a,l,b,c,xx,xl,xb,ba,cA⟩ := id form
  have rb := zr_mul w rx (zr_add w rx rx xl) xb
  have rh := zr_add w (zr_add w rb (zr_mul w rx rx xx) ba) (zr_whole w hA) cA
  obtain ⟨p,yy⟩ := plus y y
  have rp := zr_add w ry ry yy
  have np : ¬ SameRow Q p o := fun po =>
    ny (ri_half_unique w yy (grp.reversible.toProbeSum.zero (ra_origin w) o).1 po)
  obtain ⟨m,mp⟩ := ap_divide w (zr_axis w rp) (zr_axis w rh) np
  have rm := bp_div w rp rh np (aq_comm w mp (zr_axis w rp))
  obtain ⟨i,mx,_⟩ := am_total w (ad_axis w mp) x
  obtain ⟨d,iD⟩ := grp.reversible.onto i y
  have rd := zr_sub w ry (zr_mul w rm rx mx) iD
  have lx : BPLineAt Q e o o m d x y :=
    ⟨x,i,(rc_add_zero w am_refl).mpr am_refl,mx,iD⟩
  obtain ⟨u,mm,_⟩ := am_total w (ad_axis w mp) m
  obtain ⟨z,lz⟩ := grp.reversible.onto l u
  have rz := zr_sub w (zr_mul w rm rm mm) (zr_add w rx rx xl) lz
  obtain ⟨j,mz,_⟩ := am_total w (ad_axis w mp) z
  obtain ⟨t,jD⟩ := plus j d
  have rt := zr_add w (zr_mul w rm rz mz) rd jD
  have line : BPLineAt Q e o o m d z t :=
    ⟨z,j,(rc_add_zero w am_refl).mpr am_refl,mz,jD⟩
  obtain ⟨k,third⟩ := bcu_quot w (zr_axis w rx) (zr_axis w rz) A
  obtain ⟨s,yt⟩ := plus y t
  obtain ⟨g,xg⟩ := grp.reversible.onto x z
  obtain ⟨v,yv⟩ := grp.reversible.onto y t
  have mg := bp_line_gap w lx line xg yv
  obtain ⟨_,mv,_⟩ := am_total w (ad_axis w mp) v
  obtain ⟨_,ms,_⟩ := am_total w (ad_axis w mp) s
  have gu := aq_comm w (am_compose w mm mg mv) (zr_axis w (zr_sub w rz rx xg))
  have step := bcu_quot_step w form third xl lz xg gu
  have eq := grp.single (ag_distrib w (bp_sum w yy yt yv) mp mv ms) step
  have last := (bcu_quot_test w hA hB pt rz rt lx line third yt).2
    (am_move w ms am_refl am_refl eq)
  have onX : BUOn Q e o A B m d x := ⟨y,i,pt,mx,iD⟩
  exact ⟨z,m,l,u,h,p,⟨m,d,l,u,rm,rd,onX,onX,⟨t,j,last,mz,jD⟩,xl,lz,mm⟩,
    xl,lz,mm,form,yy,mp⟩

#print axioms bpo_tangent_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
