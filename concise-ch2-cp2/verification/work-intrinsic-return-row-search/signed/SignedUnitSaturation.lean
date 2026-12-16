import SignedRealCubes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- If (1+a)(1+b) = 4 and ab + j = 1, then
    (1-a)(1-b) + (j+j) = 0. All endpoints are specified on rows. -/
theorem hs_four_gap (w : rw_marked Q e o f M D P)
    (ea : IntrinsicSum Q e a u) (eb : IntrinsicSum Q e b v)
    (two : IntrinsicSum Q e e t) (tt : am_mul Q e o t t r) (uv : am_mul Q e o u v r)
    (ab : am_mul Q e o a b p) (pj : IntrinsicSum Q p j e)
    (ma : IntrinsicSum Q m a e) (bn : IntrinsicSum Q b n e)
    (mn : am_mul Q e o m n k) (jj : IntrinsicSum Q j j l) : IntrinsicSum Q k l o := by
  have g := an_group w
  have ra := ad_axis w ab
  obtain ⟨q,an',_⟩ := am_total w ra n
  obtain ⟨d,av,_⟩ := am_total w ra v
  have ap := ag_distrib w eb (am_one_right w ra) ab av
  have vd := ad_right w g ea am_one_left av uv
  have pq := ag_distrib w bn ab an' (am_one_right w ra)
  have qk := ad_right w g (an_swap w ma) an' mn am_one_left
  have vn := an_swap w (az_rotate w (an_swap w bn) (an_swap w eb) two)
  have tn := az_difference w ((ri_double w two).mp tt) vd vn
  obtain ⟨s,pp⟩ := g.reversible.toProbeSum.total p p
  obtain ⟨f',kt⟩ := g.reversible.toProbeSum.total k t
  have qs := az_rotate w (an_swap w pq) pp ap
  have qf := az_rotate w qk kt (an_swap w tn)
  have fs := g.cancel qf qs am_refl
  have sl := raq_medial w pj pj pp jj two
  have tk := (ag_rows w am_refl am_refl fs).mp (an_swap w kt)
  obtain ⟨z,kl⟩ := g.reversible.toProbeSum.total k l
  have zo := g.cancel (az_rotate w tk kl sl) (g.reversible.toProbeSum.zero g.origin t).2 am_refl
  exact (ag_rows w am_refl am_refl zo).mp kl

/-- A shared direct reading at pairing one forces that pairing at the
    target if the two target diagonal values have product one. The two
    terms of the gap are a norm and twice the Gram determinant. -/
theorem hs_unit_saturation (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x i) (yy : ap_value Q e o y y j)
    (ij : am_mul Q e o i j e)
    (root : ac_shift Q e o e r) (cell : ac_compact Q e o x y r) :
    ap_value Q e o x y e := by
  obtain ⟨a,xy,u,_,ea,uu,ur⟩ := cell
  obtain ⟨t,_,two,sq,ts⟩ := root
  obtain ⟨b,yx,_⟩ := ap_total w y x
  have star := aq_star w xy yx
  obtain ⟨v,eb⟩ := (an_group w).reversible.toProbeSum.total e b
  have uv := ap_star_add w am_star_one star ea eb
  have fixed := ap_star_add w am_star_one am_star_one two two
  have prod := hs_cube_modulus w fixed uv ⟨_,sq,ts⟩ ⟨_,uu,ur⟩ sq
  obtain ⟨p,ab,_⟩ := am_total w xy.1 b
  obtain ⟨d,sd,pd⟩ := (rm_cauchy w xx yy xy yx ij ab).1
  have g := an_group w
  obtain ⟨m,am'⟩ := g.reversible.onto a e
  obtain ⟨n,bn⟩ := g.reversible.onto b e
  have rm := az_diff_axis w xy.1 am_unit am'
  obtain ⟨k,mn,_⟩ := am_total w rm n
  obtain ⟨l,dd⟩ := g.reversible.toProbeSum.total d d
  obtain ⟨h,_,mh,_⟩ := am_star_total w rm
  obtain ⟨c,bc⟩ := g.reversible.toProbeSum.total b h
  have ec := am_star_congr w (ap_star_add w star mh am' bc) am_star_one am_refl
  have sn := am_star_move w mh am_refl (g.cancel bc bn ec)
  have gap := hs_four_gap w ea eb two sq prod ab pd (an_swap w am') bn mn dd
  have ko := (ro_proper w (rr_norm w sn mn) (ro_add w sd sd dd) gap).1
  have mo := ((am_zero w mn).mp ko).elim id (aq_star_zero w sn).mp
  have ae := g.single (g.reversible.toProbeSum.zero g.origin a).2 ((ag_rows w am_refl mo am_refl).mp am')
  exact ap_compat w xy am_refl am_refl ae

#print axioms hs_four_gap
#print axioms hs_unit_saturation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
