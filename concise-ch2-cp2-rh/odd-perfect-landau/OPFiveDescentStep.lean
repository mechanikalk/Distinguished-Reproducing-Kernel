import OPFiveResidue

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

/-- The two consecutive products have a common translate when
    x+y+1=g. Adding gy to the first gives the second plus gx. -/
theorem op_five_mirror (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xe : IntrinsicSum Q x e z) (ye : IntrinsicSum Q y e l) (zy : IntrinsicSum Q z y g)
    (xz : am_mul Q e o x z a) (yl : am_mul Q e o y l b) :
    CongruentCount Q e o g b a := by
  obtain ⟨h,_,xy⟩ := cd_mul w hx hy
  obtain ⟨r,_,gx⟩ := cd_mul w hg hx
  obtain ⟨s,_,gy⟩ := cd_mul w hg hy
  have ah := ag_distrib w zy xz xy (aq_comm w gx (cd_axis w hx))
  have hb := ad_right w (an_group w) (az_rotate w xe (an_swap w ye) zy)
    xy (aq_comm w yl (cd_axis w (rc_succ hy ye))) gy
  obtain ⟨i,as'⟩ := (an_group w).reversible.toProbeSum.total a s
  have rb := bezout_translate w hb ah as'
  exact residue_trans w hg
    (residue_add_multiple w (count_mul w hy (rc_succ hy ye) yl) hg ng hx gx (an_swap w rb))
    (residue_symm (residue_add_multiple w (count_mul w hx (rc_succ hx xe) xz) hg ng hy gy as'))

/-- A consecutive product agreeing with the unit modulo a nonunit
    is nonzero. Its predecessor cannot vanish either, since both
    factors of the unit would have to be the unit. -/
theorem op_five_before (w : rw_marked Q e o f M D P)
    (hg : rc_count Q e o g) (ne : ¬ SameRow Q g e)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e z)
    (xz : am_mul Q e o x z a) (ae : CongruentCount Q e o g a e) :
    ∃ b, rc_count Q e o b ∧ (¬ SameRow Q b o) ∧ IntrinsicSum Q b e a ∧ CountDvd Q e o g b := by
  have hz := rc_succ hx xe
  have na : ¬ SameRow Q a o := by
    intro ao
    obtain ⟨k,hk,gk⟩ := residue_dvd_transport w hg ae (cd_zero w hg ao)
    exact ne (factor_one w hg hk gk).1
  obtain ⟨b,hb,be⟩ := (rc_cases (count_mul w hx hz xz)).resolve_left na
  refine ⟨b,hb,?_,be,residue_gap_dvd w hg hb (an_swap w be) (residue_symm ae)⟩
  intro bo
  have ea := (rc_add_zero w bo).mp (an_swap w be)
  have ze := (factor_one w hx hz (am_move w xz am_refl am_refl (am_rev ea))).2
  have xo := rc_injective w xe ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ze
  exact na ((am_zero w xz).mpr (.inl xo))

#print axioms op_five_mirror
#print axioms op_five_before
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
