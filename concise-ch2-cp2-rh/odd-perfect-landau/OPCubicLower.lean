import OPCubicProduct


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


/-- The positive gap below b places ub strictly above 2lb and
    below (2K+1)b. The odd multiplier cannot equal 2K. -/
theorem op_cubic_lower {K : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (hK : rc_count Q e o K) (hn : rc_count Q e o n) (hu : rc_count Q e o u)
    (ou : ¬ CountDvd Q e o d u) (hx : am_mul Q e o K b x)
    (nx : Within Q e o n x) (hl : rc_count Q e o l) (li : am_mul Q e o l b v)
    (vn : Smaller Q e o v n) (nn : IntrinsicSum Q n n i) (ub : am_mul Q e o u b j)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (ij : IntrinsicSum Q i k j)
    (kb : Smaller Q e o k b) :
    ∃ y z, IntrinsicSum Q l l y ∧ Smaller Q e o y u ∧
      IntrinsicSum Q K K z ∧ Smaller Q e o u z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨y,ll⟩ := plus l l
  obtain ⟨z,kk⟩ := plus K K
  have hy := count_add w hl hl ll
  have hz := count_add w hK hK kk
  have bu := aq_comm w ub (cd_axis w hb)
  obtain ⟨a,_,by'⟩ := cd_mul w hb hy
  have bl := aq_comm w li (cd_axis w hb)
  have vv := ag_distrib w ll bl bl by'
  obtain ⟨g,hg,_,vg⟩ := vn
  have ve : Within Q e o v n := ⟨g,hg,vg⟩
  have yu := (op_bound w hu hy).resolve_left fun uy =>
    read_no_back w ⟨k,hk,nk,ij⟩
      (within_trans w (op_within_mul w hb uy bu by') (op_limit_add w ve ve vv nn))
  refine ⟨y,z,ll,yu,kk,?_⟩
  obtain ⟨t,ze⟩ := plus z e
  have ht := rc_succ hz ze
  obtain ⟨c,_,bz⟩ := cd_mul w hb hz
  obtain ⟨s,hs,bt⟩ := cd_mul w hb ht
  have bx := aq_comm w hx (cd_axis w hb)
  have ic := op_limit_add w nx nx nn (ag_distrib w kk bx bx bz)
  have cb := ag_distrib w ze bz (am_one_right w (cd_axis w hb)) bt
  obtain ⟨p,ib⟩ := plus i b
  have ps := (op_shift w (an_swap w ib) (an_swap w cb)).mpr ic
  have hj := count_add w (count_add w hn hn nn) hk ij
  have js := (op_bound w hs hj).resolve_left fun sj =>
    read_no_back w kb ((op_shift w ib ij).mp (within_trans w ps sj))
  obtain ⟨r,hr,nr,jr⟩ := js
  have ut := op_limit_cancel w hb nb hu ht bu bt ⟨r,hr,jr⟩
  have uz := (odd_upper w ze ut).resolve_right fun eq =>
    read_no_back w ⟨r,hr,nr,jr⟩ ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev (am_congr w bu bt am_refl eq))⟩
  exact (op_bound w hz hu).resolve_left fun zu =>
    ou ⟨K,hK,am_move w ((ri_double w two).mpr kk) am_refl am_refl (count_bound_antisymm w zu uz)⟩

#print axioms op_cubic_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
