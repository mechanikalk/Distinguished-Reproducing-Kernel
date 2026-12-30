import OPSplitCover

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

/-- Multiply the old gap by one full scan. The other short
    product now divides the longer side of the new split. -/
theorem op_split_scale (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (hx : rc_count Q e o x) (hu : rc_count Q e o u)
    (hf : rc_count Q e o g) (hy : rc_count Q e o y) (hp : rc_count Q e o p)
    (xu : am_mul Q e o x u h) (ch : am_mul Q e o c h s) (gs : CountDvd Q e o g s)
    (ug : am_mul Q e o u g r) (ry : CountDvd Q e o r y)
    (xy : am_mul Q e o x y t) (gg : am_mul Q e o g g l) (lp : am_mul Q e o l p z)
    (pc : am_mul Q e o p c q) (qt : am_mul Q e o q t v) : CountDvd Q e o z v := by
  obtain ⟨a,_,hg⟩ := cd_mul w (count_mul w hx hu xu) hf
  obtain ⟨b,_,sg⟩ := cd_mul w (count_mul w hc (count_mul w hx hu xu) ch) hf
  obtain ⟨j,hj,ct⟩ := cd_mul w hc (count_mul w hx hy xy)
  have xr := op_reassociate w xu ug hg
  have ca := op_reassociate w ch hg sg
  have lb := op_pair_dvd w hf hf gs (cd_self w hf) gg sg
  have at' := op_pair_dvd w (count_mul w hu hf ug) hy (cd_self w hx) ry xr xy
  have bj := op_pair_dvd w (count_mul w (count_mul w hx hu xu) hf hg)
    (count_mul w hx hy xy) (cd_self w hc) at' ca ct
  exact op_pair_dvd w hp hp (cd_trans w lb bj) (cd_self w hp) lp
    (aq_comm w (op_reassociate w pc ct qt) (cd_axis w hj))

theorem op_split_side (w : rw_marked Q e o f M D P)
    (whole : OPFact Q e o m g) (hc : rc_count Q e o c) (cover : OPSplitCover Q e o m g c)
    (mm : IntrinsicSum Q m m n) (gg : am_mul Q e o g g l) (hp : rc_count Q e o p)
    (lp : am_mul Q e o l p z) (pc : am_mul Q e o p c q)
    (left : OPFact Q e o a x) (right : OPFact Q e o b y)
    (ai : IntrinsicSum Q a e i) (ib : IntrinsicSum Q i b n)
    (xy : am_mul Q e o x y t) (qt : am_mul Q e o q t v) (im : Within Q e o i m) :
    CountDvd Q e o z v := by
  obtain ⟨j,hj,ij⟩ := im
  obtain ⟨u,small⟩ := op_fact_exists w hj
  have hx := (op_row_counts w left).2
  have hu := (op_row_counts w small).2
  have hg := (op_row_counts w whole).2
  obtain ⟨h,hh,xu⟩ := cd_mul w hx hu
  obtain ⟨s,_,ch⟩ := cd_mul w hc hh
  obtain ⟨r,_,ug⟩ := cd_mul w hu hg
  obtain ⟨b',jm⟩ := (an_group w).reversible.toProbeSum.total j m
  have jb := (ag_rows w am_refl am_refl ((an_group w).cancel (az_rotate w ij jm mm) ib am_refl)).mp jm
  exact op_split_scale w hc hx hu hg (op_row_counts w right).2 hp xu ch
    (cover a j i x u h s left small ai ij xu ch) ug
    (op_fact_dvd w small whole jb right ug) xy gg lp pc qt

#print axioms op_split_scale
#print axioms op_split_side
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
