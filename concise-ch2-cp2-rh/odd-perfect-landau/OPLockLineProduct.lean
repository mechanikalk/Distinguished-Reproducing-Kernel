import OPLockMultiple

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

variable {A B C E F H R S T U V Y Z : X}

/-- Multiply two readings of the form x + tc and y + td.
    The cross term (tc)(td) contains two copies of p, leaving
    the same coefficient dx + cy at every t. -/
theorem op_lock_line_product (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) (pp : am_mul Q e o p p a)
    (ht : rc_count Q e o t) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (pc : CountDvd Q e o p c) (pd : CountDvd Q e o p d)
    (xy : am_mul Q e o x y b) (dx : am_mul Q e o d x i)
    (cy : am_mul Q e o c y j) (ij : IntrinsicSum Q i j k)
    (tc : am_mul Q e o t c C) (xc : IntrinsicSum Q x C A) (left : CongruentCount Q e o a u A)
    (td : am_mul Q e o t d E) (yd : IntrinsicSum Q y E B) (right : CongruentCount Q e o a v B)
    (uv : am_mul Q e o u v z) :
    ∃ r g, am_mul Q e o t k r ∧ IntrinsicSum Q b r g ∧ CongruentCount Q e o a z g := by
  have ha := count_mul w hp hp pp
  have na := aq_live w pp np np
  have hC := count_mul w ht hc tc
  have hE := count_mul w ht hd td
  have hB := count_add w hy hE yd
  have hi := count_mul w hd hx dx
  have hj := count_mul w hc hy cy
  obtain ⟨m,_,ti⟩ := cd_mul w ht hi
  obtain ⟨n,_,tj⟩ := cd_mul w ht hj
  obtain ⟨r,hr,tk⟩ := cd_mul w ht (count_add w hi hj ij)
  obtain ⟨l,_,ce⟩ := cd_mul w hC hE
  obtain ⟨q,_,xb⟩ := cd_mul w hx hB
  obtain ⟨s,_,cb⟩ := cd_mul w hC hB
  obtain ⟨f',_,ab⟩ := cd_mul w (count_add w hx hC xc) hB
  have bm := ag_distrib w yd xy (aq_comm w (am_compose w td dx ti) (cd_axis w hx)) xb
  have nl := ag_distrib w yd (am_compose w tc cy tj) ce cb
  have qs := ad_right w (an_group w) xc xb cb ab
  obtain ⟨g,qn⟩ := (an_group w).reversible.toProbeSum.total q n
  have br := az_rotate w bm (ag_distrib w ij ti tj tk) qn
  have gl := bezout_translate w nl qn qs
  have pC := cd_trans w pc ⟨t,ht,aq_comm w tc (cd_axis w hc)⟩
  have pE := cd_trans w pd ⟨t,ht,aq_comm w td (cd_axis w hd)⟩
  obtain ⟨u',hu',au'⟩ := op_pair_dvd w hp hE pC pE pp ce
  have hg := count_add w (count_mul w hx hy xy) hr br
  exact ⟨r,g,tk,br,residue_trans w ha (residue_mul w ha na left right uv ab)
    (residue_symm (residue_add_multiple w hg ha na hu' au' gl))⟩

#print axioms op_lock_line_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
