import OPGapInterval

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

/-- Starting at s, the next multiple of r followed by x lies
    within width r+x. This places a translated block at the
    requested residue without any prime assumption. -/
theorem op_gap_tile (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hx : rc_count Q e o x) (hs : rc_count Q e o s)
    (rx : IntrinsicSum Q r x a) (sa : IntrinsicSum Q s a b) :
    ∃ y, rc_count Q e o y ∧ Within Q e o s y ∧ Within Q e o y b ∧ CongruentCount Q e o r x y := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,i,hq,hi,⟨j,hj,_,ij⟩,k,rq,ki⟩ := residue_exists w hs hr nr
  obtain ⟨l,kr⟩ := plus k r
  have sj := bezout_translate w ij ki kr
  have hl := count_add w hs hj sj
  obtain ⟨p,qe⟩ := plus q e
  obtain ⟨v,_,rp⟩ := cd_mul w hr (rc_succ hq qe)
  have vl := (an_group w).single (ag_distrib w qe rq (am_one_right w (cd_axis w hr)) rp) kr
  obtain ⟨y,lx⟩ := plus l x
  obtain ⟨t,sr⟩ := plus s r
  have tx := bezout_translate w rx sr sa
  have lt := (op_shift w sj sr).mpr (show Within Q e o j r from ⟨i,hi,an_swap w ij⟩)
  exact ⟨y,count_add w hl hx lx,within_trans w ⟨j,hj,sj⟩ ⟨x,hx,lx⟩,
    (op_shift w (an_swap w lx) (an_swap w tx)).mpr lt,
    residue_add_multiple w hx hr nr (rc_succ hq qe)
      (am_move w rp am_refl am_refl vl) (an_swap w lx)⟩

#print axioms op_gap_tile
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
