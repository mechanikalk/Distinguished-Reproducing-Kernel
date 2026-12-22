import OPCenterRatio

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

/-- Record the nonnegative digit d for the equality x + z = y + zd. -/
def OPCarry (Q : X → X → Prop) (e o z x y d : X) : Prop :=
  ∃ v u, am_mul Q e o z d v ∧ IntrinsicSum Q x z u ∧ IntrinsicSum Q y v u

/-- Two congruent counts below twice the modulus differ by at most
    one modulus. Adding a modulus to the first gives three digits. -/
theorem op_carry (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e m) (three : IntrinsicSum Q m e n)
    (hz : CountPrime Q e o z) (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (zz : IntrinsicSum Q z z t) (xz : Smaller Q e o x t) (yz : Smaller Q e o y t)
    (con : CongruentCount Q e o z x y) :
    ∃ d, rc_count Q e o d ∧ Smaller Q e o d n ∧ OPCarry Q e o z x y d := by
  have hm := rc_succ (count_one w) two
  have ze := am_one_right w (cd_axis w hz.1)
  have zm := aq_comm w ((ri_double w two).mpr zz) (cd_axis w hz.1)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,xu⟩ := plus x z
  have yu : Within Q e o y u := by
    obtain ⟨i,j,r,⟨hi,hr,_,p,zi,pr⟩,hj,_,_,q,zj,qr⟩ := con
    have jm := (op_bound w hm hj).resolve_left (fun mj =>
      read_no_back w yz (within_trans w (op_within_mul w hz.1 mj zm zj) ⟨r,hr,qr⟩))
    have je : Within Q e o j e := by
      rcases op_box_last w two jm with ⟨g,hg,_,jg⟩|eq
      · exact ⟨g,hg,jg⟩
      exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩
    obtain ⟨s,rz⟩ := plus r z
    have ys := (op_shift w (an_swap w qr) rz).mpr (op_within_mul w hz.1 je zj ze)
    have rx : Within Q e o r x := ⟨p,count_mul w hz.1 hi zi,an_swap w pr⟩
    exact within_trans w ys ((op_shift w (an_swap w rz) (an_swap w xu)).mpr rx)
  obtain ⟨v,hv,yv⟩ := yu
  have xe := residue_add_multiple w hx hz.1 hz.2.1 (count_one w) ze xu
  obtain ⟨d,hd,zd⟩ := residue_gap_dvd w hz.1 hv yv (residue_trans w hz.1 (residue_symm con) xe)
  refine ⟨d,hd,(op_bound w (rc_succ hm three) hd).resolve_left ?_,v,u,zd,xu,yv⟩
  intro nd
  obtain ⟨s,_,zn⟩ := cd_mul w hz.1 (rc_succ hm three)
  have tz := ag_distrib w three zm ze zn
  have su := within_trans w (op_within_mul w hz.1 nd zn zd) ⟨y,hy,an_swap w yv⟩
  exact read_no_back w xz ((op_shift w (an_swap w tz) (an_swap w xu)).mp su)

#print axioms OPCarry
#print axioms op_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
