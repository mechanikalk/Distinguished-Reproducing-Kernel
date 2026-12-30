import OPOffRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At gap h both h+1 and h+2 are at most y. Neither divides
    h, so matching through y would force both to be multiples
    of the old norm. Their difference is the unit. -/
theorem op_off_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p) (dx : CountDvd Q e o d x)
    (hy : rc_count Q e o y) (xy : Smaller Q e o x y) (hm : rc_count Q e o m)
    (same : ∀ r, rc_count Q e o r → (¬ SameRow Q r o) → Within Q e o r m →
      (¬ CountDvd Q e o p r) → CongruentCount Q e o r x y) : Smaller Q e o m y := by
  apply (op_bound w hy hm).resolve_left
  intro ym
  have one := count_one w
  have hd := rc_succ one two
  have hp := rc_succ (count_mul w hx hx xx) ae
  have low := divisor_within w hd nx dx
  obtain ⟨h,hh,nh,xh⟩ := xy
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,he⟩ := plus h e
  obtain ⟨j,ie⟩ := plus i e
  have hi := rc_succ hh he
  have hj := rc_succ hi ie
  have h2 := az_rotate w he two ie
  have jm := within_trans w ((op_shift w h2 (an_swap w xh)).mpr low) ym
  have im := within_trans w (show Within Q e o i j from ⟨e,one,ie⟩) jm
  have pi := (cd_decide w hp hi).resolve_right (fun miss =>
    read_no_back w ⟨e,one,am_one_live w,he⟩
      (divisor_within w hi nh (residue_gap_dvd w hi hh xh (same i hi (roc_live w hh he) im miss))))
  have pj := (cd_decide w hp hj).resolve_right (fun miss =>
    read_no_back w ⟨d,hd,roc_live w one two,h2⟩
      (divisor_within w hj nh (residue_gap_dvd w hj hh xh (same j hj (roc_live w hi ie) jm miss))))
  have pe := divisor_within w hp (am_one_live w) (cd_diff w hp one pi pj ie)
  exact read_no_back w ⟨e,one,am_one_live w,two⟩ (within_trans w low
    (within_trans w (count_square_bound w hx xx) (within_trans w ⟨e,one,ae⟩ pe)))

#print axioms op_off_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
