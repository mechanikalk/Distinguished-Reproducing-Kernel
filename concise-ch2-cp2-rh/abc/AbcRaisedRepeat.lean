import AbcRaisedExact

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n r x y z m s t d q h g v l : X}

/-- Positive powers preserve the radical of each summand. Thus the
    product T of the two summand radicals is common to both readings.
    Comparing Tz = sl and Tz = rqv = sgv identifies the new repeat. -/
theorem abc_raised_repeat (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (newPoint : AbcPoint Q e o x y z m s)
    (ht : rc_count Q e o t) (td : IntrinsicSum Q t e d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y)
    (cq : am_mul Q e o c q z) (hq : rc_count Q e o q)
    (rq : am_mul Q e o r q h) (hg : rc_count Q e o g) (sg : am_mul Q e o s g h)
    (cv : AbcRepeatLeg Q e o c v) (zl : AbcRepeatLeg Q e o z l) :
    am_mul Q e o v g l := by
  have raised {i j A : X} (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
      (id' : rpow_at Q e o i d j) (rad : AbcRadical Q e o i A) :
      AbcRadical Q e o j A := by
    obtain ⟨u,it,hu,_⟩ := abc_power w hi ni ht
    have ij : CountDvd Q e o i j := ⟨u,hu,(rpow_step w it td).mp id'⟩
    refine ⟨rad.1,?_⟩
    intro k hk
    constructor
    · intro Ak p hp np cover pj
      exact (rad.2 k hk).mp Ak p hp np cover
        (abc_prime_of_power w ((count_image_prime w hp np).mpr cover) hi id' pj)
    intro all
    exact (rad.2 k hk).mpr (fun p hp np cover pi' =>
      all p hp np cover (cd_trans w pi' ij))
  obtain ⟨hv,E,rc,Ev⟩ := cv
  obtain ⟨_,F,rz,Fl⟩ := zl
  obtain ⟨A,ra⟩ := abc_radical_exists w point.1 point.2.2.1
  obtain ⟨B,rb⟩ := abc_radical_exists w point.2.1 point.2.2.2.1
  obtain ⟨T,AB,TE⟩ := abc_split_radical w point ra rb rc
  obtain ⟨U,AB',UF⟩ := abc_split_radical w newPoint
    (raised point.1 point.2.2.1 ad ra) (raised point.2.1 point.2.2.2.1 bd rb) rz
  have TF := am_move w UF (am_congr w AB' AB am_refl am_refl) am_refl am_refl
  have hT := count_mul w ra.1 rb.1 AB
  obtain ⟨hz,_,_,_,hs,ns,_⟩ := abc_positive w newPoint
  obtain ⟨i,_,Tc⟩ := cd_mul w hT (abc_positive w point).1
  obtain ⟨k,_,Tz⟩ := cd_mul w hT hz
  have sl := am_compose w TF Fl Tz
  have rv := am_compose w TE Ev Tc
  have iq := am_compose w Tc cq Tz
  have axis := cd_axis w hq
  have hv' := am_compose w (aq_comm w rq axis) rv (aq_comm w iq axis)
  obtain ⟨u,hu,gv⟩ := cd_mul w hg hv
  obtain ⟨j,_,su⟩ := cd_mul w hs hu
  have lu := (am_cancel w ns sl su).mpr (am_assoc w sg gv hv' su)
  exact am_move w (aq_comm w gv (cd_axis w hv)) am_refl am_refl (am_rev lu)

#print axioms abc_raised_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
