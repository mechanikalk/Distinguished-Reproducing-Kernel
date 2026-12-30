import OPManyPrice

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

/-- Compare both costs on a square inside the scan. Its side
    bounds the fixed multiplier and its area pays for 18h. -/
theorem op_many_window {Y W E f' : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : am_mul Q e o t d s) (eighteen : am_mul Q e o s t u)
    (scale : am_mul Q e o i u j)
    (hm : rc_count Q e o m) (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (mi : am_mul Q e o m i a) (la : am_mul Q e o l a r)
    (dy : rpow_at Q e o d r Y) (an : Within Q e o a n)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (sq : am_mul Q e o n n b)
    (ib : am_mul Q e o i b x) (kx : Within Q e o k x)
    (hh : rc_count Q e o h) (jh : am_mul Q e o j h y) (yk : Within Q e o y k)
    (hv : rc_count Q e o v) (mv : am_mul Q e o m k v) (vv : am_mul Q e o v v p)
    (lv : am_mul Q e o l v q) (dq : rpow_at Q e o d q c)
    (pw : rpow_at Q e o p h W) (hE : rc_count Q e o E) (ew : Within Q e o E W)
    (yb : rpow_at Q e o Y b z) (nb : rpow_at Q e o n b g)
    (et : rpow_at Q e o E t f') : Within Q e o c z ∧ Within Q e o f' g := by
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hb := count_mul w hn hn sq
  have hu := count_mul w (count_mul w ht hd six) ht eighteen
  obtain ⟨w',hw,ax⟩ := cd_mul w hm (count_mul w hi hb ib)
  have ab := am_compose w mi ib ax
  have vw := op_within_mul w hm kx mv ax
  obtain ⟨v',_,lw⟩ := cd_mul w hl hw
  have rv := am_compose w la ab lw
  have cz := op_delete_pad w hd (roc_live w (count_one w) two) dq (op_within_mul w hl vw lv lw)
    (op_iterated_power w dy yb rv)
  obtain ⟨a',_,bn⟩ := cd_mul w hb hn
  have nt := rpow_succ (rpow_succ (rpow_one w (cd_axis w hn)) two sq) three
    (aq_comm w bn (cd_axis w hn))
  have va := within_trans w vw (op_within_mul w hb an
    (aq_comm w ab (cd_axis w hb)) bn)
  obtain ⟨l',hl',uh⟩ := cd_mul w hu hh
  have bound := op_limit_cancel w hi ni hl' hb (op_reassociate w scale uh jh) ib (within_trans w yk kx)
  exact ⟨cz,op_many_delete w two three six eighteen hn nn nb nt hv va vv uh bound pw hE ew et⟩

#print axioms op_many_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
