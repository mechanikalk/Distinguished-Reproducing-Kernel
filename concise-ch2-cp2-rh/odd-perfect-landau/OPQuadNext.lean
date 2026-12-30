import OPQuadEleven

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Distinct multiples leave space for another whole copy of A. -/
theorem op_quad_next (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (av : CountDvd Q e o a v) (ce : IntrinsicSum Q c e d)
    (ca : am_mul Q e o c a x) (da : am_mul Q e o d a y)
    (low : Within Q e o x v) (diff : ¬ SameRow Q x v) : Within Q e o y v := by
  obtain ⟨g,hg,xg⟩ := low
  have ng : ¬ SameRow Q g o := fun go => diff ((rc_add_zero w go).mp xg)
  have ag := cd_diff w ha hg ⟨c,hc,aq_comm w ca (cd_axis w ha)⟩ av xg
  exact (op_shift w (ad_right w (an_group w) ce ca am_one_left da) xg).mpr
    (divisor_within w ha ng ag)

/-- Scale a single geometric reading by a positive count.
    The same upper multiple of A has already been retained in v. -/
theorem op_quad_compare (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (bp : SameRow Q b p)
    (hv : rc_count Q e o v) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hc : rc_count Q e o c) (ce : IntrinsicSum Q c e d) (dr : Within Q e o d r)
    (tc : am_mul Q e o t c i) (td : am_mul Q e o t d j)
    (ip : am_mul Q e o i p z) (ja : am_mul Q e o j a g)
    (low : Within Q e o g v) : Smaller Q e o z v := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨x,hx,cb⟩ := cd_mul w hc hb
  obtain ⟨y,_,da⟩ := cd_mul w (rc_succ hc ce) ha
  have tx := op_reassociate w tc cb (am_move w ip am_refl (am_rev bp) am_refl)
  have strict := op_growth_three_scale w ht nt (op_scan_ceiling w hr pow power hc ce dr cb da)
    tx (op_reassociate w td da ja)
  exact (op_bound w hv (count_mul w ht hx tx)).resolve_left fun vz =>
    read_no_back w strict (within_trans w low vz)

#print axioms op_quad_next
#print axioms op_quad_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
