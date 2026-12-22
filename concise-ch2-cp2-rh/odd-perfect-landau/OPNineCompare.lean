import OPNineScale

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

/-- From (7+1)b < (H+1)a and a ≤ b, remove one copy.
    With b=pj and Ha≤jv this forces 7p<v. -/
theorem op_nine_compare {H S : X} (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o S) (se : IntrinsicSum Q S e i) (he : IntrinsicSum Q H e n)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (jv : am_mul Q e o j v u)
    (ha : am_mul Q e o H a c) (low : Within Q e o c u)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e d) (dr : Within Q e o d r)
    (ti : am_mul Q e o t l i) (tn : am_mul Q e o t d n)
    (sp : am_mul Q e o S p z) : Smaller Q e o z v := by
  have law := an_group w
  obtain ⟨aa,_,hb⟩ := count_read_counts w power.2
  have hz := count_mul w hs hp.1 sp
  obtain ⟨x,_,lb⟩ := cd_mul w hl hb
  obtain ⟨y,_,da⟩ := cd_mul w (rc_succ hl le) aa
  obtain ⟨m,_,tx⟩ := cd_mul w ht (count_mul w hl hb lb)
  obtain ⟨q,_,ty⟩ := cd_mul w ht (count_mul w (rc_succ hl le) aa da)
  have mq := op_growth_three_scale w ht nt (op_scan_ceiling w hr pow power hl le dr lb da) tx ty
  obtain ⟨g,_,sb⟩ := cd_mul w hs hb
  have gb := ad_right w law se sb am_one_left (am_compose w ti lb tx)
  have ca := ad_right w law he ha am_one_left (am_compose w tn da ty)
  refine (op_bound w hv hz).resolve_left ?_
  intro vz
  have ug := op_within_mul w hj vz jv (aq_comm w (am_compose w sp pj sb) (cd_axis w hj))
  exact read_no_back w mq (op_limit_add w (within_trans w low ug) (op_sum_bound w power) ca gb)

#print axioms op_nine_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
