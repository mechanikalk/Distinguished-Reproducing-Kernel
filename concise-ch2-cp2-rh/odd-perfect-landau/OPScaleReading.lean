import OPScaleEdge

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


/-- The donor sum pj is below twice v before any choice of K.
    If r misses p+1 the power divides v. Otherwise
    (r−1)pj < rA ≤ 2G ≤ (r−1)2v. -/
theorem op_scale_reading {V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (dv : am_mul Q e o d v V) :
    Smaller Q e o b V ∧ (CountDvd Q e o r q → ∀ m u, IntrinsicSum Q j e m →
      IntrinsicSum Q r r u → Within Q e o u m) := by
  have one := count_one w
  have hd := rc_succ one two
  have hV := count_mul w hd hv dv
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · obtain ⟨i,hi,ji⟩ := div
    obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
    obtain ⟨x,_,lb⟩ := cd_mul w hl hb
    obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
    have xe := op_geometric w hr pow power le ra lb
    obtain ⟨n,_,lv⟩ := cd_mul w hl hv
    have edge := fun m u => op_scale_edge (m := m) (u := u) (n := n) w two hr odd pow
      power ob hp hj pj hv ov hi ji pe qv az rq hl le lb ra xe
    refine ⟨?_,fun _ m u je rr => (edge m u je rr lv).1⟩
    obtain ⟨m,je⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨u,rr⟩ := (an_group w).reversible.toProbeSum.total r r
    obtain ⟨g,c,ig,_,gg,yc⟩ := (edge m u je rr lv).2
    obtain ⟨s,_,ls⟩ := cd_mul w hl hV
    have gn : Within Q e o g n := ⟨i,hi,an_swap w ig⟩
    have nn := ag_distrib w ((ri_double w two).mp dv) lv lv ls
    refine (op_bound w hV hb).resolve_left fun vb => read_no_back w ⟨e,one,am_one_live w,xe⟩ ?_
    exact within_trans w (within_trans w yc (op_limit_add w gn gn gg nn))
      (op_within_mul w hl vb ls lb)
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
  have av := divisor_within w ha nv (op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az)
  obtain ⟨x,_,da⟩ := cd_mul w hd ha
  have dr := op_twice w one hr.2.1 ⟨r,hr.1,am_one_left⟩ hr.2.2.1 two
  have bx := op_scan_ceiling w hr pow power one two dr am_one_left da
  exact ⟨(op_bound w hV hb).resolve_left (fun vb =>
    read_no_back w bx (within_trans w (op_within_mul w hd av da dv) vb)),fun hit => (miss hit).elim⟩

#print axioms op_scale_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
