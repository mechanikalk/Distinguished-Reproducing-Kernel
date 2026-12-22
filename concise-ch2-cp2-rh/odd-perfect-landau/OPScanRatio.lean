import OPScanRoot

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

/-- If p is in range then pq is too small for q ≤ b.
    Otherwise g divides the first input and any such q divides
    both its square and the successor of its square. -/
theorem op_scan_ratio (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (bg : Smaller Q e o b g)
    (all : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) →
      Within Q e o i b → CountDvd Q e o i g)
    (hh : rc_count Q e o h) (hl : am_mul Q e o h h l)
    (hx : rc_count Q e o x) (xg : am_mul Q e o x g r) (rl : Smaller Q e o r l)
    (hy : rc_count Q e o y) (sy : Smaller Q e o h y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (hp : CountPrime Q e o p) (hq : rc_count Q e o q) (pq : am_mul Q e o p q n)
    (cut : Within Q e o p x ∨ CountDvd Q e o g y) :
    Smaller Q e o b q ∨ SameRow Q n p ∧
      (∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i b → CountDvd Q e o i y) := by
  rcases op_bound w hq hb with qb|bq
  · obtain ⟨j,hj,_,bj⟩ := bg
    obtain ⟨k,hk,_,sk⟩ := sy
    have ss : Within Q e o h y := ⟨k,hk,sk⟩
    have ln := within_trans w (op_mul_limits w hy hh ss ss hl yy) ⟨e,count_one w,ce⟩
    have qg := within_trans w qb ⟨j,hj,bj⟩
    have gy := cut.resolve_left (fun px => read_no_back w rl
      (within_trans w ln (op_mul_limits w hx hq px qg pq xg)))
    have nq : ¬ SameRow Q q o := fun qo =>
      roc_live w (count_mul w hy hy yy) ce ((am_zero w pq).mpr (.inr qo))
    have qy := cd_trans w (all q hq nq qb) gy
    have qn : CountDvd Q e o q n := ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
    obtain ⟨a,ha,qa⟩ := cd_diff w hq (count_one w) (cd_trans w qy ⟨y,hy,yy⟩) qn ce
    have eq := am_congr w pq (am_one_right w (cd_axis w hp.1)) am_refl (factor_one w hq ha qa).1
    exact .inr ⟨eq,fun i hi ni ib => cd_trans w (all i hi ni ib) gy⟩
  exact .inl bq

#print axioms op_scan_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
