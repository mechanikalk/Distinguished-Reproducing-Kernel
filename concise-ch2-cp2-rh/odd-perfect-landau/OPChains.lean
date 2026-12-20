import OPTransport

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

/-- Test the edge from x to p*x on the divisors of the same endpoint n. -/
def OPEdge (Q : X → X → Prop) (e o p n x : X) : Prop :=
  ∃ y, am_mul Q e o p x y ∧ CountDvd Q e o y n

theorem op_edge_decide (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hn : rc_count Q e o n)
    (hx : rc_count Q e o x) : OPEdge Q e o p n x ∨ ¬ OPEdge Q e o p n x := by
  obtain ⟨y,hy,py⟩ := cd_mul w hp hx
  rcases cd_decide w hy hn with yes|no
  · exact .inl ⟨y,py,yes⟩
  right
  rintro ⟨z,pz,zn⟩
  exact no (cd_move w zn (am_congr w pz py am_refl am_refl) am_refl)

theorem op_endpoint (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (nn : ¬ SameRow Q n o)
    (hx : rc_count Q e o x) (hit : OPEdge Q e o p n x) (px : am_mul Q e o p x y) :
    CountDvd Q e o y n ∧ Within Q e o y n := by
  obtain ⟨z,pz,zn⟩ := hit
  have yn := cd_move w zn (am_congr w pz px am_refl am_refl) am_refl
  exact ⟨yn,divisor_within w (count_mul w hp hx px) nn yn⟩

/-- Complete the square with edges p and q. If there was no p edge at x,
    there cannot be one at q*x. This keeps second-pass targets inside the
    first retained scan. -/
theorem op_square (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hq : rc_count Q e o q) (hx : rc_count Q e o x)
    (miss : ¬ OPEdge Q e o p n x) (qy : am_mul Q e o q x y) :
    ¬ OPEdge Q e o p n y := by
  rintro ⟨z,py,zn⟩
  obtain ⟨u,_,pq⟩ := cd_mul w hp hq
  obtain ⟨v,hv,px⟩ := cd_mul w hp hx
  have qv := az_exchange w pq (aq_comm w pq (cd_axis w hq)) qy px py
  exact miss ⟨v,px,cd_trans w ⟨q,hq,aq_comm w qv (cd_axis w hv)⟩ zn⟩

/-- A proper hit surviving both passes supplies a third prime from its
    cofactor. Any prime of that cofactor would have given an edge. -/
theorem op_cofactor (w : rw_marked Q e o f M D P)
    (nn : ¬ SameRow Q n o) (hx : rc_count Q e o x)
    (xn : CountDvd Q e o x n) (diff : ¬ SameRow Q x n)
    (mp : ¬ OPEdge Q e o p n x) (mq : ¬ OPEdge Q e o q n x) :
    ∃ r, CountPrime Q e o r ∧ CountDvd Q e o r n ∧ ¬ SameRow Q r p ∧ ¬ SameRow Q r q := by
  obtain ⟨k,hk,xk⟩ := xn
  have nk : ¬ SameRow Q k o := fun ko => nn ((am_zero w xk).mpr (.inr ko))
  have uk : ¬ SameRow Q k e := fun ke =>
    diff (am_congr w (am_one_right w (cd_axis w hx)) xk am_refl (am_rev ke))
  obtain ⟨r,hr,c,hc,rc⟩ := count_prime_factor w hk nk uk
  obtain ⟨y,_,xr⟩ := cd_mul w hx hr.1
  have yn : CountDvd Q e o y n := ⟨c,hc,am_compose w xr rc xk⟩
  have rx := aq_comm w xr (cd_axis w hr.1)
  exact ⟨r,hr,cd_trans w ⟨x,hx,rx⟩ yn,
    fun rp => mp ⟨y,am_move w rx rp am_refl am_refl,yn⟩,
    fun rq => mq ⟨y,am_move w rx rq am_refl am_refl,yn⟩⟩

/-- Separate two increasing edge maps. The second pass is made on the
    surviving rows of the first. Count the shared endpoint just once. -/
theorem op_two_passes (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d l)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (tp : Within Q e o t p) (lq : Within Q e o l q) :
    ∃ r, CountPrime Q e o r ∧ CountDvd Q e o r n ∧ ¬ SameRow Q r p ∧ ¬ SameRow Q r q := by
  have hn := (count_read_counts w read.2).1
  obtain ⟨j,u,k,a,remove,left,ua⟩ := op_partition w (U := OPEdge Q e o p n)
    (fun _ => op_edge_decide w hp.1 hn) read.2
  obtain ⟨h,v,i,b,second,last,vb⟩ := op_partition w (U := OPEdge Q e o q n)
    (fun _ => op_edge_decide w hq.1 hn) left
  have hu := (count_read_counts w remove).2.2
  have hv := (count_read_counts w second).2.2
  obtain ⟨r,_,pu⟩ := cd_mul w hp.1 hu
  obtain ⟨z,_,qv⟩ := cd_mul w hq.1 hv
  have rs := op_scaled w hp.1 hp.2.1
    (fun _ _ hx hit px => op_endpoint w hp.1 read.1 hx hit.2 px) remove read.2 pu
  have za : Within Q e o z a := by
    refine op_scaled w hq.1 hq.2.1 ?_ second left qv
    intro x y hx hit qy
    obtain ⟨yn,le⟩ := op_endpoint w hq.1 read.1 hx hit.2 qy
    exact ⟨⟨yn,op_square w hp.1 hq.1 hx hit.1.2 qy⟩,le⟩
  have large := op_excess w hn read.1 hu hv two three five tp lq perfect ua vb pu qv rs za
  obtain ⟨x,hx,⟨⟨xn,mp⟩,mq⟩,diff⟩ := op_interior w last large
  exact op_cofactor w read.1 hx xn diff mp mq

/-- Any two distinct prime divisors of an odd perfect endpoint leave
    another prime divisor outside the pair. -/
theorem op_third (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d n)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (hq : CountPrime Q e o q) (qn : CountDvd Q e o q n) (diff : ¬ SameRow Q p q) :
    ∃ r, CountPrime Q e o r ∧ CountDvd Q e o r n ∧ ¬ SameRow Q r p ∧ ¬ SameRow Q r q := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨t,three⟩ := plus d e
  obtain ⟨l,five⟩ := plus t d
  rcases op_prime_order w two three five hp hq (fun dp => odd (cd_trans w dp pn))
    (fun dq => odd (cd_trans w dq qn)) diff with ⟨tp,lq⟩|⟨tq,lp⟩
  · exact op_two_passes w read perfect two three five hp hq tp lq
  obtain ⟨r,hr,rn,rq,rp⟩ := op_two_passes w read perfect two three five hq hp tq lp
  exact ⟨r,hr,rn,rp,rq⟩

#print axioms OPEdge
#print axioms op_edge_decide
#print axioms op_endpoint
#print axioms op_square
#print axioms op_cofactor
#print axioms op_two_passes
#print axioms op_third
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
