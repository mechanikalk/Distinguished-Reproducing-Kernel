import OPSpanComposite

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

variable {F J : X}

/-- If the inputs differ by a multiple of q, divisibility by q
    passes from the larger norm to the smaller norm. -/
theorem op_space_pair_shift (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hx : rc_count Q e o x) (hj : rc_count Q e o j)
    (xj : IntrinsicSum Q x j v) (qj : CountDvd Q e o q j)
    (xx : am_mul Q e o x x u) (ue : IntrinsicSum Q u e n)
    (vv : am_mul Q e o v v l) (le : IntrinsicSum Q l e m)
    (qm : CountDvd Q e o q m) : CountDvd Q e o q n := by
  have hv := count_add w hx hj xj
  obtain ⟨s,vx⟩ := (an_group w).reversible.toProbeSum.total v x
  have hs := count_add w hv hx vx
  obtain ⟨r,_,js⟩ := cd_mul w hj hs
  have ur := op_gap_difference w hx hj hv xj vx xx js vv
  have nr := bezout_translate w ur (an_swap w ue) (an_swap w le)
  have qr : CountDvd Q e o q r := cd_trans w qj ⟨s,hs,js⟩
  exact cd_diff w hq (rc_succ (count_mul w hx hx xx) ue) qr qm (an_swap w nr)

/-- At ordered indices a and b with gap i, the input 2gb
    exceeds gi by g(a+b). Every common divisor meets this excess. -/
theorem op_space_pair_ordered (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hg : rc_count Q e o g) (dg : am_mul Q e o d g F)
    (cover : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i J → CountDvd Q e o i F)
    (yj : IntrinsicSum Q y J z) (hq : rc_count Q e o q)
    (ha : OPNearHit Q e o F y z q a) (hb : OPNearHit Q e o F y z q b)
    (ab : ¬ SameRow Q a b) (hi : rc_count Q e o i) (ai : IntrinsicSum Q a i b) :
    OPResidueBand Q e o J i ∧ ∃ x u n, am_mul Q e o g i x ∧ am_mul Q e o x x u ∧
      IntrinsicSum Q u e n ∧ CountDvd Q e o q n := by
  have hd := rc_succ (count_one w) two
  obtain ⟨h,hh,_,yh⟩ := ha.2.1
  obtain ⟨k,hi'⟩ := (an_group w).reversible.toProbeSum.total h i
  have kj := (op_shift w (az_rotate w yh hi' ai) yj).mp hb.2.2.1
  have ij := within_trans w (show Within Q e o i k from ⟨h,hh,an_swap w hi'⟩) kj
  obtain ⟨s,as'⟩ := (an_group w).reversible.toProbeSum.total a b
  have qs := op_near_pair w (count_mul w hd hg dg) cover yj hq ha hb ab as'
  have hs := count_add w ha.1 hb.1 as'
  obtain ⟨j,hj,gs⟩ := cd_mul w hg hs
  have qj : CountDvd Q e o q j := cd_trans w qs ⟨g,hg,aq_comm w gs (cd_axis w hs)⟩
  obtain ⟨t,_,db⟩ := cd_mul w hd hb.1
  have si := bezout_translate w ai (an_swap w as') ((ri_double w two).mp db)
  obtain ⟨v,l,m,fb,vv,le,qm⟩ := hb.2.2.2
  obtain ⟨x,hx,gi⟩ := cd_mul w hg hi
  have gt := op_reassociate w (aq_comm w dg (cd_axis w hg)) db fb
  have xj := ag_distrib w (an_swap w si) gi gs gt
  obtain ⟨u,_,xx⟩ := cd_mul w hx hx
  obtain ⟨n,ue⟩ := (an_group w).reversible.toProbeSum.total u e
  exact ⟨⟨hi,fun io => ab ((rc_add_zero w io).mp ai),ij⟩,x,u,n,gi,xx,ue,
    op_space_pair_shift w hq hx hj xj qj xx ue vv le qm⟩

#print axioms op_space_pair_shift
#print axioms op_space_pair_ordered
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
