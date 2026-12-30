import AbcLiftTrace
import AbcLiftParity
import AbcRaisedData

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

/-- For every odd d = 2i+1, use the same power of c²−ab at all
    primes dividing c. Its residue is invertible at these primes. -/
theorem abc_lift_residue (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e l)
    (hi : rc_count Q e o i) (ii : IntrinsicSum Q i i t) (td : IntrinsicSum Q t e d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y) (xy : IntrinsicSum Q x y z)
    (cq : am_mul Q e o c q z) (cc : am_mul Q e o c c h) :
    ∃ j k v m, am_mul Q e o a b j ∧ rc_count Q e o k ∧ IntrinsicSum Q j k h ∧
      rpow_at Q e o k i v ∧ rc_count Q e o v ∧ am_mul Q e o d v m ∧
      CongruentCount Q e o h q m ∧
      ∀ p, CountPrime Q e o p → CountDvd Q e o p c → ¬ CountDvd Q e o p v := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨ha,hb,_,_,cop,ab,⟨j,prod,_⟩,_⟩ := point
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  obtain ⟨A,hA,aa⟩ := cd_mul w ha ha
  obtain ⟨U,_,ac⟩ := cd_mul w ha hc
  obtain ⟨B,hB,bc⟩ := cd_mul w hb hc
  obtain ⟨k,AB⟩ := plus A B
  have hk := count_add w hA hB AB
  have jk := az_rotate w (ag_distrib w (an_swap w ab) prod aa ac) AB
    (ad_right w group ab ac bc cc)
  obtain ⟨t',d',_,_,_,x',y',z',q',v,_,m,ii',td',a',b',_,ax,by',sum,_,cq',kv,_,dv,_,rel⟩ :=
    abc_lift_trace w ha hb ab nc prod cc hk jk two hi
  have dd := group.single ((ag_rows w (group.single ii' ii) am_refl am_refl).mp td') td
  have xx := rpow_congr w (rpow_succ a' td' ax) ad am_refl dd
  have yy := rpow_congr w (rpow_succ b' td' by') bd am_refl dd
  have qq := (am_cancel w nc cq' cq).mpr (group.single ((ag_rows w xx yy am_refl).mp sum) xy)
  have hh := count_mul w hc hc cc
  have hq := (residue_counts w hh rel).1
  refine ⟨j,k,v,m,prod,hk,jk,kv,abc_power_count w hk kv,am_move w dv dd am_refl am_refl,
    residue_trans w hh (residue_symm (residue_of_row w hh (aq_live w cc nc nc) hq qq)) rel,?_⟩
  intro p hp pc pv
  have pk := abc_prime_of_power w hp hk kv pv
  have pj := cd_diff w hp.1 (count_mul w ha hb prod) pk
    (cd_trans w pc ⟨c,hc,cc⟩) (an_swap w jk)
  exact hp.2.2.1 (abc_split_coprime w ha hb nc cop ab prod p hp.1 pj pc)

/-- At a prime degree, each old prime contributes either one copy
    or none to the quotient. -/
theorem abc_lift_prime (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (two : IntrinsicSum Q e e l)
    (pd : CountPrime Q e o d) (odd : ¬ CountDvd Q e o l d)
    (ad : rpow_at Q e o a d x) (bd : rpow_at Q e o b d y) (xy : IntrinsicSum Q x y z)
    (hq : rc_count Q e o q) (cq : am_mul Q e o c q z)
    (hp : CountPrime Q e o p) (pc : CountDvd Q e o p c) :
    (CountDvd Q e o p q ↔ SameRow Q p d) ∧
      ∀ u, am_mul Q e o p p u → ¬ CountDvd Q e o u q := by
  obtain ⟨hc,nc,_⟩ := abc_positive w point
  obtain ⟨i,t,hi,ii,td⟩ := (abc_lift_parity w two pd.1).mp odd
  obtain ⟨h,_,cc⟩ := cd_mul w hc hc
  obtain ⟨_,_,_,_,_,_,_,_,hv,dv,rel,avoid⟩ := abc_lift_residue w point two hi ii td ad bd xy cq cc
  exact abc_lift_share w hc nc cc pd hq hv dv rel hp pc (avoid p hp pc)

#print axioms abc_lift_residue
#print axioms abc_lift_prime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
