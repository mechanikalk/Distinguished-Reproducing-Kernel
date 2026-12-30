import OPMixedSquare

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

/-- The donor of three returns at length three modulo r and misses
    the unit at length one. Removing its square leaves three in the
    complementary factor and recovers the entire power of r. -/
theorem op_mixed_split (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r) (ne : ¬ SameRow Q r t)
    (pow : rpow_at Q e o r k a) (ta : am_mul Q e o t a u)
    (base : DivisorRead Q e o m j u) (om : ¬ CountDvd Q e o d m)
    (tm : CountDvd Q e o t m) :
    ∃ q y v i x z h b c s g l, CountPrime Q e o q ∧ (¬ CountDvd Q e o d q) ∧
      (¬ SameRow Q q t) ∧ am_mul Q e o q q y ∧ am_mul Q e o y v m ∧
      (¬ CountDvd Q e o q v) ∧ CountDvd Q e o t v ∧ DivisorRead Q e o v c s ∧
      CountDvd Q e o s a ∧ IntrinsicSum Q q e i ∧ am_mul Q e o q i x ∧
      IntrinsicSum Q x e z ∧ DivisorRead Q e o y g z ∧ rpow_at Q e o r h b ∧
      am_mul Q e o t b z ∧ CountDvd Q e o r z ∧ (¬ CongruentCount Q e o r q e) ∧
      am_mul Q e o q y l ∧ CongruentCount Q e o r l e ∧ am_mul Q e o b s a := by
  have ht := count_prime_three w two three
  obtain ⟨q,y,v,z,c,s,g,hq,oq,qt,qq,yv,free,rest,power,tz,zs⟩ :=
    op_mixed_square w two three hr odd ne pow ta base om
  obtain ⟨hv,_,hs⟩ := count_read_counts w rest.2
  have hy := count_mul w hq.1 hq.1 qq
  have tq : ¬ CountDvd Q e o t q := by
    rintro ⟨j',hj,tj⟩
    have je := (hq.2.2.2 t j' ht.1 hj tj).resolve_left ht.2.2.1
    exact qt (am_congr w tj (am_one_right w (cd_axis w ht.1)) am_refl je)
  have tv := (count_euclid w ht hy hv yv tm).resolve_left
    (fun ty => tq ((count_euclid w ht hq.1 hq.1 qq ty).resolve_left tq))
  have square := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  obtain ⟨i,x,qi,qx,xe⟩ := op_square_terms w two hq square power am_refl
  obtain ⟨b,hb,tb⟩ := tz
  obtain ⟨n,_,bs⟩ := cd_mul w hb hs
  have na := (am_cancel w ht.2.1 (op_reassociate w tb bs zs) ta).mpr am_refl
  have prod := am_move w bs am_refl am_refl na
  have sa : CountDvd Q e o s a := ⟨b,hb,aq_comm w prod (cd_axis w hs)⟩
  obtain ⟨h,rb⟩ := op_local_factor w hr pow hb ⟨s,hs,prod⟩
  have nh : ¬ SameRow Q h o := by
    intro ho
    have be := rpow_congr w rb (rpow_zero (cd_axis w hr.1)) am_refl ho
    have zt := am_congr w tb (am_one_right w (cd_axis w ht.1)) am_refl be
    have qd := am_move w qx am_refl am_refl (rc_injective w xe three zt)
    have ie := (factor_two w hq.1 (rc_succ hq.1 qi) two qd).resolve_left hq.2.2.1
    exact hq.2.1 (rc_injective w qi ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 ie)
  have rz := cd_trans w ((multiplicity_support w hr
    ((multiplicity_power w hr rb r).1 am_refl)).mpr nh) ⟨t,ht.1,aq_comm w tb (cd_axis w hb)⟩
  obtain ⟨l,_,qy⟩ := cd_mul w hq.1 hy
  have hit := op_power_hit w hq hr square power qy three
  have miss : ¬ CongruentCount Q e o r q e := by
    intro qe
    obtain ⟨j',hj,rj⟩ := (hit.2 qe).mp rz
    have je := (ht.2.2.2 r j' hr.1 hj rj).resolve_left hr.2.2.1
    exact ne (am_rev (am_congr w rj (am_one_right w (cd_axis w hr.1)) am_refl je))
  exact ⟨q,y,v,i,x,z,h,b,c,s,g,l,hq,oq,qt,qq,yv,free,tv,rest,sa,qi,qx,xe,power,rb,tb,
    rz,miss,qy,hit.1.mpr (.inr rz),prod⟩

#print axioms op_mixed_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
