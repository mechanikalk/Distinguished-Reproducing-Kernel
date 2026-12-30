import OPClassFamily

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

/-- The modulus and input can both exceed any prescribed bound.
    The same input avoids all primes through the bound. The factor
    supplied by the scan need not lie in the unit class. -/
theorem op_class_far (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ s k h d t x u a b, rc_count Q e o s ∧ Smaller Q e o m s ∧
      am_mul Q e o s s k ∧ am_mul Q e o k k h ∧ IntrinsicSum Q h k d ∧
      am_mul Q e o k s t ∧ am_mul Q e o d t x ∧ am_mul Q e o t t u ∧
      rc_count Q e o d ∧ Smaller Q e o m d ∧ Smaller Q e o d u ∧
      rc_count Q e o x ∧ CountEven Q e o x ∧ Smaller Q e o m x ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧
      (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
      (∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b) ∧
      (∀ p q, rc_count Q e o p → CountDvd Q e o p q → CountDvd Q e o q b →
        CongruentCount Q e o d p q → SameRow Q p q ∨ (SameRow Q p e ∧ SameRow Q q b)) ∧
      (CountPrime Q e o b ↔
        ∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b ∧ CongruentCount Q e o d p e) := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨i,me⟩ := plus m e
  obtain ⟨j,ie⟩ := plus i e
  obtain ⟨l,two⟩ := plus e e
  have hi := rc_succ hm me
  have hj := rc_succ hi ie
  have hl := rc_succ (count_one w) two
  have nl := roc_live w (count_one w) two
  have ml := az_rotate w me two ie
  obtain ⟨s,hs,ns,all⟩ := count_common_multiple w hj
  have ls := all l hl nl ⟨m,hm,an_swap w ml⟩
  have se : ¬ SameRow Q s e := fun same => read_no_back w ⟨e,count_one w,am_one_live w,two⟩
    (divisor_within w hl (am_one_live w) (cd_move w ls am_refl same))
  have js := divisor_within w hj ns (all j hj (roc_live w hi ie)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)
  have ms := (op_bound w hs hm).resolve_left
    (fun sm => read_no_back w ⟨l,hl,nl,ml⟩ (within_trans w js sm))
  obtain ⟨k,hk,ss⟩ := cd_mul w hs hs
  have nk := aq_live w ss ns ns
  obtain ⟨h,hh,kk⟩ := cd_mul w hk hk
  obtain ⟨d,sum⟩ := plus h k
  have hd := count_add w hh hk sum
  have nd : ¬ SameRow Q d o := fun eq => nk (ro_proper w (roc_nonnegative w hh)
    (roc_nonnegative w hk) ((ag_rows w am_refl am_refl eq).mp sum)).2
  have sd := within_trans w (divisor_within w hs nk ⟨s,hs,ss⟩) ⟨h,hh,an_swap w sum⟩
  have md := (op_bound w hd hm).resolve_left (fun dm => read_no_back w ms (within_trans w sd dm))
  obtain ⟨t,ht,ks⟩ := cd_mul w hk hs
  obtain ⟨x,hx,dt⟩ := cd_mul w hd ht
  obtain ⟨u,_,tt⟩ := cd_mul w ht ht
  have nx := aq_live w dt nd (aq_live w ks nk ns)
  have sx := cd_trans w (show CountDvd Q e o s t from ⟨k,hk,aq_comm w ks (cd_axis w hs)⟩)
    (show CountDvd Q e o t x from ⟨d,hd,aq_comm w dt (cd_axis w ht)⟩)
  have mx := (op_bound w hx hm).resolve_left
    (fun xm => read_no_back w ms (within_trans w (divisor_within w hs nx sx) xm))
  obtain ⟨z,hz,lz⟩ := cd_trans w ls sx
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  have ne : ¬ SameRow Q b e := fun be => aq_live w xx nx nx
    (rc_injective w ae (law.reversible.toProbeSum.zero (ra_origin w) e).1 be)
  obtain ⟨du,chain,test⟩ := op_class_family w hs ns se ss kk sum ks dt tt xx ae
  refine ⟨s,k,h,d,t,x,u,a,b,hs,ms,ss,kk,sum,ks,dt,tt,hd,md,du,hx,⟨z,hz,(ri_double w two).mp lz⟩,
    mx,xx,ae,count_prime_factor w (rc_succ ha ae) (roc_live w ha ae) ne,?_,chain,test⟩
  intro p hp pm pb
  have px := cd_trans w (all p hp.1 hp.2.1 (within_trans w pm ⟨l,hl,ml⟩)) sx
  obtain ⟨v,hv,pv⟩ := cd_diff w hp.1 (count_one w) (cd_trans w px ⟨x,hx,xx⟩) pb ae
  exact hp.2.2.1 (factor_one w hp.1 hv pv).1

#print axioms op_class_far
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
