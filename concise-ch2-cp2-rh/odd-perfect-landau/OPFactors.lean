import OPLandau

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

/-- For a prime dividing the endpoint, every divisor hit after the
    unit either adds a multiple of p or supplies a different prime.
    The argument uses the original scan, with no formula for sigma. -/
theorem op_other (w : rw_marked Q e o f M D P)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q n ∧ ¬ SameRow Q q p := by
  let found := ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q n ∧ ¬ SameRow Q q p
  have hn := (count_read_counts w read.2).1
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have scan : (SameRow Q n o ∧ SameRow Q s o) ∨
      ((¬ SameRow Q n o) ∧ CongruentCount Q e o p s e) ∨ found := by
    refine read.2 (fun a _ u => (SameRow Q a o ∧ SameRow Q u o) ∨
      ((¬ SameRow Q a o) ∧ CongruentCount Q e o p u e) ∨ found)
      (fun _ _ _ ao _ uo => .inl ⟨ao,uo⟩) ?_
    intro a b j u k v ha old ab step
    have hb := rc_succ ha ab
    have nb := roc_live w ha ab
    rcases old with ⟨ao,uo⟩|⟨na,ue⟩|done'
    · have eb := (rc_add_zero w ao).mp (an_swap w ab)
      have bn : CountDvd Q e o b n := ⟨n,hn,am_move w am_one_left eb am_refl am_refl⟩
      obtain ⟨_,_,ub⟩ := step.resolve_right (fun bad => bad.1 bn)
      have ev := (rc_add_zero w uo).mp (an_swap w ub)
      exact .inr (.inl ⟨nb,residue_symm (residue_of_row w hp.1 hp.2.1 (count_one w)
        (am_trans eb ev))⟩)
    · have hu := (residue_counts w hp.1 ue).1
      rcases step with ⟨bn,_,ub⟩|⟨_,_,uv⟩
      · obtain ⟨q,hq,qb⟩ := count_prime_factor w hb nb
          (fun be => na (rc_injective w ab zero be))
        rcases hs_row_cases w q p with qp|diff
        · obtain ⟨t,ht,pt⟩ := cd_move w qb qp am_refl
          have uv := residue_add_multiple w hu hp.1 hp.2.1 ht pt ub
          exact .inr (.inl ⟨nb,residue_trans w hp.1 (residue_symm uv) ue⟩)
        exact .inr (.inr ⟨q,hq,cd_trans w qb bn,diff⟩)
      exact .inr (.inl ⟨nb,residue_trans w hp.1
        (residue_symm (residue_of_row w hp.1 hp.2.1 hu uv)) ue⟩)
    exact .inr (.inr done')
  rcases scan with ⟨no,_⟩|⟨_,se⟩|done'
  · exact (read.1 no).elim
  · obtain ⟨k,hk,pk⟩ := residue_dvd_transport w hp.1 se (cd_add w pn pn perfect)
    exact (hp.2.2.1 (factor_one w hp.1 hk pk).1).elim
  exact done'

/-- Move the input beyond any fixed bound and exclude every prime up to
    that bound at once. The excluded interval ends at the prescribed bound m. -/
theorem op_avoid (w : rw_marked Q e o f M D P) (hm : rc_count Q e o m) :
    ∃ x a b, rc_count Q e o x ∧ Smaller Q e o m x ∧ am_mul Q e o x x a ∧
      IntrinsicSum Q a e b ∧
      (∃ p, CountPrime Q e o p ∧ CountDvd Q e o p b) ∧
      ∀ p, CountPrime Q e o p → Within Q e o p m → ¬ CountDvd Q e o p b := by
  have g := an_group w
  have plus := g.reversible.toProbeSum.total
  obtain ⟨j,mj⟩ := plus m e
  have hj := rc_succ hm mj
  obtain ⟨x,hx,nx,all⟩ := count_common_multiple w hj
  obtain ⟨r,hr,jr⟩ := divisor_within w hj nx (all j hj (roc_live w hm mj)
    ⟨o,rc_null am_refl,(g.reversible.toProbeSum.zero (ra_origin w) j).2⟩)
  obtain ⟨t,rt⟩ := plus r e
  obtain ⟨a,ha,xx⟩ := cd_mul w hx hx
  obtain ⟨b,ae⟩ := plus a e
  have na : ¬ SameRow Q a o := fun ao => ((am_zero w xx).mp ao).elim nx nx
  have ub : ¬ SameRow Q b e := fun be =>
    na (rc_injective w ae (g.reversible.toProbeSum.zero (ra_origin w) e).1 be)
  refine ⟨x,a,b,hx,⟨t,rc_succ hr rt,roc_live w hr rt,az_rotate w mj (an_swap w rt) jr⟩,
    xx,ae,count_prime_factor w (rc_succ ha ae) (roc_live w ha ae) ub,?_⟩
  intro p hp pm pb
  have px := all p hp.1 hp.2.1 (within_trans w pm ⟨e,count_one w,mj⟩)
  have pa := cd_trans w px (show CountDvd Q e o x a from ⟨x,hx,xx⟩)
  obtain ⟨k,hk,pk⟩ := cd_diff w hp.1 (count_one w) pa pb ae
  exact hp.2.2.1 (factor_one w hp.1 hk pk).1

#print axioms op_other
#print axioms op_avoid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
