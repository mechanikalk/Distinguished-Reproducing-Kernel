import BBRate
import BBFactor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {G : X → X → Prop}
variable {e o f h r p m n x y t : X}

/-- The first reading in each rate comparison is a count. Splitting
    off complete powers gives the same sign at any product of good primes. -/
theorem bb_lower_count (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (fac : BBFactors Q e o (BLWeight Q e o G)) (hr : rc_count Q e o r)
    (good : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BBRate Q e o p r G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (avoid : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p h)
    (read : BLWeight Q e o G n x) : rc_count Q e o x := by
  have obs := bl_data w data
  refine row_count_descent w (fun a => ∀ z, ¬ SameRow Q a o →
    (∀ p, CountPrime Q e o p → CountDvd Q e o p a → ¬ CountDvd Q e o p h) →
    BLWeight Q e o G a z → rc_count Q e o z) ?_ hn x nn avoid read
  intro a ha ih z na ok az
  rcases hs_row_cases w a e with ae|ne
  · exact count_move w (count_one w) (obs.2.2 e a e z (count_one w) (am_one_live w)
      (am_rev ae) (bl_weight_one w) az)
  obtain ⟨p,hp,pa⟩ := count_prime_factor w ha na ne
  obtain ⟨k,d,b,block⟩ := bx_block_exists w ha na hp pa
  obtain ⟨hd,nd,_,_,_,_,_,lt⟩ := bx_block_info w block
  obtain ⟨_,_,pow,hb,pb,db⟩ := block
  have nb := fun bo => pb (cd_zero w hp.1 bo)
  have ba : CountDvd Q e o b a := ⟨d,hd,aq_comm w db (cd_axis w hb)⟩
  obtain ⟨u,du⟩ := obs.1 d hd nd
  obtain ⟨v,bv⟩ := obs.1 b hb nb
  have hv := ih b hb lt v nb (fun q hq qb => ok q hq (cd_trans w qb ba)) bv
  obtain ⟨j,hj,pd⟩ := cd_mul w hp.1 hd
  obtain ⟨l,jl⟩ := obs.1 j hj (aq_live w pd hp.2.1 nd)
  obtain ⟨s,ru,_⟩ := am_total w (cd_axis w hr) u
  have hu := (good p hp (ok p hp pa) k d j u l s pow pd du jl ru).1
  exact count_mul w hu hv (fac p k d b a u v z hp pow hb pb db du bv az)

/-- Compare m with p m, including when p already divides m. Both
    readings contain the same nonnegative weight on the remaining factor. -/
theorem bb_lower_step (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (fac : BBFactors Q e o (BLWeight Q e o G)) (hr : rc_count Q e o r)
    (good : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BBRate Q e o p r G)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (avoid : ∀ q, CountPrime Q e o q → CountDvd Q e o q m → ¬ CountDvd Q e o q h)
    (pm : am_mul Q e o p m n) (mx : BLWeight Q e o G m x)
    (ny : BLWeight Q e o G n y) (rx : am_mul Q e o r x t) : Within Q e o t y := by
  obtain ⟨k,d,a,pow,ha,pa,da⟩ : ∃ k d a, rpow_at Q e o p k d ∧
      rc_count Q e o a ∧ ¬ CountDvd Q e o p a ∧ am_mul Q e o d a m := by
    rcases cd_decide w hp.1 hm with hit|miss
    · obtain ⟨k,d,a,_,_,pow,ha,pa,da⟩ := bx_block_exists w hm nm hp hit
      exact ⟨k,d,a,pow,ha,pa,da⟩
    exact ⟨o,e,m,rpow_zero (cd_axis w hp.1),hm,miss,am_one_left⟩
  have na := fun ao => pa (cd_zero w hp.1 ao)
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w hp pow p).1 am_refl)
  have ad : CountDvd Q e o a m := ⟨d,hd,aq_comm w da (cd_axis w ha)⟩
  obtain ⟨b,hb,pd⟩ := cd_mul w hp.1 hd
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  have obs := bl_data w data
  obtain ⟨u,du⟩ := obs.1 d hd nd
  obtain ⟨v,bv⟩ := obs.1 b hb (aq_live w pd hp.2.1 nd)
  obtain ⟨z,az⟩ := obs.1 a ha na
  have hz := bb_lower_count w data fac hr good ha na
    (fun q hq qa => avoid q hq (cd_trans w qa ad)) az
  have uz := fac p k d a m u z x hp pow ha pa da du az mx
  have vz := fac p j b a n v z y hp (rpow_succ pow kj pd) ha pa (am_compose w pd da pm) bv az ny
  obtain ⟨s,ru,_⟩ := am_total w (cd_axis w hr) u
  have sv := (good p hp ph k d b u v s pow pd du bv ru).2
  exact be_mono w hz sv (aq_comm w (am_compose w ru uz rx) (cd_axis w hz))
    (aq_comm w vz (cd_axis w hz))

/-- The unit has weight one. Each prime step along an input missing
    the excluded primes restores a lower bound of r. -/
theorem bb_lower (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (_unit : G e e) (fac : BBFactors Q e o (BLWeight Q e o G))
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (good : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BBRate Q e o p r G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (ne : ¬ SameRow Q n e)
    (avoid : ∀ p, CountPrime Q e o p → CountDvd Q e o p n → ¬ CountDvd Q e o p h)
    (read : BLWeight Q e o G n x) : rc_count Q e o x ∧ Within Q e o r x := by
  have obs := bl_data w data
  have all : rc_count Q e o x ∧ Within Q e o e x ∧ (¬ SameRow Q n e → Within Q e o r x) := by
    refine count_prime_induction w hn nn (fun a => ∀ z,
      (∀ q, CountPrime Q e o q → CountDvd Q e o q a → ¬ CountDvd Q e o q h) →
      BLWeight Q e o G a z → rc_count Q e o z ∧ Within Q e o e z ∧
        (¬ SameRow Q a e → Within Q e o r z)) ?_ ?_ x avoid read
    · intro a ae z _ az
      have ez := obs.2.2 e a e z (count_one w) (am_one_live w) (am_rev ae) (bl_weight_one w) az
      exact ⟨count_move w (count_one w) ez,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ez⟩,
        fun no => (no ae).elim⟩
    intro p a b hp ha na ih pa z ok bz
    have ab : CountDvd Q e o a b := ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩
    have prev := fun q hq qa => ok q hq (cd_trans w qa ab)
    obtain ⟨v,av⟩ := obs.1 a ha na
    obtain ⟨hv,ev,_⟩ := ih v prev av
    obtain ⟨j,_,rv⟩ := cd_mul w hr hv
    have jz := bb_lower_step w data fac hr good hp (ok p hp ⟨a,ha,pa⟩) ha na prev pa av bz rv
    have rz := within_trans w (be_mono w hr ev (am_one_right w (cd_axis w hr)) rv) jz
    obtain ⟨i,hi,ri⟩ := id rz
    exact ⟨count_add w hr hi ri,within_trans w (be_pos w hr nr) rz,fun _ => rz⟩
  exact ⟨all.1,all.2.2 ne⟩

#print axioms bb_lower_count
#print axioms bb_lower_step
#print axioms bb_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
