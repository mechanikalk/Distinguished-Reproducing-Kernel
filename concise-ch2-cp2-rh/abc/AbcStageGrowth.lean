import AbcStage
import AbcFreshGrowth
import AbcFreshPrime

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

variable {E N : X}

/-- The same congruence holds for every divisor, including products
    with repeated prime factors. -/
theorem abc_fresh_divisors (w : rw_marked Q e o f M D P)
    (nt : ¬ SameRow Q t o) (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (all : ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
      ∃ m, rc_count Q e o m ∧ IntrinsicSum Q m e p ∧ CountDvd Q e o g m)
    (hq : rc_count Q e o q) (qt : CountDvd Q e o q t) :
    CongruentCount Q e o g q e := by
  have nq : ¬ SameRow Q q o := by
    intro qo
    obtain ⟨_,_,mul⟩ := qt
    exact nt ((am_zero w mul).mpr (.inl qo))
  refine count_prime_induction w hq nq (fun a => CountDvd Q e o a t →
    CongruentCount Q e o g a e) ?_ ?_ qt
  · intro a ae _
    exact residue_symm (residue_of_row w hg ng (count_one w) (am_rev ae))
  intro p a b hp ha _ ih pa bt
  have pt := cd_trans w (show CountDvd Q e o p b from ⟨a,ha,pa⟩) bt
  have at' := cd_trans w (show CountDvd Q e o a b from
    ⟨p,hp.1,aq_comm w pa (cd_axis w ha)⟩) bt
  obtain ⟨m,_,me,k,hk,gk⟩ := all p hp pt
  have pe := residue_symm (residue_add_multiple w (count_one w) hg ng hk gk (an_swap w me))
  exact residue_mul w hg ng pe (ih at') pa am_one_left

theorem abc_stage_increment (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m)
    (du : rpow_at Q e o d i u) (fresh : AbcFresh Q e o d N i t)
    (nt : ¬ SameRow Q t o) (ne : ¬ SameRow Q t e) (odd : ¬ CountDvd Q e o d t)
    (rad : AbcRadical Q e o t r) :
    ∃ g, am_mul Q e o h u g ∧ Smaller Q e o g r ∧
      ∀ q, rc_count Q e o q → CountDvd Q e o q t → CongruentCount Q e o g q e := by
  obtain ⟨two,three,dd,_,tt,_⟩ := base
  obtain ⟨ht,U,c,l,dU,nc,ce,dt⟩ := fresh
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  obtain ⟨g,hg,hu⟩ := cd_mul w (count_mul w hd hd dd) (abc_power_count w hd du)
  have ng := aq_live w hu (aq_live w dd nd nd) (abc_power_live w hd nd du)
  have hU := am_move w hu am_refl (rpow_unique w du dU) am_refl
  have all := fun p (hp : CountPrime Q e o p) (pt : CountDvd Q e o p t) =>
    abc_fresh_prime w two three tt dU nc ce dt ht odd hp pt dd hU
  exact ⟨g,hu,abc_fresh_lower w ht nt ne rad hg ng all,
    fun _ hq qt => abc_fresh_divisors w nt hg ng all hq qt⟩

/-- Accumulate the forced radical growth, without an estimate on
    multiplicity or any hypothesis on uniform bounds. -/
theorem abc_stage_growth (w : rw_marked Q e o f M D P)
    (base : AbcChainBase Q e o d a h E N m) (hi : rc_count Q e o i) :
    ∀ u b c v s, AbcStage Q e o d h E N i u b c v s →
      ∀ x y, rpow_at Q e o u i x → am_mul Q e o s s y → Within Q e o x y := by
  refine rc_induct hi (fun i => ∀ u b c v s, AbcStage Q e o d h E N i u b c v s →
    ∀ x y, rpow_at Q e o u i x → am_mul Q e o s s y → Within Q e o x y) ?_ ?_
  · intro i io u b c v s stage x y ux ss
    have se := (abc_stage_start w base io stage).2
    have hu := abc_power_count w (rc_succ (count_one w) base.1) stage.1.1
    have xe := (rpow_zero_iff w (cd_axis w hu) io).mp ux
    have ye := am_congr w ss am_one_left se se
    obtain ⟨q,hq,eq⟩ := abc_within_self w e
    exact ⟨q,hq,(ag_rows w (am_rev xe) am_refl (am_rev ye)).mp eq⟩
  intro i j hi prev ij U B C V S next
  obtain ⟨u,b,c,v,s,stage⟩ := abc_stage_exists w base hi
  obtain ⟨t,r,fresh,nt,ne,odd,_,_,_,rad,sr,_,_⟩ := abc_stage_step w base stage ij next
  obtain ⟨g,hu,gr,_⟩ := abc_stage_increment w base stage.1.1 fresh nt ne odd rad
  exact abc_fresh_growth w base.1 base.2.2.1 stage.1.1 ij next.1.1 hu rad.1 gr
    stage.2.2.1.1 sr (prev u b c v s stage)

#print axioms abc_fresh_divisors
#print axioms abc_stage_increment
#print axioms abc_stage_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
