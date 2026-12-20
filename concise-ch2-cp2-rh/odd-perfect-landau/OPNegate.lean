import OPFullHits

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

/-- Compare z + (x + 1) and 1 + x(y + 1). The common total differs
    from both z and the unit by a multiple of q. -/
theorem op_negate_mul (w : rw_marked Q e o f M D P) (hq : CountPrime Q e o q)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xe : IntrinsicSum Q x e a) (ye : IntrinsicSum Q y e b)
    (qa : CountDvd Q e o q a) (qb : CountDvd Q e o q b)
    (xy : am_mul Q e o x y z) : CongruentCount Q e o q z e := by
  have hb := rc_succ hy ye
  obtain ⟨t,_,xb⟩ := cd_mul w hx hb
  have zx := ag_distrib w ye xy (am_one_right w (cd_axis w hx)) xb
  obtain ⟨v,te⟩ := (an_group w).reversible.toProbeSum.total t e
  have za := az_rotate w zx xe te
  obtain ⟨i,hi,qi⟩ := qa
  obtain ⟨j,hj,qj⟩ := cd_trans w qb ⟨x,hx,aq_comm w xb (cd_axis w hb)⟩
  exact residue_trans w hq.1
    (residue_add_multiple w (count_mul w hx hy xy) hq.1 hq.2.1 hi qi za)
    (residue_symm (residue_add_multiple w (count_one w) hq.1 hq.2.1 hj qj (an_swap w te)))

/-- The power alternates between the unit class and a row whose
    successor is divisible by q. At an odd prime these cannot coincide. -/
theorem op_negate_power (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (hx : rc_count Q e o x) (xe : IntrinsicSum Q x e a) (qa : CountDvd Q e o q a)
    (pow : rpow_at Q e o x k b) (be : CongruentCount Q e o q b e) :
    CountDvd Q e o d k := by
  have one := count_one w
  have hd := rc_succ one two
  have plus := (an_group w).reversible.toProbeSum.total
  have test : rc_count Q e o b ∧
      ((CountDvd Q e o d k ∧ CongruentCount Q e o q b e) ∨
        ∃ j t, IntrinsicSum Q k e j ∧ CountDvd Q e o d j ∧
          IntrinsicSum Q b e t ∧ CountDvd Q e o q t) := by
    refine rpow_induct pow (fun i y => rc_count Q e o y ∧
      ((CountDvd Q e o d i ∧ CongruentCount Q e o q y e) ∨
        ∃ j t, IntrinsicSum Q i e j ∧ CountDvd Q e o d j ∧
          IntrinsicSum Q y e t ∧ CountDvd Q e o q t)) ?_ ?_
    · intro i y io ye
      have hy := count_move w one (am_rev ye)
      exact ⟨hy,.inl ⟨cd_zero w hd io,residue_of_row w hq.1 hq.2.1 hy ye⟩⟩
    rintro i j y z _ ⟨hy,ih⟩ ij xy
    refine ⟨count_mul w hx hy xy,?_⟩
    rcases ih with ⟨di,ye⟩|⟨l,t,il,dl,yt,qt⟩
    · obtain ⟨l,jl⟩ := plus j e
      obtain ⟨t,zt⟩ := plus z e
      have zx := residue_mul_right w hq.1 hq.2.1 ye hx (aq_comm w xy (cd_axis w hy)) am_one_left
      have ta := residue_add_right w hq.1 hq.2.1 zx one zt xe
      exact .inr ⟨l,t,jl,cd_add w di (cd_self w hd) (az_rotate w ij two jl),zt,
        residue_dvd_transport w hq.1 (residue_symm ta) qa⟩
    exact .inl ⟨cd_move w dl am_refl ((an_group w).single il ij),
      op_negate_mul w hq hx hy xe yt qa qt xy⟩
  rcases test.2 with ⟨dk,_⟩|⟨_,_,_,_,bt,qt⟩
  · exact dk
  have td := residue_add_right w hq.1 hq.2.1 be one bt two
  obtain ⟨v,hv,qv⟩ := residue_dvd_transport w hq.1 td qt
  have ve := (factor_two w hq.1 hv two qv).resolve_left hq.2.2.1
  have dq := am_congr w qv (am_one_right w (cd_axis w hq.1)) am_refl ve
  exact (odd (cd_move w (cd_self w hd) am_refl dq)).elim

#print axioms op_negate_mul
#print axioms op_negate_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
