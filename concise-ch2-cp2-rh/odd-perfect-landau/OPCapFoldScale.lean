import OPCapFoldStep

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

/-- Multiply a bounded pair by q while passing to the next modulus. -/
theorem op_cap_fold_scale {H K Y : X} (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hr : rc_count Q e o r) (qr : am_mul Q e o q r Y)
    (qh : am_mul Q e o q H K) (qt : am_mul Q e o q t u)
    (pair : OPCapFoldAt Q e o r t H) :
    OPCapFoldAt Q e o Y u K := by
  obtain ⟨a,b,ha,hb,at',bt,s,hb',sa⟩ := pair
  obtain ⟨x,hx,qa⟩ := cd_mul w hq ha
  obtain ⟨y,hy,qb⟩ := cd_mul w hq hb
  obtain ⟨z,_,qs⟩ := cd_mul w hq (residue_counts w hr sa).1
  exact ⟨x,y,hx,hy,op_within_mul w hq at' qa qt,op_within_mul w hq bt qb qt,
    z,ag_distrib w hb' qh qb qs,op_cap_fold_residue w hq nq hr qr sa qs qa⟩

/-- For Y=qR, reduce qH by first reducing H modulo R. If R
    is the unit, qH already has zero remainder modulo Y. -/
theorem op_cap_fold_up {H K R Y A : X} (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (hh : rc_count Q e o H) (ha : rc_count Q e o A)
    (jr : rpow_at Q e o q j R) (qr : am_mul Q e o q R Y)
    (qh : am_mul Q e o q H K) (ar : am_mul Q e o A R t)
    (prev : ∀ i r y u, rpow_at Q e o q i r → am_mul Q e o q r y →
      am_mul Q e o A r u → OPCapFoldAt Q e o y u H) :
    OPCapFoldAt Q e o Y t K := by
  have hr := op_period_power_count w hq.1 jr
  rcases rc_cases (rpow_count jr) with jo|⟨i,hi,ie⟩
  · have re := (rpow_zero_iff w (cd_axis w hq.1) jo).mp jr
    have yq := am_congr w qr (am_one_right w (cd_axis w hq.1)) am_refl re
    have yh := am_move w qh (am_rev yq) am_refl am_refl
    have hy := count_mul w hq.1 hr qr
    have ny := aq_live w qr hq.2.1 (op_pow_live w hq.2.1 jr)
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have ot : Within Q e o o t := ⟨t,count_mul w ha hr ar,(zero t).1⟩
    exact ⟨o,o,rc_null am_refl,rc_null am_refl,ot,ot,K,(zero K).2,
      residue_symm (residue_add_multiple w (rc_null am_refl) hy ny hh yh (zero K).1)⟩
  obtain ⟨r,_,qi,_⟩ := rpow_total w (cd_axis w hq.1) hi
  have h := op_period_power_count w hq.1 qi
  have qri := (rpow_step w qi ie).mp jr
  obtain ⟨u,_,au⟩ := cd_mul w ha h
  have qu : am_mul Q e o q u t := aq_quad w am_one_left qri am_one_left au ar
  exact op_cap_fold_scale w hq.1 hq.2.1 hr qr qh qu (prev i r R u qi qri au)

#print axioms op_cap_fold_scale
#print axioms op_cap_fold_up
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
