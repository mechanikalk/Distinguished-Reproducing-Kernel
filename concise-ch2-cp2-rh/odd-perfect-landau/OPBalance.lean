import OPReflectionGap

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

/-- Multiplication by two leaves every odd prime tally unchanged. -/
theorem op_double_tally (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (perfect : IntrinsicSum Q n n s) (oq : ¬ CountDvd Q e o d q)
    (tj : CountMultiplicity Q e o q n j) : CountMultiplicity Q e o q s j := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  have miss : PrimeHit Q e o q d o :=
    .inr ⟨fun dq => oq (cd_move w (cd_self w hd) am_refl dq),am_refl⟩
  have td : CountMultiplicity Q e o q d o :=
    tally_push w pd miss (tally_start am_refl am_refl) (am_one_right w (cd_axis w hd)) (zero o).1
  obtain ⟨z,_,dz⟩ := cd_mul w hd (tally_input w tj).1
  have zs := (an_group w).single (ad_right w (an_group w) two am_one_left am_one_left dz) perfect
  exact tally_product w td tj (am_move w dz am_refl am_refl zs) (zero j).1

/-- Doubling preserves the multiplicity of every odd prime. In a coprime
    split of a perfect count, the second reading therefore carries the
    full power exactly when the first reading misses the prime. -/
theorem op_power_balance (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (cop : CountCoprime Q e o a b) (ab : am_mul Q e o a b n)
    (first : DivisorRead Q e o a i u) (second : DivisorRead Q e o b h v)
    (read : DivisorRead Q e o n c s) (perfect : IntrinsicSum Q n n s)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q)
    (tj : CountMultiplicity Q e o q n j) (pow : rpow_at Q e o q j r) :
    CountDvd Q e o r v ↔ ¬ CountDvd Q e o q u := by
  have uv := op_coprime_product w cop ab first second read
  have ts := op_double_tally w two perfect oq tj
  constructor
  · rintro ⟨y,hy,ry⟩ ⟨x,hx,qx⟩
    obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total j e
    obtain ⟨t,qr,_⟩ := am_total w (cd_axis w hq.1) r
    obtain ⟨l,hl,xy⟩ := cd_mul w hx hy
    have qt := rpow_succ pow jk qr
    exact read_no_back w ⟨e,count_one w,am_one_live w,jk⟩
      ((multiplicity_power_test w hq ts qt).mp ⟨l,hl,aq_quad w qx ry qr xy uv⟩)
  intro qu
  have rs := (multiplicity_power_test w hq ts pow).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  exact op_power_cancel w hq pow (count_read_counts w first.2).2.2
    (count_read_counts w second.2).2.2 qu uv rs

#print axioms op_double_tally
#print axioms op_power_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
