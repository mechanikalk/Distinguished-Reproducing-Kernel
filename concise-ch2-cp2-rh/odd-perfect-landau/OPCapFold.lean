import OPCapFoldScale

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

/-- At every power of q the size allowed for each piece is the
    preceding power times 2^u. The step uses hH+H=qH, lifting
    the first pair from the preceding modulus before subtracting. -/
theorem op_cap_fold_all {H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q)
    (he : IntrinsicSum Q h e q) (hu : rpow_at Q e o h u H) :
    ∀ A j R Y t, rpow_at Q e o d u A → rpow_at Q e o q j R →
      am_mul Q e o q R Y → am_mul Q e o A R t → OPCapFoldAt Q e o Y t H := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  obtain ⟨g,hg,ge⟩ := (rc_cases hq.1).resolve_left hq.2.1
  have hh := count_move w hg (rc_injective w ge he am_refl)
  refine rpow_induct hu (fun u H => ∀ A j R Y t, rpow_at Q e o d u A →
    rpow_at Q e o q j R → am_mul Q e o q R Y → am_mul Q e o A R t →
    OPCapFoldAt Q e o Y t H) ?_ ?_
  · intro u H _ unit A j R Y t du jr qr ar
    have hr := op_period_power_count w hq.1 jr
    have nr := op_pow_live w hq.2.1 jr
    have ht := count_mul w (op_period_power_count w hd du) hr ar
    have nt := aq_live w ar (op_pow_live w nd du) nr
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    exact ⟨e,o,one,rc_null am_refl,divisor_within w one nt ⟨t,ht,am_one_left⟩,
      ⟨t,ht,(zero t).1⟩,H,(zero H).2,residue_of_row w (count_mul w hq.1 hr qr)
        (aq_live w qr hq.2.1 nr) (count_move w one (am_rev unit)) unit⟩
  intro i u G H prev ih iu step A j R Y t du jr qr ar
  have hG := op_period_power_count w hh prev
  have hr := op_period_power_count w hq.1 jr
  obtain ⟨B,_,di,_⟩ := rpow_total w (cd_axis w hd) (rpow_count prev)
  have hB := op_period_power_count w hd di
  obtain ⟨s,_,br⟩ := cd_mul w hB hr
  obtain ⟨K,_,qg⟩ := cd_mul w hq.1 hG
  have sum := ad_right w (an_group w) he step am_one_left qg
  have dbl := (ri_double w two).mp (op_reassociate w ((rpow_step w di iu).mp du) br ar)
  have left := op_cap_fold_up w hq hG hB jr qr qg br
    (fun i r y v qi qri bv => ih B i r y v di qi qri bv)
  exact op_cap_fold_sub w (count_mul w hq.1 hr qr) (aq_live w qr hq.2.1 (op_pow_live w hq.2.1 jr))
    (count_mul w hh hG step) sum dbl left (ih B j R Y s di jr qr br)

/-- For h+1=q and Y=qR a positive power of q, the residue of
    h^u is a difference of counts each at most 2^u R. -/
theorem op_cap_fold {R Y D' H : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hq : CountPrime Q e o q) (he : IntrinsicSum Q h e q)
    (jr : rpow_at Q e o q j R) (qr : am_mul Q e o q R Y)
    (du : rpow_at Q e o d u D') (hu : rpow_at Q e o h u H) :
    ∃ a b t, rc_count Q e o a ∧ rc_count Q e o b ∧ am_mul Q e o D' R t ∧
      Within Q e o a t ∧ Within Q e o b t ∧
      ∃ s, IntrinsicSum Q H b s ∧ CongruentCount Q e o Y s a := by
  obtain ⟨t,_,dr⟩ := cd_mul w (op_period_power_count w (rc_succ (count_one w) two) du)
    (op_period_power_count w hq.1 jr)
  obtain ⟨a,b,ha,hb,at',bt,hit⟩ := op_cap_fold_all w two hq he hu D' j R Y t du jr qr dr
  exact ⟨a,b,t,ha,hb,dr,at',bt,hit⟩

#print axioms op_cap_fold_all
#print axioms op_cap_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
