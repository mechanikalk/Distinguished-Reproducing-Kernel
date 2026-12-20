import OPOffPair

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

/-- The two retained residues force the product of consecutive
    moduli to divide the displacement. -/
theorem op_off_product (w : rw_marked Q e o f M D P)
    (same : OPOffAgreement Q e o p m x y)
    (hl : rc_count Q e o l) (xl : IntrinsicSum Q x l y)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (ge : IntrinsicSum Q g e h)
    (hm : Within Q e o h m) (pg : ¬ CountDvd Q e o p g) (ph : ¬ CountDvd Q e o p h)
    (gh : am_mul Q e o g h b) : CountDvd Q e o b l := by
  have one := count_one w
  have hh := rc_succ hg ge
  have gm := within_trans w (show Within Q e o g h from ⟨e,one,ge⟩) hm
  have cop : CountCoprime Q e o g h := by
    intro q hq qg qh
    obtain ⟨v,hv,qv⟩ := cd_diff w hq one qg qh ge
    exact (factor_one w hq hv qv).1
  exact crt_product_dvd w hg hh gh cop
    (residue_gap_dvd w hg hl xl (same g hg ng gm pg))
    (residue_gap_dvd w hh hl xl (same h hh (roc_live w hg ge) hm ph))

/-- Even after dropping all multiples of the old norm, keeping
    the residues through m=g+3 costs at least g(g+1) steps. -/
theorem op_off_quadratic (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e p) (dx : CountDvd Q e o d x)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (xl : IntrinsicSum Q x l y)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) (ge : IntrinsicSum Q g e h)
    (gt : IntrinsicSum Q g t m) (gh : am_mul Q e o g h b)
    (same : OPOffAgreement Q e o p m x y) : Within Q e o b l := by
  have one := count_one w
  have hh := rc_succ hg ge
  have hp := rc_succ (count_mul w hx hx xx) ae
  have tp := op_off_three w two three hx nx xx ae dx
  obtain ⟨j,he⟩ := (an_group w).reversible.toProbeSum.total h e
  have hj := rc_succ hh he
  have gd := az_rotate w ge two he
  have je := (rc_add_step w three gd).mp gt
  have hm := az_rotate w he two je
  have hd := rc_succ one two
  have hb := count_mul w hg hh gh
  rcases op_off_pair w two three hp tp hg ge he je with ⟨pg,ph⟩|⟨pj,pm⟩
  · exact divisor_within w hb nl (op_off_product w same hl xl hg ng ge ⟨d,hd,hm⟩ pg ph gh)
  have hM := rc_succ hj je
  obtain ⟨v,hv,jm⟩ := cd_mul w hj hM
  have vl := divisor_within w hv nl (op_off_product w same hl xl hj (roc_live w hh he) je
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩ pj pm jm)
  obtain ⟨u,_,jh⟩ := cd_mul w hj hh
  exact op_target_bound w hh ⟨d,hd,gd⟩ gh jh
    (within_trans w (op_within_mul w hj ⟨d,hd,hm⟩ jh jm) vl)

#print axioms op_off_product
#print axioms op_off_quadratic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
