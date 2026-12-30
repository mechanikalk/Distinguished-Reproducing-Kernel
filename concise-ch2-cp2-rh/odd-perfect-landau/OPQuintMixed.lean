import OPQuintLow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The mixed block alone cannot supply the correction.
    Removing five from both readings would force a double
    to share the row of one. -/
theorem op_quint_mixed {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (rf : ¬ SameRow Q r F) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (hq : CountPrime Q e o q) (low : Within Q e o F q)
    (full : rpow_at Q e o q l y) (scan : DivisorRead Q e o y i b) (fr : am_mul Q e o F r b)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x)
    (back : OPFreePeriod Q e o r p m) : False := by
  have one := count_one w
  have hd := rc_succ one two
  have hl := rc_succ (rc_succ hd three) four
  have hf := op_five_prime w two three four five
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,hh,he⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨v,hv,lh⟩ := cd_mul w hl hh
  obtain ⟨z,vv⟩ := plus v v
  have zr := op_quint_low w two three four five hr hq low full scan fr hh he lh vv
  obtain ⟨j,hj,fh⟩ := cd_mul w hf.1 hh
  obtain ⟨k,_,rj⟩ := cd_mul w hr.1 hj
  have hb := aq_comm w (am_compose w (aq_comm w fr (cd_axis w hr.1)) fh rj) (cd_axis w hh)
  obtain ⟨n,_,qy⟩ := cd_mul w hq.1 (op_period_power_count w hq.1 full)
  have eu := an_swap w (op_geometric w hq full scan he qy hb)
  obtain ⟨u,_,fv⟩ := cd_mul w hf.1 hv
  have lj := aq_comm w (am_compose w fh (aq_comm w lh (cd_axis w hh)) fv) (cd_axis w hl)
  have hz := count_add w hv hv vv
  obtain ⟨u',_,fz⟩ := cd_mul w hf.1 hz
  have eq := op_quint_correction w hr rr hg rg eg hs se rs gg hq.1 full
    (rpow_succ full five qy) hj rj eu lj (ag_distrib w vv fv fv fz) hm ym back
  have re := op_residue_cancel w hr hf.1 (op_distinct_free w hf hr (fun h => rf (am_rev h)))
    one hz (am_one_right w (cd_axis w hf.1)) fz eq
  obtain ⟨i',hi,ie⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have er : Smaller Q e o e r :=
    ⟨i',hi,fun io => hr.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie))),an_swap w ie⟩
  have ez := residue_small_eq w hr.1 one hz er zr re
  have de := (factor_one w hd hv (am_move w ((ri_double w two).mpr vv) am_refl am_refl (am_rev ez))).1
  exact am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de)

#print axioms op_quint_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
