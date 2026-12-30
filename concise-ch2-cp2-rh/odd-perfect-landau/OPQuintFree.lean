import OPQuintMixed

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

/-- The mixed fourth power inherits the free return
    whenever its reading contains the square of r. -/
theorem op_quint_power {F : X} (w : rw_marked Q e o f M D P)
    (hf : CountPrime Q e o F) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (rf : ¬ SameRow Q r F) (rr : am_mul Q e o r r p)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q l y)
    (scan : DivisorRead Q e o y i b) (pb : CountDvd Q e o p b) :
    OPFreePeriod Q e o r p y := by
  have miss := op_distinct_free w hf hr (fun fr => rf (am_rev fr))
  obtain ⟨k,a,rk,qk,ae⟩ := op_mixed_free_base w hr rr hq full scan pb five miss
  obtain ⟨u,yk,ue⟩ := op_period_swap w (count_mul w hr.1 hr.1 rr)
    (aq_live w rr hr.2.1 hr.2.1) full qk ae
  exact ⟨k,u,rk,yk,ue⟩

/-- If the complement returns freely after removal of five,
    the mixed reading can contain neither one nor more copies of r. -/
theorem op_quint_free {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (rf : ¬ SameRow Q r F) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (xe : CongruentCount Q e o r x e) (nx : ¬ CongruentCount Q e o p x e)
    (hq : CountPrime Q e o q) (low : Within Q e o F q)
    (full : rpow_at Q e o q l y) (scan : DivisorRead Q e o y i c)
    (rh : rpow_at Q e o r h b) (fb : am_mul Q e o F b c) (rv : CountDvd Q e o r c)
    (hm : rc_count Q e o m) (ym : am_mul Q e o y m x)
    (back : OPFreePeriod Q e o r p m) : False := by
  have hf := op_five_prime w two three four five
  have hb := op_period_power_count w hr.1 rh
  have ne : ¬ SameRow Q b e := by
    intro be
    have cf := am_congr w fb (am_one_right w (cd_axis w hf.1)) am_refl be
    exact op_distinct_free w hf hr (fun fr => rf (am_rev fr)) (cd_move w rv am_refl cf)
  rcases op_pure_twice w hr rh rr hb (cd_self w hb) ne with br|pb
  · exact op_quint_mixed w two three four five hr rf rr hg rg eg hs se rs gg hq low
      full scan (am_move w fb am_refl br am_refl) hm ym back
  have pc := cd_trans w pb (show CountDvd Q e o b c from ⟨F,hf.1,aq_comm w fb (cd_axis w hb)⟩)
  have first := op_quint_power w hf five hr rf rr hq full scan pc
  exact nx (op_free_lift w hr rr (count_add w (count_one w) hg eg) xe
    (op_period_pair w hr (count_mul w hr.1 hr.1 rr) (aq_live w rr hr.2.1 hr.2.1) ym first back))

#print axioms op_quint_power
#print axioms op_quint_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
