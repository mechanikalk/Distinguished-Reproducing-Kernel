import OPMixedEnvelope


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


/-- Divide k+1 by x. A bounded quotient forces a bounded x.
    The greatest common divisor absorbs all copies carried by u.
    Only a prime above u needs the second comparison at modulus Y. -/
theorem op_mixed_common {A P' Y B L G Z U V D' I E J T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (hG : rc_count Q e o G)
    (eg : Smaller Q e o e G) (dg : IntrinsicSum Q d G r)
    (pow : rpow_at Q e o r k A) (first : DivisorRead Q e o A i P')
    (pe : IntrinsicSum Q P' e n) (zz : IntrinsicSum Q z z n)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) (hz : rc_count Q e o z)
    (uz : am_mul Q e o u z Z) (uu : IntrinsicSum Q u u U)
    (ll : IntrinsicSum Q U U V) (vr : Within Q e o V r)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y)
    (nj : ¬ SameRow Q j o) (hit : CountDvd Q e o Y Z)
    (scan : DivisorRead Q e o Y l b) (rx : rpow_at Q e o r x B)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (gu : Within Q e o g u) (gb : am_mul Q e o g B b)
    (ke : IntrinsicSum Q k e L) (hv : rc_count Q e o v)
    (vx : am_mul Q e o v x y) (yc : IntrinsicSum Q y c L)
    (hc : rc_count Q e o c) (cx : Smaller Q e o c x)
    (hm : rc_count Q e o m) (me : IntrinsicSum Q m e D')
    (de : IntrinsicSum Q D' e I) (ie : IntrinsicSum Q I e E)
    (em : am_mul Q e o E m J) (tj : IntrinsicSum Q t J T) (vm : Within Q e o v m) :
    Smaller Q e o x T := by
  have one := count_one w
  have hd := rc_succ one two
  have hU := count_add w hu hu uu
  have ur := within_trans w ⟨U,hU,ll⟩ vr
  have gr := within_trans w gu (within_trans w ⟨u,hu,uu⟩ ur)
  have hY := (count_read_counts w scan.2).1
  obtain ⟨h,hh,he⟩ := (rc_cases hq.1).resolve_left hq.2.1
  obtain ⟨a,ha,ga⟩ := cd_mul w hg hh
  obtain ⟨C,_,pc,_⟩ := rpow_total w (cd_axis w hr.1) hc
  obtain ⟨H,_,ph,_⟩ := rpow_total w (cd_axis w ha) hv
  have hH := op_period_power_count w ha ph
  obtain ⟨F,_,gh⟩ := cd_mul w hG hH
  obtain ⟨W,hW,lr⟩ := cd_mul w hU hr.1
  obtain ⟨W',_,ah⟩ := cd_mul w hW hH
  obtain ⟨M',N,hM,nM,my,mz,um,yn⟩ := op_mixed_part w hu nu hY scan.1 hz uz hit
  have sign := op_mixed_sign w two hr hG dg pow first pe zz hq full scan rx hg gb
    hM nM my mz ke hh he ga vx yc pc ph gh
  have height := op_mixed_small w two hr hq hG eg dg full scan hg ng rx gb cx pc hH
    gh hu uu ll vr hM um yn sign lr ah
  obtain ⟨K,hK,dk⟩ := cd_mul w hd hg
  obtain ⟨P'',_,kp,_⟩ := rpow_total w (cd_axis w hK) hv
  obtain ⟨S,_,ap⟩ := cd_mul w hG (op_period_power_count w hK kp)
  obtain ⟨R,ss⟩ := (an_group w).reversible.toProbeSum.total S S
  have alt : Within Q e o q u ∨ Within Q e o q R := by
    rcases op_cap_strip w hu nu hz hq full uz hit with low|yz
    · exact .inl low
    have whole := op_mixed_sign w two hr hG dg pow first pe zz hq full scan rx hg gb
      hY scan.1 (cd_self w hY) yz ke hh he ga vx yc pc ph gh
    exact .inr (op_mixed_cut w two hr hG eg dg hq full nj scan hg rx gb cx pc hh he
      ga ph gh whole dk kp ap ss)
  obtain ⟨W'',_,pw,_⟩ := rpow_total w (cd_axis w hr.1) (rc_succ (rc_succ hm me) de)
  have qw := op_mixed_base w two hr hG dg hu uu ur hg gu dk kp ap ss alt hm vm me de pw
  exact op_mixed_envelope w two three hr hq full scan hg ng gr rx gb hh he ga ph ur lr ah
    height pw qw hm vm ie em tj

#print axioms op_mixed_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
