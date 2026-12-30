import AbcOddTransfer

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

/-- The reverse estimate keeps the index. The odd radical s
    accounts for the input radical r up to a factor of six. -/
theorem abc_odd_reverse (w : rw_marked Q e o f M D P) {E N H T : X}
    (hd : rc_count Q e o d) (hE : rc_count Q e o E)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (part : AbcOddPart Q e o d E N i u b c v)
    (point : AbcPoint Q e o e b c n r) (vs : AbcRadical Q e o v s)
    (div : ∀ y, am_mul Q e o m s y → CountDvd Q e o r y)
    (kl : IntrinsicSum Q k e l) (ml : rpow_at Q e o m l x)
    (hH : rc_count Q e o H) (Hx : am_mul Q e o H x T)
    (bound : AbcEstimate Q e o c r k H) : AbcEstimate Q e o v s k T := by
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨du,_,hv,nv,_,eb,g,eu,gv⟩ := part
  have vb : CountDvd Q e o v b :=
    ⟨g,count_mul w hE (abc_power_count w hd du) eu,aq_comm w gv (cd_axis w hv)⟩
  have vc := within_trans w (divisor_within w hv point.2.2.2.1 vb)
    (show Within Q e o b c from ⟨e,count_one w,an_swap w eb⟩)
  obtain ⟨y,hy,ms⟩ := cd_mul w hm vs.1
  have ny := aq_live w ms nm ((abc_radical_iff w hv nv).mp vs).2.1
  have ry := divisor_within w hr ny (div y ms)
  exact abc_estimate_scale w hm vs.1 hH kl ms ml Hx
    (abc_raise_radical w hr hy hH ry (abc_estimate_lower w hv hc vc bound))

/-- The index itself can enforce any specified linear failure:
    if 6L ≤ i then Lr ≤ 6Ls ≤ 2^i v ≤ b. -/
theorem abc_chain_large (w : rw_marked Q e o f M D P) {E N : X}
    (two : IntrinsicSum Q e e d) (hE : rc_count Q e o E)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (part : AbcOddPart Q e o d E N i u b c v)
    (point : AbcPoint Q e o e b c n r) (vs : AbcRadical Q e o v s)
    (div : ∀ y, am_mul Q e o m s y → CountDvd Q e o r y)
    (hl : rc_count Q e o l) (lm : am_mul Q e o l m a) (ai : Within Q e o a i)
    (lr : am_mul Q e o l r z) : Smaller Q e o z c := by
  obtain ⟨_,_,_,_,hr,_⟩ := abc_positive w point
  obtain ⟨du,_,hv,nv,_,eb,g,eu,gv⟩ := part
  have prime := abc_leg_two_prime w two
  have hu := abc_power_count w prime.1 du
  have hg := count_mul w hE hu eu
  have ng : ¬ SameRow Q g o := fun go => point.2.2.2.1 ((am_zero w gv).mpr (.inl go))
  have ug := divisor_within w hu ng
    (show CountDvd Q e o u g from ⟨E,hE,aq_comm w eu (cd_axis w hu)⟩)
  have ha := count_mul w hl hm lm
  have ag := within_trans w ai (within_trans w (abc_prime_power_high w prime (rpow_count du) du) ug)
  have sv := divisor_within w vs.1 nv ((vs.2 v hv).mpr fun _ _ _ _ pv => pv)
  obtain ⟨y,hy,ms⟩ := cd_mul w hm vs.1
  obtain ⟨q,_,ly⟩ := cd_mul w hl hy
  have ny := aq_live w ms nm ((abc_radical_iff w hv nv).mp vs).2.1
  have ry := divisor_within w hr ny (div y ms)
  have zq := abc_mul_mono w hl hy (abc_within_self w l) ry lr ly
  have qb := abc_mul_mono w ha hv ag sv (am_compose w lm ms ly) gv
  obtain ⟨g',hg',zg⟩ := within_trans w zq qb
  obtain ⟨p,ge⟩ := (an_group w).reversible.toProbeSum.total g' e
  exact ⟨p,rc_succ hg' ge,roc_live w hg' ge,az_rotate w zg ge (an_swap w eb)⟩

#print axioms abc_odd_reverse
#print axioms abc_chain_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
