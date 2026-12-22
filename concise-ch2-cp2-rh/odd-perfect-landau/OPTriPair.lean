import OPTriSole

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

/-- Among two different mixed squares, one has a reading
    divisible by r². It can then be removed by its free period. -/
theorem op_tri_pair {Q' Y I C H B : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (rt : ¬ SameRow Q r t) (rr : am_mul Q e o r r p)
    (hg : rc_count Q e o g) (rg : CountDvd Q e o r g) (eg : IntrinsicSum Q e g x)
    (hs : rc_count Q e o s) (se : CongruentCount Q e o r s e)
    (rs : am_mul Q e o r s a) (gg : IntrinsicSum Q g g a)
    (xe : CongruentCount Q e o r x e) (nx : ¬ CongruentCount Q e o p x e)
    (hq : CountPrime Q e o q) (one : CongruentCount Q e o t q e)
    (full : rpow_at Q e o q d Q') (scan : DivisorRead Q e o Q' i c)
    (rh : rpow_at Q e o r h b) (tb : am_mul Q e o t b c) (rc : CountDvd Q e o r c)
    (hy : CountPrime Q e o y) (one' : CongruentCount Q e o t y e)
    (full' : rpow_at Q e o y d Y) (scan' : DivisorRead Q e o Y I C)
    (rh' : rpow_at Q e o r H B) (tb' : am_mul Q e o t B C) (rc' : CountDvd Q e o r C)
    (diff : ¬ SameRow Q q y) (qy : am_mul Q e o Q' Y z)
    (hv : rc_count Q e o v) (zv : am_mul Q e o z v x)
    (free : OPFreePeriod Q e o r p v) : False := by
  have ht := count_prime_three w two three
  have hp := count_mul w hr.1 hr.1 rr
  have np := aq_live w rr hr.2.1 hr.2.1
  have hQ := op_period_power_count w hq.1 full
  have hY := op_period_power_count w hy.1 full'
  rcases cd_decide w hp (count_read_counts w scan.2).2.2 with pc|nc
  · have back := op_quint_power w ht three hr rt rr hq full scan pc
    obtain ⟨m,hm,qv⟩ := cd_mul w hQ hv
    exact op_tri_sole w two three four hr rt rr hg rg eg hs se rs gg xe nx
      hy one' full' scan' rh' tb' rc' hm
      (op_reassociate w (aq_comm w qy (cd_axis w hY)) qv zv)
      (op_period_pair w hr hp np qv back free)
  rcases cd_decide w hp (count_read_counts w scan'.2).2.2 with pc|nc'
  · have back := op_quint_power w ht three hr rt rr hy full' scan' pc
    obtain ⟨m,hm,yv⟩ := cd_mul w hY hv
    exact op_tri_sole w two three four hr rt rr hg rg eg hs se rs gg xe nx
      hq one full scan rh tb rc hm (op_reassociate w qy yv zv)
      (op_period_pair w hr hp np yv back free)
  have tr := op_tri_thin w ht hr rt rr rh tb rc nc
  have tr' := op_tri_thin w ht hr rt rr rh' tb' rc' nc'
  exact diff (op_exact_base w hq hy (roc_live w (count_one w) two) full full'
    scan scan' am_refl (am_congr w tr tr' am_refl am_refl))

#print axioms op_tri_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
