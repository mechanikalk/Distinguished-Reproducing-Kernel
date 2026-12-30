import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n m b H t x : X}

/-- A reading different from zero and one leaves both factors of
    the gcd split nonunit. Their primes lie on opposite sides of m. -/
theorem abc_band_mixed (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (hm : rc_count Q e o m)
    (pre : AbcFoldPrefix Q e o m b) (clock : AbcWindow Q e o H t)
    (nH : Within Q e o n H) (bx : rpow_at Q e o b t x)
    (miss : ¬ CountDvd Q e o n x) (off : ¬ CongruentCount Q e o n x e) :
    ∃ p q, CountPrime Q e o p ∧ CountPrime Q e o q ∧
      CountDvd Q e o p n ∧ CountDvd Q e o q n ∧ Within Q e o q m ∧ Smaller Q e o m p := by
  have hx := abc_power_count w pre.1 bx
  obtain ⟨y,hy,ye⟩ := (rc_cases hx).resolve_left (abc_power_live w pre.1 pre.2.1 bx)
  obtain ⟨A,gx⟩ := count_gcd w hx hn
  obtain ⟨B,gy⟩ := count_gcd w hy hn
  obtain ⟨hA,hB,AB,_,read⟩ := abc_window_parts w clock hn nn nH pre.1 bx hy (an_swap w ye) gx gy
  have nA : ¬ SameRow Q A o := fun ao => nn ((am_zero w AB).mpr (.inl ao))
  have nB : ¬ SameRow Q B o := fun bo => nn ((am_zero w AB).mpr (.inr bo))
  have Ae : ¬ SameRow Q A e := by
    intro ae
    have nb := am_congr w AB am_one_left ae am_refl
    have div := cd_move w (cd_self w hB) (am_rev nb) am_refl
    have cop := (read n hn (cd_self w hn)).2.mp div
    exact off (clock.2.2.2 n b x hn nn nH pre.1 cop bx)
  have Be : ¬ SameRow Q B e := by
    intro be
    have na := am_congr w AB (am_one_right w (cd_axis w hA)) am_refl be
    exact miss (cd_move w gx.2.1 (am_rev na) am_refl)
  obtain ⟨p,hp,pB⟩ := count_prime_factor w hB nB Be
  obtain ⟨q,hq,qA⟩ := count_prime_factor w hA nA Ae
  have pn := cd_trans w pB gy.2.2.1
  have qn := cd_trans w qA gx.2.2.1
  have cop := (read p hp.1 pn).2.mp pB
  have smooth := (read q hq.1 qn).1.mp qA
  refine ⟨p,q,hp,hq,pn,qn,(pre.2.2 q hq).mp (smooth.2.2 q hq (cd_self w hq.1)),?_⟩
  exact (abc_order w hp.1 hm).resolve_left fun pm =>
    hp.2.2.1 (cop p hp.1 (cd_self w hp.1) ((pre.2.2 p hp).mpr pm))

#print axioms abc_band_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
