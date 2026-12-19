import HJDivision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

/-- Moving the whole product by a unit can be absorbed in the right
    factor, without changing its associate class. -/
theorem hj_shift_factor (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hx : Gaussian Q e o i x) (px : am_mul Q e o p x y)
    (ym : Associate Q e o i y m) :
    ∃ b, Gaussian Q e o i b ∧ Associate Q e o i x b ∧ am_mul Q e o p b m := by
  obtain ⟨v,hv,vy⟩ := ym
  obtain ⟨b,vx,_⟩ := am_total w (ad_axis w vy) x
  exact ⟨b,gaussian_mul w hi hv.1 hx vx,⟨v,hv,vx⟩,packet_commute w vx px vy⟩

/-- Every prime divisor of any associate of the recovered power has
    the original prime's class. This includes the empty power. -/
theorem hj_factors (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pow : rpow_at Q e o p a x) :
    Gaussian Q e o i x ∧ ¬ SameRow Q x o ∧
    ∀ y, Associate Q e o i x y → ∀ r, PrimeEquation Q e o i r →
      Divides Q e o i r y → Associate Q e o i p r := by
  refine rpow_induct pow (fun _ x => Gaussian Q e o i x ∧ ¬ SameRow Q x o ∧
    ∀ y, Associate Q e o i x y → ∀ r, PrimeEquation Q e o i r →
      Divides Q e o i r y → Associate Q e o i p r) ?_ ?_
  · intro b u _ ue
    have unit := unit_move w (unit_one w hi) (am_rev ue)
    refine ⟨unit.1,fun h => am_one_live w (am_trans (am_rev ue) h),?_⟩
    intro y uy r hr ry
    have hy := (associate_unit w).mp (associate_trans w hi ((associate_unit w).mpr unit) uy)
    exact (prime_misses_unit w hi hr hy ry).elim
  rintro b c u v _ ⟨hu,nu,ih⟩ _ pu
  refine ⟨gaussian_mul w hi hp.1 hu pu,aq_live w pu hp.2.1 nu,?_⟩
  intro m vm r hr rm
  obtain ⟨s,hs,us,ps⟩ := hj_shift_factor w hi hu pu vm
  rcases hj_prime_divides_product w hi hr hp.1 hs ps rm with rp|rs
  · exact associate_back w ((prime_match w hi hr hp).mp rp)
  exact ih s us r hr rs

/-- Strip the last factor from any representative of the next power.
    The remaining endpoint may be a different associate. -/
theorem hj_predecessor (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pow : rpow_at Q e o p a x)
    (inc : IntrinsicSum Q a e c) (px : am_mul Q e o p x y)
    (ym : Associate Q e o i y m) (hr : PrimeEquation Q e o i r)
    (hq : Gaussian Q e o i q) (rq : am_mul Q e o r q m) :
    Associate Q e o i p r ∧ Associate Q e o i x q := by
  obtain ⟨hx,nx,_⟩ := hj_factors w hi hp pow
  have pr := (hj_factors w hi hp (rpow_succ pow inc px)).2.2 m ym r hr ⟨q,hq,rq⟩
  obtain ⟨s,hs,xs,ps⟩ := hj_shift_factor w hi hx px ym
  have live : ¬ SameRow Q m o := by
    intro mo
    obtain ⟨v,_,vm⟩ := associate_back w ym
    exact aq_live w px hp.2.1 nx ((am_zero w vm).mpr (.inr mo))
  exact ⟨pr,associate_trans w hi xs ((cofactor_class w live hq hs rq ps).mp pr)⟩

theorem hj_same_norm (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (pn : NormAt Q e o p n) (hr : Gaussian Q e o i r)
    (pr : Associate Q e o i p r) : NormAt Q e o r n := by
  obtain ⟨v,hv,vp⟩ := pr
  obtain ⟨c,rc,_⟩ := gaussian_norm w hi hr
  have ec := norm_mul w (unit_norm w hi hv) pn vp rc
  obtain ⟨a,ra,prod⟩ := rc
  exact ⟨a,ra,am_move w prod am_refl am_refl (am_congr w ec am_one_left am_refl am_refl)⟩

#print axioms hj_shift_factor
#print axioms hj_factors
#print axioms hj_predecessor
#print axioms hj_same_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
