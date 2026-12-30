import AbcMomentLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c n p q r t v x y z B : X}

/-- For a = xA and y dividing b, the comparison B ab ≤ xyz gives
    xy (BA) = B ay ≤ B ab ≤ xy z. Both factors of xy are positive. -/
theorem abc_slope_quotient (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xa : CountDvd Q e o x a) (yb : CountDvd Q e o y b)
    (xy : am_mul Q e o x y p) (pz : am_mul Q e o p z q)
    (hB : rc_count Q e o B) (ab : am_mul Q e o a b t)
    (Bt : am_mul Q e o B t v) (vq : Within Q e o v q) :
    ∃ A U, rc_count Q e o A ∧ (¬ SameRow Q A o) ∧ am_mul Q e o x A a ∧
      am_mul Q e o B A U ∧ Within Q e o U z := by
  obtain ⟨ha,hb,na,nb,_⟩ := point
  obtain ⟨A,hA,xA⟩ := xa
  have nx : ¬ SameRow Q x o := fun xo => na ((am_zero w xA).mpr (.inl xo))
  have nA : ¬ SameRow Q A o := fun Ao => na ((am_zero w xA).mpr (.inr Ao))
  have yb' := divisor_within w hy nb yb
  obtain ⟨j,_,yj⟩ := yb
  have ny : ¬ SameRow Q y o := fun yo => nb ((am_zero w yj).mpr (.inl yo))
  have hp := count_mul w hx hy xy
  obtain ⟨U,hU,BA⟩ := cd_mul w hB hA
  obtain ⟨l,hl,ay⟩ := cd_mul w ha hy
  obtain ⟨L,_,Bl⟩ := cd_mul w hB hl
  have lt := abc_mul_mono w ha hb (abc_within_self w a) yb' ay ab
  have Lv := abc_mul_mono w hB (count_mul w ha hb ab) (abc_within_self w B) lt Bl Bt
  have pA := am_compose w (aq_comm w xy (cd_axis w hy)) xA (aq_comm w ay (cd_axis w hy))
  have Up := am_compose w BA (aq_comm w pA (cd_axis w hA)) Bl
  have pU := aq_comm w Up (cd_axis w hp)
  refine ⟨A,U,hA,nA,xA,BA,(abc_order w hU hz).resolve_right ?_⟩
  intro zU
  exact read_no_back w ((abc_dilate w hz hU hp (aq_live w xy nx ny) pz pU).mp zU)
    (within_trans w Lv vq)

#print axioms abc_slope_quotient
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
