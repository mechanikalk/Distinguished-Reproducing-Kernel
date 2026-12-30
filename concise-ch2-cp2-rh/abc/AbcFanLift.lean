import AbcFirstLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c d g m n p q r s t u v x y z F : X}

/-- The gap from x to y is divisible by four. Its half is even,
    so the midpoint is odd and the sum of the endpoints is twice
    this odd count. Use that sum in the difference of squares. -/
theorem abc_fan_lift_step (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (hx : rc_count Q e o x) (odd : ¬ CountDvd Q e o d x) (hy : rc_count Q e o y)
    (xg : IntrinsicSum Q x g y) (fg : CountDvd Q e o F g)
    (hm : rc_count Q e o m) (hq : rc_count Q e o q) (oq : ¬ CountDvd Q e o d q)
    (mq : am_mul Q e o m q g) (dm : am_mul Q e o d m n)
    (xx : am_mul Q e o x x u) (yy : am_mul Q e o y y v) :
    ∃ Q' G, rc_count Q e o Q' ∧ (¬ CountDvd Q e o d Q') ∧ am_mul Q e o n Q' G ∧
      IntrinsicSum Q u G v := by
  have pd := abc_leg_two_prime w two
  obtain ⟨k,hk,fk⟩ := fg
  obtain ⟨l,hl,dk⟩ := cd_mul w pd.1 hk
  have dl := aq_quad w four am_one_left (am_one_right w (cd_axis w pd.1)) dk fk
  obtain ⟨h,xl⟩ := (an_group w).reversible.toProbeSum.total x l
  have hh := count_add w hx hl xl
  have oh : ¬ CountDvd Q e o d h :=
    fun dh => odd (cd_diff w pd.1 hx ⟨k,hk,dk⟩ dh (an_swap w xl))
  obtain ⟨b,_,dh⟩ := cd_mul w pd.1 hh
  have lh := az_rotate w ((ri_double w two).mp dl) (an_swap w xl) (an_swap w xg)
  have xy := az_rotate w xl lh ((ri_double w two).mp dh)
  obtain ⟨Q',hQ,qh⟩ := cd_mul w hq hh
  have oQ : ¬ CountDvd Q e o d Q' :=
    fun hit => (count_euclid w pd hq hh qh hit).elim oq oh
  obtain ⟨G,_,nQ⟩ := cd_mul w (count_mul w pd.1 hm dm) hQ
  have gb := aq_quad w (aq_comm w dm (cd_axis w hm)) qh mq dh nQ
  exact ⟨Q',G,hQ,oQ,nQ,abc_square_difference w hx hy xg xy xx yy gb⟩

/-- A gap r times an odd count lifts at degree p, a power of two,
    to a gap p r times an odd count. The initial r carries four. -/
theorem abc_fan_lift (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (four : am_mul Q e o d d F)
    (hr : rc_count Q e o r) (fr : CountDvd Q e o F r)
    (hc : rc_count Q e o c) (odd : ¬ CountDvd Q e o d c)
    (hs : rc_count Q e o s) (os : ¬ CountDvd Q e o d s)
    (rs : am_mul Q e o r s a) (ca : IntrinsicSum Q c a z)
    (dt : rpow_at Q e o d t p) (pr : am_mul Q e o p r m)
    (cp : rpow_at Q e o c p u) (zp : rpow_at Q e o z p v) :
    ∃ q g, rc_count Q e o q ∧ (¬ CountDvd Q e o d q) ∧ am_mul Q e o m q g ∧
      IntrinsicSum Q u g v := by
  have pd := abc_leg_two_prime w two
  have hz := count_add w hc (count_mul w hr hs rs) ca
  refine rpow_induct dt (fun _ i => ∀ b x y, am_mul Q e o i r b →
    rpow_at Q e o c i x → rpow_at Q e o z i y →
    ∃ q g, rc_count Q e o q ∧ (¬ CountDvd Q e o d q) ∧ am_mul Q e o b q g ∧
      IntrinsicSum Q x g y) ?_ ?_ m u v pr cp zp
  · intro _ i _ ie b x y ir cx zy
    have br := am_congr w ir am_one_left ie am_refl
    have xc := rpow_congr w cx (rpow_one w (cd_axis w hc)) am_refl ie
    have yz := rpow_congr w zy (rpow_one w (cd_axis w hz)) am_refl ie
    exact ⟨s,a,hs,os,am_move w rs (am_rev br) am_refl am_refl,
      (ag_rows w xc am_refl yz).mpr ca⟩
  intro _ _ i j power prev _ di n U V jr cU zV
  have hi := abc_power_count w pd.1 power
  obtain ⟨b,hb,ir⟩ := cd_mul w hi hr
  obtain ⟨x,_,cx,_⟩ := rpow_total w (cd_axis w hc) hi
  obtain ⟨y,_,zy,_⟩ := rpow_total w (cd_axis w hz) hi
  obtain ⟨q,g,hq,oq,bq,xg⟩ := prev b x y ir cx zy
  have rb : CountDvd Q e o r b := ⟨i,hi,aq_comm w ir (cd_axis w hr)⟩
  have fg := cd_trans w (cd_trans w fr rb) (show CountDvd Q e o b g from ⟨q,hq,bq⟩)
  have ox : ¬ CountDvd Q e o d x := fun dx => odd (abc_prime_of_power w pd hc cx dx)
  have db := aq_quad w di am_one_left (am_one_right w (cd_axis w pd.1)) ir jr
  have ii := (ri_double w two).mp di
  exact abc_fan_lift_step w two four (abc_power_count w hc cx) ox (abc_power_count w hz zy)
    xg fg hb hq oq bq db ((rpow_add_iff w cx cx ii).mp cU) ((rpow_add_iff w zy zy ii).mp zV)

#print axioms abc_fan_lift_step
#print axioms abc_fan_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
