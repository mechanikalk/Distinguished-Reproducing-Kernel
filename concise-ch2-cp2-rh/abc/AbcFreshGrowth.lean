import AbcChainLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d g h i I u U r s S : X}

/-- As the index advances, U = 2u and U^i = u times u^i.
    The new factor Uu is at most r², so the old bound by s²
    gives a bound by (sr)² at the next index. -/
theorem abc_fresh_growth (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (dd : am_mul Q e o d d h)
    (du : rpow_at Q e o d i u) (iI : IntrinsicSum Q i e I)
    (dU : rpow_at Q e o d I U) (hu4 : am_mul Q e o h u g)
    (hr : rc_count Q e o r) (gr : Smaller Q e o g r)
    (hs : rc_count Q e o s) (sr : am_mul Q e o s r S)
    (before : ∀ x y, rpow_at Q e o u i x → am_mul Q e o s s y → Within Q e o x y) :
    ∀ x y, rpow_at Q e o U I x → am_mul Q e o S S y → Within Q e o x y := by
  intro A B UA SS
  have hd := rc_succ (count_one w) two
  have hu := abc_power_count w hd du
  have hU := abc_power_count w hd dU
  have dbl := (rpow_step w du iI).mp dU
  have UU := ad_right w (an_group w) ((ri_double w two).mp dd) dbl dbl hu4
  obtain ⟨j,hj,_,gj⟩ := gr
  have Ur : Within Q e o U r :=
    within_trans w (show Within Q e o U g from ⟨U,hU,UU⟩) ⟨j,hj,gj⟩
  have ur := within_trans w (show Within Q e o u U from ⟨u,hu,(ri_double w two).mp dbl⟩) Ur
  obtain ⟨p,hp,Uu⟩ := cd_mul w hU hu
  obtain ⟨q,hq,rr⟩ := cd_mul w hr hr
  have pq := abc_mul_mono w hU hr Ur ur Uu rr
  obtain ⟨x,_,ux,_⟩ := rpow_total w (cd_axis w hu) (rpow_count du)
  obtain ⟨z,_,uz⟩ := cd_mul w hu (abc_power_count w hu ux)
  have Uz := (rpow_product w dbl du ux).mpr uz
  have px := am_compose w Uu uz ((rpow_step w Uz iI).mp UA)
  obtain ⟨y,hy,ss⟩ := cd_mul w hs hs
  have yq := aq_quad w sr sr ss rr SS
  exact abc_mul_mono w hp hy pq (before x y ux ss) px (aq_comm w yq (cd_axis w hq))

#print axioms abc_fresh_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
