import RHPolarConnection
import RHPolarPhaseReturn
import RHOrthogonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F G H I J N T U V W Y Z : X × X}
variable {R S : (X × X) → (X × X) → Prop}

/-- Linear coefficient of the chart equation. The image of (0,u)
    is k(1,y) + j(0,v) with j the chart factor of the base point.
    No transformation law for the connection is imposed. -/
def GaugeStep (Q : X → X → Prop) (e o : X) (R : (X × X) → (X × X) → Prop)
    (y j u v k : X) :=
  ∃ U : X × X, R (o,u) U ∧ SameRow Q U.1 k ∧
    ∃ a b, am_mul Q e o k y a ∧ am_mul Q e o j v b ∧ IntrinsicSum Q a b U.2

theorem gauge_step_total (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j) (u : X) :
    ∃ v k, GaugeStep Q e o R y j u v k := by
  obtain ⟨U,h⟩ := full (o,u) (am_null w)
  have rk := lift_image_axis w law (am_null w) h
  obtain ⟨a,ky,_⟩ := am_total w rk y
  obtain ⟨b,ab⟩ := (an_group w).reversible.onto a U.2
  obtain ⟨v,jv⟩ := divide_vector w (chart_factor_axis w lift) lift.1 b
  exact ⟨v,U.1,U,h,am_refl,a,b,ky,jv,ab⟩

theorem gauge_step_unique (w : rw_marked Q e o f M D P)
    (law : hs_preserves Q e o sign R) (full : hs_defined Q e R)
    (lift : ChartLift Q e o R x y j)
    (one : GaugeStep Q e o R y j u v k) (two : GaugeStep Q e o R y j u z l) :
    SameRow Q k l ∧ SameRow Q v z := by
  obtain ⟨A,h,ak,_,_,ky,jv,ab⟩ := one
  obtain ⟨B,g,bl,_,_,ly,jz,cd⟩ := two
  have eq := ((hs_preserving_rigid w law full).2.1 _ _ _ _ (am_null w) (am_null w) h g).mp
    ⟨am_refl,am_refl⟩
  have kl := am_trans (am_rev ak) (am_trans eq.1 bl)
  have ac := am_congr w ky ly kl am_refl
  exact ⟨kl,(am_cancel w lift.1 jv jz).mpr
    ((an_group w).cancel ((ag_rows w ac am_refl am_refl).mp ab) cd eq.2)⟩

/-- Both coordinates of the homogeneous image obey the same sum rule. -/
theorem gauge_components (w : rw_marked Q e o f M D P)
    (h : GaugeStep Q e o R y j u v k) :
    ∃ U A B, R (o,u) U ∧ hs_smul Q e o k (e,y) A ∧ hs_smul Q e o j (o,v) B ∧
      IntrinsicSum Q A.1 B.1 U.1 ∧ IntrinsicSum Q A.2 B.2 U.2 := by
  obtain ⟨U,hit,uk,a,b,ky,jv,ab⟩ := h
  have ke := am_move w (am_one_right w (ad_axis w ky)) am_refl am_refl (am_rev uk)
  exact ⟨U,(U.1,a),(o,b),hit,⟨ke,ky⟩,⟨am_zero_right w (ad_axis w jv),jv⟩,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) U.1).2,ab⟩

/-- A projective tangent splits into a scalar coefficient and a
    horizontal component. Read that coefficient using the signed probe. -/
theorem gauge_projection (w : rw_marked Q e o f M D P)
    (xx : hs_pair Q e o sign e x e x d) (pd : ro_positive Q e o d)
    (drop : hs_drop Q e o sign o u e x q a b c z) :
    PolarConnectionLog Q e o sign x u q := by
  obtain ⟨i,ui⟩ := signed_total w sign x u
  exact ⟨d,i,xx,pd,ui,(hs_div_exact w (hs_axis w xx) pd.2).mp
    (hs_drop_value w (polar_connection_probe w ui) xx pd.2 drop)⟩

#print axioms GaugeStep
#print axioms gauge_step_total
#print axioms gauge_step_unique
#print axioms gauge_components
#print axioms gauge_projection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
