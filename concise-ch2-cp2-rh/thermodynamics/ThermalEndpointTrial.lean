import ThermalPrecision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Test a proposed common displacement x and scale a against
    two measured contributions l and u. Keep the output y free. -/
def EndpointTrial (Q : X → X → Prop) (e o T S l u x a y : X) : Prop :=
  ∃ i j p q, am_mul Q e o T x i ∧ am_mul Q e o S x j ∧
    am_mul Q e o a l p ∧ am_mul Q e o a u q ∧
    IntrinsicSum Q i p y ∧ IntrinsicSum Q j q y

/-- Before measuring the common output there is exactly the freedom
    to scale both the displacement and the result by the same factor. -/
theorem thermal_trial_family (w : rw_marked Q e o f M D P)
    (sh : IntrinsicSum Q S h T) (nh : ¬ SameRow Q h o)
    (td : am_mul Q e o T d i) (sd : am_mul Q e o S d j)
    (il : IntrinsicSum Q i l g) (ju : IntrinsicSum Q j u g) :
    EndpointTrial Q e o T S l u x a y ↔ am_mul Q e o a d x ∧ am_mul Q e o a g y := by
  constructor
  · rintro ⟨m,n,p,q,tx,sx,al,au,mp,nq⟩
    have ah := az_diff_axis w (ad_axis w sd) (ad_axis w td) sh
    obtain ⟨b,hd,_⟩ := am_total w ah d
    obtain ⟨c,hx,_⟩ := am_total w ah x
    have lb := az_difference w il ju (ad_right w (an_group w) sh sd hd td)
    have pc := az_difference w mp nq (ad_right w (an_group w) sh sx hx tx)
    obtain ⟨z,az,_⟩ := am_total w (ad_axis w al) d
    obtain ⟨v,hz,_⟩ := am_total w ah z
    have pv := ag_distrib w lb al (raq_cross w hd az hz) au
    have zx := (am_cancel w nh hz hx).mpr ((an_group w).cancel pv pc am_refl)
    have ax := am_move w az am_refl am_refl zx
    obtain ⟨t,ag,_⟩ := am_total w (ad_axis w al) g
    have mt := ag_distrib w il (raq_cross w td ax tx) al ag
    exact ⟨ax,am_move w ag am_refl am_refl ((an_group w).single mt mp)⟩
  rintro ⟨ax,ag⟩
  obtain ⟨m,tx,_⟩ := am_total w (ad_axis w td) x
  obtain ⟨n,sx,_⟩ := am_total w (ad_axis w sd) x
  obtain ⟨p,al,_⟩ := am_total w (ad_axis w ax) l
  obtain ⟨q,au,_⟩ := am_total w (ad_axis w ax) u
  exact ⟨m,n,p,q,tx,sx,al,au,ag_distrib w il (raq_cross w td ax tx) al ag,
    ag_distrib w ju (raq_cross w sd ax sx) au ag⟩

/-- One nonzero measured change fixes the scale and the
    displacement simultaneously. No sign is imposed on a trial. -/
theorem thermal_trial_fixed (w : rw_marked Q e o f M D P)
    (sh : IntrinsicSum Q S h T) (nh : ¬ SameRow Q h o) (pg : ro_positive Q e o g)
    (td : am_mul Q e o T d i) (sd : am_mul Q e o S d j)
    (il : IntrinsicSum Q i l g) (ju : IntrinsicSum Q j u g) :
    EndpointTrial Q e o T S l u x a g ↔ SameRow Q x d ∧ SameRow Q a e := by
  have family := thermal_trial_family (x:=x) (a:=a) (y:=g) w sh nh td sd il ju
  constructor
  · intro trial
    obtain ⟨ax,ag⟩ := family.mp trial
    have rg := am_star_axis w (ro_self w pg.1)
    have ae := (am_cancel w pg.2 (aq_comm w ag rg) (am_one_right w rg)).mpr am_refl
    exact ⟨am_congr w ax am_one_left ae am_refl,ae⟩
  rintro ⟨xd,ae⟩
  exact family.mpr ⟨am_move w am_one_left (am_rev ae) am_refl (am_rev xd),
    am_move w am_one_left (am_rev ae) am_refl am_refl⟩

#print axioms EndpointTrial
#print axioms thermal_trial_family
#print axioms thermal_trial_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
