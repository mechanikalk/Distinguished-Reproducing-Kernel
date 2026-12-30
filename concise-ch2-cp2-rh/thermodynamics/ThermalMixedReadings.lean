import ThermalMixedReciprocals
import ThermalDifference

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

/-- Test a joint reading of two shells. The form diagonal and the
    spread have the same coefficients in this comparison. -/
def MixedReadings (Q : X → X → Prop) (e o y z h k t s : X) : Prop :=
  hs_pair Q e o true e y e y h ∧ hs_pair Q e o true e z e z k ∧
  (∃ q, hs_read Q e o true e y e o q t) ∧ (∃ q, hs_read Q e o true e z e o q s) ∧
  am_mul Q e o h t e ∧ am_mul Q e o k s e ∧ ro_less Q e o h k ∧ ro_less Q e o s t ∧
  ∀ u v, ro_positive Q e o u → ro_positive Q e o v → IntrinsicSum Q u v e →
    ∃ H U, CutMoment Q e o h k u v H ∧ CutMoment Q e o t s u v U ∧
      (∀ H' U', CutMoment Q e o h k u v H' → CutMoment Q e o t s u v U' →
        SameRow Q H' H ∧ SameRow Q U' U ∧ ¬ am_mul Q e o H' U' e) ∧
      (¬ ∃ x q, hs_pair Q e o true e x e x H ∧ hs_read Q e o true e x e o q U) ∧
      ∃ d g i j b p, IntrinsicSum Q h d k ∧ IntrinsicSum Q s g t ∧
        am_mul Q e o d v i ∧ am_mul Q e o g u j ∧ am_mul Q e o i j b ∧
        am_mul Q e o H U p ∧ IntrinsicSum Q e b p ∧ ro_positive Q e o b ∧ ro_less Q e o e p

/-- Any two actual shells at distinct radii give incompatible joint
    means for every strictly positive pair of fractions. -/
theorem thermal_mixed_readings (w : rw_marked Q e o f M D P)
    (yy : ap_value Q e o y y r) (zz : ap_value Q e o z z a)
    (ra : ro_less Q e o r a) :
    ∃ h k t s, MixedReadings Q e o y z h k t s := by
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨h,er⟩ := sum e r
  obtain ⟨k,ea⟩ := sum e a
  have hy := (shell_equations (m:=o) w yy).1.mpr er
  have kz := (shell_equations (m:=o) w zz).1.mpr ea
  obtain ⟨q,t,yt⟩ := radial_exists (x:=y) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  obtain ⟨l,s,zs⟩ := radial_exists (x:=z) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  have th := radial_inverse w hy yt
  have sk := radial_inverse w kz zs
  have ht := am_reverse w th
  have ks := am_reverse w sk
  have hk := (thermal_translate w er ea).mp ra
  have pt := inverse_positive w (compact_positive w hy) ht
  obtain ⟨j,tk,_⟩ := am_total w (ad_axis w th) k
  have st := (ro_dilate w (compact_positive w kz) ks (aq_comm w tk (ad_axis w ks))).mpr
    ((ro_dilate w pt th tk).mp hk)
  refine ⟨h,k,t,s,hy,kz,⟨q,yt⟩,⟨l,zs⟩,ht,ks,hk,st,?_⟩
  intro u v pu pv uv
  obtain ⟨H,high,only⟩ := thermal_moment_exists w (ad_axis w ht) (ad_axis w ks) u v
  obtain ⟨U,low,also⟩ := thermal_moment_exists w (ad_axis w th) (ad_axis w sk) u v
  obtain ⟨d,g,i,j,b,p,hd,sg,dv,gu,ij,hu,eb,pb,ep,bad⟩ :=
    thermal_mixed_reciprocals w ht ks hk st pu pv uv high low
  refine ⟨H,U,high,low,?_,?_,d,g,i,j,b,p,hd,sg,dv,gu,ij,hu,eb,pb,ep⟩
  · intro H' U' left right
    exact ⟨only _ left,also _ right,
      fun eq => bad (am_move w eq (only _ left) (also _ right) am_refl)⟩
  rintro ⟨x,q',hx,read⟩
  exact bad (am_reverse w (radial_inverse w hx read))

#print axioms MixedReadings
#print axioms thermal_mixed_readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
