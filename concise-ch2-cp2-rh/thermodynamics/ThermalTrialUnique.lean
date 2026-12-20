import ThermalTrialRatio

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

/-- A smaller positive scalar gives a forbidden ratio. -/
theorem thermal_ratio_excludes (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x) (py : ro_positive Q e o y)
    (test : ∀ r, ro_positive Q e o r → ro_less Q e o r e →
      ∀ c, am_mul Q e o r x c → ro_less Q e o c y) : ¬ ro_less Q e o y x := by
  intro lt
  obtain ⟨r,pr,xr,_⟩ := thermal_divide w px py
  have re := (ro_dilate w px xr (am_one_right w (ad_axis w xr))).mpr lt
  have yy := test r pr re y (aq_comm w xr (am_star_axis w (ro_self w pr.1)))
  exact ro_strict w yy am_refl

/-- Positivity of the trial is itself a result. A single test at
    half the unit supplies it before the two ratio tests are used. -/
theorem thermal_ratio_identity (w : rw_marked Q e o f M D P)
    (px : ro_positive Q e o x)
    (forward : ∀ r, ro_positive Q e o r → ro_less Q e o r e →
      ∀ c, am_mul Q e o r x c → ro_less Q e o c y)
    (back : ∀ r, ro_positive Q e o r → ro_less Q e o r e →
      ∀ c, am_mul Q e o r y c → ro_less Q e o c x) : SameRow Q y x := by
  obtain ⟨t,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have pe := ro_unit w
  have pt := ro_rise w pe.1 pe ee
  obtain ⟨r,pr,tr,_⟩ := thermal_divide w pt pe
  have re : ro_less Q e o r e :=
    ⟨r,pr,ad_right w (an_group w) ee am_one_left am_one_left tr⟩
  obtain ⟨s,rs,_⟩ := am_total w (am_star_axis w (ro_self w pr.1)) x
  have py := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_times w pr px rs))
    (forward r pr re s rs))
  rcases ro_total w (ro_self w py.1) (ro_self w px.1) with eq|yx|xy
  · exact eq
  · exact False.elim (thermal_ratio_excludes w px py forward yx)
  exact False.elim (thermal_ratio_excludes w py px back xy)

/-- The same measured comparison determines both trial totals,
    even for trials without a prescribed scalar axis. -/
theorem thermal_trial_unique (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bb : IntrinsicSum Q b b n) (low : ro_less Q e o n a)
    (two : IntrinsicSum Q e e j) (three : IntrinsicSum Q j e s)
    (eu : IntrinsicSum Q e u o) (sg : am_mul Q e o s G u) (rw : am_mul Q e o j W u)
    (py : ro_positive Q e o Y) (pb : ro_positive Q e o B)
    (trial : UpperTest Q e o K L a b G W Y B)
    (other : UpperTest Q e o K L a b G W Z U) : SameRow Q Z Y ∧ SameRow Q U B := by
  have forward := fun {r : X} (pr : ro_positive Q e o r) (re : ro_less Q e o r e) =>
    thermal_trial_ratio w k' l' ca cb nb bb low two three eu sg rw trial other pr re
  have back := fun {r : X} (pr : ro_positive Q e o r) (re : ro_less Q e o r e) =>
    thermal_trial_ratio w k' l' ca cb nb bb low two three eu sg rw other trial pr re
  exact ⟨thermal_ratio_identity w py (fun _ pr re => (forward pr re).1)
    (fun _ pr re => (back pr re).1),thermal_ratio_identity w pb
    (fun _ pr re => (forward pr re).2) (fun _ pr re => (back pr re).2)⟩

#print axioms thermal_ratio_excludes
#print axioms thermal_ratio_identity
#print axioms thermal_trial_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
