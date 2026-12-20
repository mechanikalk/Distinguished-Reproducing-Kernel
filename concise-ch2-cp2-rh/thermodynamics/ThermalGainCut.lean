import ThermalModeShell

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

/-- The measured quadrance is p/x. Its product with a is 2b.
    Hence the joint excess 5p and the count comparison agree
    exactly, even at equality. -/
theorem thermal_gain_exact (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r)
    (pa : ro_positive Q e o a) (px : ro_positive Q e o x)
    (atb : am_mul Q e o a T b) (bb : IntrinsicSum Q b b d)
    (rt : am_mul Q e o r T t) (xt : am_mul Q e o x t p)
    (ep : IntrinsicSum Q e p x) (kp : am_mul Q e o k p z)
    (mk : am_mul Q e o m k g) (eg : IntrinsicSum Q e g I)
    (id' : am_mul Q e o I d c) (mz : am_mul Q e o m z h) :
    (ro_less Q e o h e ↔ ro_less Q e o c a) ∧
      (SameRow Q h e ↔ SameRow Q c a) ∧ (ro_less Q e o e h ↔ ro_less Q e o a c) := by
  have ad := raq_cross w rt atb (thermal_twice w two bb)
  obtain ⟨v,it,_⟩ := am_total w (ad_axis w id') t
  have av := raq_cross w it ad id'
  obtain ⟨l,ip,_⟩ := am_total w (ad_axis w id') p
  have xv := raq_cross w it xt ip
  have ph := ad_right w (an_group w) eg am_one_left (am_compose w mk kp mz) ip
  have pe := an_swap w ep
  have xe := am_one_right w (ad_axis w xt)
  have ae := am_one_right w (ad_axis w atb)
  have hl := thermal_translate w ph pe
  have eh := thermal_translate w pe ph
  have lv := ro_dilate w px xv xe
  have ca := ro_dilate w pa av ae
  have vl := am_cancel w px.2 xv xe
  have vc := am_cancel w pa.2 av ae
  exact ⟨⟨fun lt => ca.mp (lv.mpr (hl.mp lt)),fun lt => hl.mpr (lv.mp (ca.mpr lt))⟩,
    ⟨fun he => vc.mp (vl.mpr ((an_group w).single
      ((ag_rows w am_refl he am_refl).mp ph) pe)),
     fun same => (an_group w).cancel ph pe (vl.mp (vc.mpr same))⟩,
    ⟨fun lt => (ro_dilate w pa ae av).mp ((ro_dilate w px xe xv).mpr (eh.mp lt)),
     fun lt => eh.mpr ((ro_dilate w px xe xv).mp ((ro_dilate w pa ae av).mpr lt))⟩⟩

/-- Every positive count gain and shell count have a measured
    cutoff above twice the shell count and a count beyond it. -/
theorem thermal_gain_counts (w : rw_marked Q e o f M D P)
    (ck : rc_count Q e o k) (pk : ro_positive Q e o k)
    (cm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o) :
    ∃ d g I c a, IntrinsicSum Q b b d ∧ am_mul Q e o m k g ∧
      IntrinsicSum Q e g I ∧ am_mul Q e o I d c ∧
      rc_count Q e o c ∧ ro_less Q e o d c ∧
      rc_count Q e o a ∧ ro_less Q e o c a := by
  obtain ⟨d,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  obtain ⟨g,mk,_⟩ := am_total w (am_star_axis w (rc_self w cm)) k
  obtain ⟨I,eg⟩ := (an_group w).reversible.toProbeSum.total e g
  have ci := count_add w (count_one w) (count_mul w cm ck mk) eg
  obtain ⟨c,id',_⟩ := am_total w (am_star_axis w (rc_self w ci)) d
  have cc := count_mul w ci (count_add w cb cb bb) id'
  obtain ⟨a,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have pd := ro_rise w (roc_nonnegative w cb) ⟨roc_nonnegative w cb,nb⟩ bb
  have pg := ro_times w ⟨roc_nonnegative w cm,nm⟩ pk mk
  obtain ⟨u,gd,_⟩ := am_total w (am_star_axis w (ro_self w pg.1)) d
  exact ⟨d,g,I,c,a,bb,mk,eg,id',cc,⟨u,ro_times w pg pd gd,
    ad_right w (an_group w) eg am_one_left gd id'⟩,rc_succ cc ce,roc_next w ce⟩

#print axioms thermal_gain_exact
#print axioms thermal_gain_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
