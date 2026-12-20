import ThermalCurveOrder
import ThermalCountShift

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

/-- A comparison of a shell and the shell one unit further out.
    The same two displacements work for all representatives. Neither
    radius has to be a count here. -/
theorem thermal_shell_step_counts (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (row : ShellRow Q e o K L x h p d c j) (next : ShellRow Q e o K L y H q E C J)
    (first : StepLoss Q e o d c Y B A F) (last : StepLoss Q e o E C Y B G N)
    (he : IntrinsicSum Q h e H) :
    (∃ z, IntrinsicSum Q h a z ∧ IntrinsicSum Q F z N) ∧
    (∃ W, ro_positive Q e o W ∧ ShellWeight Q e o K L Y B h d j H W ∧ IntrinsicSum Q A W G) ∧
    (∀ W, ShellWeight Q e o K L Y B h d j H W ↔ IntrinsicSum Q W b c) ∧
    ∃ v t, am_mul Q e o s c v ∧ IntrinsicSum Q h v t ∧ IntrinsicSum Q j t J ∧
      (∀ X' Y' U' Z', ro_real_square Q e o X' → am_mul Q e o X' X' Y' →
        am_mul Q e o s Y' U' → IntrinsicSum Q X' U' Z' → IntrinsicSum Q j Z' J →
        SameRow Q X' h ∧ SameRow Q Y' c) := by
  have ps := ro_rise w (ro_rise w (ro_unit w).1 (ro_unit w) two).1 (ro_unit w) three
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w kc lp row
  obtain ⟨_,HH,HC,CJ⟩ := thermal_coefficients w kc lp next
  obtain ⟨l,v,t,hH,cl,sc,hv,jt⟩ := thermal_curve_step w two three hh hc cj HH HC CJ he
  obtain ⟨_,_,rf,ep,sa,fg⟩ := thermal_raw_equations w three eu sy rb cj first
  obtain ⟨_,_,rn,eq,sA,nk⟩ := thermal_raw_equations w three eu sy rb CJ last
  obtain ⟨z,ha⟩ := (an_group w).reversible.toProbeSum.total h a
  have fx := thermal_side_shift w two ra he hH cl rf ep rn eq ha
  obtain ⟨⟨W,pw,measure,same⟩,read⟩ := thermal_weight_iff w kc lp two three eu sy rb
    row next first last (roc_next w he)
  have al := (read W).mp measure
  have wb := thermal_report_shift w ps sb ha fx sa fg sA nk sc hv jt al
  refine ⟨⟨z,ha,fx⟩,⟨W,pw,measure,al⟩,?_,v,t,sc,hv,jt,?_⟩
  · intro W'
    exact (same W').trans ⟨fun ww => (ag_rows w ww am_refl am_refl).mpr wb,
      fun right => (an_group w).cancel (an_swap w right) (an_swap w wb) am_refl⟩
  intro X' Y' U' Z' nx xx y' xu jz
  exact thermal_curve_only w ps (compact_positive w row.1).1 hh sc hv nx xx y' xu
    ((an_group w).cancel jz jt am_refl)

/-- Conversely the side and the pair count determine the next
    squared radius by the curvature comparison alone. -/
theorem thermal_curve_unit (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hh : am_mul Q e o h h c) (hc : am_mul Q e o h c d) (cj : IntrinsicSum Q c j d)
    (ph : ro_positive Q e o h) (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (sc : am_mul Q e o s c v) (hv : IntrinsicSum Q h v t)
    (zz : ap_value Q e o z z n) (other : ShellRow Q e o K L z k q E C J) :
    IntrinsicSum Q j t J ↔ SameRow Q n h := by
  obtain ⟨H,he⟩ := (an_group w).reversible.toProbeSum.total h e
  obtain ⟨_,_,d',c',j',_,next⟩ := thermal_curve_at w kc lp ph.1 (an_swap w he)
  obtain ⟨_,HH,Hc,plus⟩ := thermal_coefficients w kc lp next
  obtain ⟨_,kk,kC,CJ⟩ := thermal_coefficients w kc lp other
  obtain ⟨_,_,_,_,_,sc',hv',jt'⟩ := thermal_curve_step w two three hh hc cj HH Hc plus he
  have vt := (an_group w).single ((ag_rows w am_refl (am_congr w sc sc' am_refl am_refl) am_refl).mp hv) hv'
  have jt := (ag_rows w am_refl vt am_refl).mpr jt'
  have en := (shell_equations (m:=o) w zz).1.mp other.1
  have same := thermal_curve_same w (ro_diag w zz) ph.1 en (an_swap w he) kk HH
    (thermal_curve_radius w en kC CJ) (thermal_curve_radius w (an_swap w he) Hc plus)
  exact Iff.trans ⟨fun jJ => (an_group w).single jJ jt,
    fun eq => (ag_rows w am_refl am_refl eq).mpr jt⟩ same

#print axioms thermal_shell_step_counts
#print axioms thermal_curve_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
