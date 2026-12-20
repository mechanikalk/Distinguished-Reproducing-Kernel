import ThermalColdCount
import ThermalBalance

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

/-- The origin is the only survivor precisely when the recovered
    counts exceed every positive scalar. Both directions use shells
    of the same compact table. -/
theorem thermal_cold_cofinal (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (two : IntrinsicSum Q e e s) :
    (∀ x, ¬ SameRow Q x o → ColdVanishes Q e o K x) ↔
    ∀ m, ro_positive Q e o m → ∃ n, rc_count Q e o n ∧ ro_less Q e o m n := by
  constructor
  · intro cold m pm
    obtain ⟨r,pr,mr,_⟩ := thermal_divide w pm (ro_unit w)
    obtain ⟨h,er⟩ := (an_group w).reversible.toProbeSum.total e r
    obtain ⟨x,hx⟩ := (shell_compact_range w).mpr ⟨r,er,pr.1⟩
    obtain ⟨a,xa,_⟩ := ap_total w x x
    have ar := (an_group w).cancel ((shell_equations (m:=o) w xa).1.mp hx) er am_refl
    have xx := ap_compat w xa am_refl am_refl ar
    have live := fun xo => pr.2 ((ah_anisotropic w xx).mpr xo)
    obtain ⟨q,v,read⟩ := radial_exists (x:=x) (sign:=true) w
      (fun hit => (compact_positive w hit).2 am_refl)
    have cell : RadialCell Q e o h q r := ⟨x,v,hx,xx,read⟩
    obtain ⟨n,b,cn,nq,eb⟩ := (thermal_cold_count w k' two read).mp (cold x live)
    obtain ⟨_,_,_,_,_,g,_,qg,ng⟩ := thermal_cell_read w cell
    obtain ⟨j,nr,_⟩ := am_total w (ad_axis w nq) r
    have bj := thermal_le_scale w (roc_nonnegative w cn) ⟨g,ng,qg⟩ nq nr
    exact ⟨n,cn,(ro_dilate w pr (am_reverse w mr) (aq_comm w nr
      (am_star_axis w (ro_self w pr.1)))).mpr (thermal_strict_weak w eb bj)⟩
  intro cover x live
  obtain ⟨r,xx,_⟩ := ap_total w x x
  obtain ⟨h,er⟩ := (an_group w).reversible.toProbeSum.total e r
  obtain ⟨q,v,read⟩ := radial_exists (x:=x) (sign:=true) w
    (fun hit => (compact_positive w hit).2 am_refl)
  have cell : RadialCell Q e o h q r :=
    ⟨x,v,(shell_equations (m:=o) w xx).1.mpr er,xx,read⟩
  obtain ⟨_,nq,_,_,hq,_⟩ := thermal_cell_read w cell
  have pq : ro_positive Q e o q :=
    ⟨nq,fun z => live ((ah_anisotropic w xx).mp ((am_zero w hq).mpr (.inr z)))⟩
  obtain ⟨m,pm,qm,_⟩ := thermal_divide w pq (ro_unit w)
  obtain ⟨n,cn,mn⟩ := cover m pm
  obtain ⟨b,qn,_⟩ := am_total w (ad_axis w qm) n
  exact (thermal_cold_count w k' two read).mpr
    ⟨n,b,cn,aq_comm w qn (am_star_axis w (rc_self w cn)),(ro_dilate w pq qm qn).mp mn⟩

#print axioms thermal_cold_cofinal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
