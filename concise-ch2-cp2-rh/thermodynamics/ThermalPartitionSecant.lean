import ThermalJointEndpoints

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

/-- Restore the two unit contributions to both endpoint energies.
    The very same radial interval that accounts for the raw energy
    change gives both endpoint readings of the partition secant. -/
theorem thermal_partition_secant (w : rw_marked Q e o f M D P)
    (sh : IntrinsicSum Q S h T) (ph : ro_positive Q e o h)
    (bd : IntrinsicSum Q B d A)
    (re : IntrinsicSum Q r A E) (ri : IntrinsicSum Q r B I)
    (te : am_mul Q e o T E U) (si : am_mul Q e o S I V) (vj : IntrinsicSum Q V J U)
    (tq : am_mul Q e o T q p) (sv : am_mul Q e o S v t)
    (dq : IntrinsicSum Q d q x) (dv : IntrinsicSum Q d v y)
    (tx : am_mul Q e o T x J) (sy : am_mul Q e o S y J) :
    ∃ b l u, am_mul Q e o T S b ∧ am_mul Q e o b q l ∧ am_mul Q e o b v u ∧
      am_mul Q e o h V l ∧ am_mul Q e o h U u := by
  have rh := am_star_axis w (ro_self w ph.1)
  have id' := thermal_regroup w ri bd re
  obtain ⟨a,hi,_⟩ := am_total w rh I
  obtain ⟨c,he,_⟩ := am_total w rh E
  obtain ⟨_,_,td,sd,left,right⟩ := thermal_change_parts w sh id' te si vj hi he
  have ap := (an_group w).cancel left (ag_distrib w dq td tq tx) am_refl
  have ct := (an_group w).cancel right (ag_distrib w dv sd sv sy) am_refl
  have hp := am_move w hi am_refl am_refl ap
  have ht := am_move w he am_refl am_refl ct
  obtain ⟨b,ts,_⟩ := am_total w (ad_axis w te) S
  obtain ⟨l,hv,_⟩ := am_total w rh V
  obtain ⟨u,hu,_⟩ := am_total w rh U
  have bq := am_compose w (aq_comm w ts (ad_axis w si)) tq (raq_cross w hp si hv)
  have bv := am_compose w ts sv (raq_cross w ht te hu)
  exact ⟨b,l,u,ts,bq,bv,hv,hu⟩

/-- The two intervals have equal positive width. Its product with
    the two ratios is exactly the step times the energy change. -/
theorem thermal_partition_width (w : rw_marked Q e o f M D P)
    (pb : ro_positive Q e o b) (ph : ro_positive Q e o h) (pj : ro_positive Q e o J)
    (vj : IntrinsicSum Q V J U)
    (dq : IntrinsicSum Q d q x) (dv : IntrinsicSum Q d v y)
    (bq : am_mul Q e o b q l) (bv : am_mul Q e o b v u)
    (hv : am_mul Q e o h V l) (hu : am_mul Q e o h U u) :
    ∃ j z, ro_positive Q e o j ∧ IntrinsicSum Q q j v ∧ IntrinsicSum Q x j y ∧
      am_mul Q e o b j z ∧ am_mul Q e o h J z := by
  obtain ⟨j,qj⟩ := (an_group w).reversible.onto q v
  obtain ⟨z,bj,_⟩ := am_total w (ad_axis w bq) j
  obtain ⟨a,ha,_⟩ := am_total w (ad_axis w hv) J
  have az := (an_group w).cancel (ag_distrib w vj hv ha hu) (ag_distrib w qj bq bj bv) am_refl
  have hz := am_move w ha am_refl am_refl az
  have oz := (ro_pos_iff w).mp (ro_times w ph pj hz)
  have oj := (ro_dilate w pb (am_zero_right w (ad_axis w bq)) bj).mpr oz
  exact ⟨j,z,(ro_pos_iff w).mpr oj,qj,thermal_regroup w dq qj dv,bj,hz⟩

#print axioms thermal_partition_secant
#print axioms thermal_partition_width
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
