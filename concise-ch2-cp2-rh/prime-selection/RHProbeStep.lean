import RHProbeAreas
import RHPrimeOrder
import RHSignedMinor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

/-- On a scalar state, reading the prime and the blank in any unit
    frame is equivalent to the finite update. The frame may change
    between probes. -/
theorem probe_step_iff (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (fb : PlaneFrame Q e o e e b) (fc : PlaneFrame Q e o e e c)
    (dd : am_mul Q e o d d z) (pn : NormAt Q e o p n)
    (ru : Aligned Q e u) (rh : Aligned Q e h) :
    (PrimeProbe Q e o K L b d p u h y ∧ PrimeProbe Q e o K L c d o u h j) ↔
      NormStep Q e o z n u h y j := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have rz := am_closed w dd (ad_axis w dd)
  have rn : Aligned Q e n := by
    obtain ⟨_,pc,nn⟩ := pn
    exact am_closed w nn (am_star_axis w (am_star_rev w pc))
  obtain ⟨t,_,zn,_⟩ := ah_sum w rz rn
  obtain ⟨a,uz,_⟩ := am_total w ru z
  obtain ⟨m,un,_⟩ := am_total w ru n
  obtain ⟨r,ut,_⟩ := am_total w ru t
  obtain ⟨J,aj⟩ := (an_group w).reversible.toProbeSum.total a h
  obtain ⟨Y,my⟩ := (an_group w).reversible.toProbeSum.total m J
  have ry := defect_assoc w (ag_distrib w (an_swap w zn) un uz ut) aj my
  have left := prime_probe_value (v:=y) w k' l' fb dd pn zn ut rh ry
  have right := prime_probe_value (v:=j) w k' l' fc dd
    (show NormAt Q e o o o from ⟨o,am_star_zero,am_zero_left⟩) (zero z).2 uz rh aj
  have zu := aq_comm w uz rz
  have nu := aq_comm w un rn
  constructor
  · rintro ⟨yp,jp⟩
    have jy := am_rev (right.mp jp)
    exact ⟨a,m,zu,(ag_rows w am_refl am_refl jy).mp (an_swap w aj),
      nu,(ag_rows w am_refl jy (am_rev (left.mp yp))).mp my⟩
  rintro ⟨_,_,zu',hj,nu',ny⟩
  have eq := (an_group w).single
    ((ag_rows w am_refl (am_congr w zu' zu am_refl am_refl) am_refl).mp hj) (an_swap w aj)
  exact ⟨left.mpr ((an_group w).single
    ((ag_rows w (am_congr w nu' nu am_refl am_refl) eq am_refl).mp ny) my),right.mpr eq⟩

/-- Recognition of the old update using only comparisons on the
    basis and signed areas. The basis images are recovered internally. -/
theorem area_recognizes_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (pn : NormAt Q e o p n) (live : ¬ SameRow Q n o)
    (ru : Aligned Q e u) (rh : Aligned Q e h) :
    (∃ x k v g U H, ColumnTests Q e o K L z n x k v g ∧
      am_mul Q e o n u U ∧ am_mul Q e o n h H ∧
      Area Q e o y j v g U ∧ Area Q e o x k y j H) ↔ NormStep Q e o z n u h y j := by
  obtain ⟨b,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  have step := probe_step_iff (y:=y) (j:=j) w k' l' fr fr dd pn ru rh
  constructor
  · rintro ⟨x,k,v,g,U,H,basis,areas⟩
    exact step.mp ((probe_area_iff w k' l' fr dd pn live basis ru rh).mpr ⟨U,H,areas⟩)
  intro move
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨t,_,zn,_⟩ := ah_sum w rz (norm_pair_axis w pn).1
  have basis : ColumnTests Q e o K L z n t z e e :=
    (column_tests_iff w k' l' rz pn live zn).mpr ⟨am_refl,am_refl,am_refl,am_refl⟩
  obtain ⟨U,H,areas⟩ := (probe_area_iff w k' l' fr dd pn live basis ru rh).mp (step.mpr move)
  exact ⟨t,z,e,e,U,H,basis,areas⟩

#print axioms probe_step_iff
#print axioms area_recognizes_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
