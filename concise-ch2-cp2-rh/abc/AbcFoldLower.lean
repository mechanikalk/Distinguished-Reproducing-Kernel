import AbcFoldTrial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c r k j : X}

/-- If c ≤ r the extra factor of r already suffices. Otherwise,
    for k + i = j, replace the factor r^i by c^i in the bound at j
    and cancel the common positive factor c^i. -/
theorem abc_fold_lower (w : rw_marked Q e o f M D P) {H : X}
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hH : rc_count Q e o H) (nH : ¬ SameRow Q H o)
    (kj : Within Q e o k j) (bound : AbcEstimate Q e o c r j H) :
    AbcEstimate Q e o c r k H := by
  rintro x y z ⟨ck,⟨l,kl,rl⟩,Hy⟩
  have hx := abc_power_count w hc ck
  have hy := abc_power_count w hr rl
  have hz := count_mul w hH hy Hy
  rcases abc_order w hc hr with cr|⟨a,ha,_,ra⟩
  · have xy := abc_power_step w hc hr nc cr (rpow_count ck) kl ck rl
    exact within_trans w xy (divisor_within w hy (aq_live w Hy nH (abc_power_live w hr nr rl))
      ⟨H,hH,aq_comm w Hy (cd_axis w hy)⟩)
  obtain ⟨i,hi,ki⟩ := kj
  obtain ⟨L,jL⟩ := (an_group w).reversible.toProbeSum.total j e
  have il := az_rotate w (an_swap w ki) kl jL
  obtain ⟨C,ci,hC,nC,_⟩ := abc_power w hc nc hi
  obtain ⟨R,ri,hR,_⟩ := abc_power w hr nr hi
  obtain ⟨U,_,Cx⟩ := cd_mul w hC hx
  obtain ⟨V,_,Ry⟩ := cd_mul w hR hy
  obtain ⟨W,_,Rz⟩ := cd_mul w hR hz
  obtain ⟨T,_,Cz⟩ := cd_mul w hC hz
  have HV := aq_comm w (am_compose w Ry (aq_comm w Hy (cd_axis w hy)) Rz) (cd_axis w hH)
  have UW := bound U V W ⟨rpow_add w ci ck (an_swap w ki) Cx,⟨L,jL,rpow_add w ri rl il Ry⟩,HV⟩
  have RC := abc_power_mono w hr hc ⟨a,ha,ra⟩ ri ci
  have WT := abc_mul_mono w hR hz RC (abc_within_self w z) Rz Cz
  exact (abc_order w hx hz).resolve_right fun zx =>
    read_no_back w ((abc_dilate w hz hx hC nC Cz Cx).mp zx) (within_trans w UW WT)

#print axioms abc_fold_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
