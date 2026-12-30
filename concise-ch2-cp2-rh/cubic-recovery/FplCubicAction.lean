import FplCubicShear
import FplCubicNotation

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {e o f x y z a u v t : X}

/-- The shear commutes with adding any two rows, in both directions. -/
theorem cr_sum_action (w : rw_marked Q e o f M D P)
    (hx : cr_move Q e o f x u) (hy : cr_move Q e o f y v) (hz : cr_move Q e o f z t) :
    IntrinsicSum Q x y z ↔ IntrinsicSum Q u v t := by
  obtain ⟨b,xb,bx⟩ := hx
  obtain ⟨c,yc,cy⟩ := hy
  have g := an_group w
  obtain ⟨d,bc⟩ := g.reversible.toProbeSum.total b c
  obtain ⟨s,uv⟩ := g.reversible.toProbeSum.total u v
  have step : ∀ {p}, IntrinsicSum Q x y p → cr_move Q e o f p s :=
    fun xy => ⟨d,ap_add w xb yc xy bc,raq_medial w bx cy bc xy uv⟩
  constructor
  · intro xy
    exact (ag_rows w am_refl am_refl (cr_unique w (step xy) hz)).mp uv
  intro h
  obtain ⟨p,xy⟩ := g.reversible.toProbeSum.total x y
  exact (ag_rows w am_refl am_refl (cr_inj w (step xy) hz (g.single uv h))).mp xy

/-- No condition on the row x being scaled. The multiplier is the only scalar. -/
theorem cr_scale_action (w : rw_marked Q e o f M D P) (ra : Aligned Q e a)
    (hx : cr_move Q e o f x u) (hy : cr_move Q e o f y v) :
    am_mul Q e o a x y ↔ am_mul Q e o a u v := by
  obtain ⟨b,xb,bx⟩ := hx
  obtain ⟨c,ab,_⟩ := am_total w ra b
  obtain ⟨s,au,unique⟩ := am_total w ra u
  have step : ∀ {p}, am_mul Q e o a x p → cr_move Q e o f p s :=
    fun ax => ⟨c,ap_linear w xb ax ab,ag_distrib w bx ab ax au⟩
  constructor
  · intro ax
    exact am_move w au am_refl am_refl (cr_unique w (step ax) hy)
  intro av
  obtain ⟨p,ax,_⟩ := am_total w ra x
  exact am_move w ax am_refl am_refl (cr_inj w (step ax) hy (am_rev (unique v av)))

/-- Pulling the contact back does not change any sum on the original names. -/
theorem cr_sum_pull (w : rw_marked Q e o f M D P) (x y z : X) :
    IntrinsicSum Q x y z ↔ IntrinsicSum (cr_pull Q e o f) x y z := by
  have d := cr_bridge w
  obtain ⟨_,hx⟩ := d.left x
  obtain ⟨_,hy⟩ := d.left y
  obtain ⟨_,hz⟩ := d.left z
  exact (cr_sum_action w hx hy hz).trans (ir_carry_sum d hx hy hz).symm

/-- Even the domain of the first slot is unchanged. -/
theorem cr_axis_pull (w : rw_marked Q e o f M D P) (a : X) :
    Aligned Q e a ↔ Aligned (cr_pull Q e o f) e a := by
  have d := cr_bridge w
  have de := cr_fixed w am_unit
  constructor
  · intro ra
    exact (ir_aligned d de (cr_fixed w ra)).mpr ra
  intro ra
  obtain ⟨b,hb⟩ := d.left a
  have rb := (ir_aligned d de hb).mp ra
  have ba := cr_inj w (cr_fixed w rb) hb am_refl
  exact (ir_aligned (dc_rows w.1) am_refl ba).mp rb

theorem cr_mul_pull (w : rw_marked Q e o f M D P) (a x y : X) :
    am_mul Q e o a x y ↔ am_mul (cr_pull Q e o f) e o a x y := by
  have d := cr_bridge w
  obtain ⟨_,hx⟩ := d.left x
  obtain ⟨_,hy⟩ := d.left y
  have de := cr_fixed w am_unit
  have dz := cr_fixed w (am_null w)
  have equiv : Aligned Q e a → (am_mul Q e o a x y ↔ am_mul (cr_pull Q e o f) e o a x y) :=
    fun ra => (cr_scale_action w ra hx hy).trans (un_mul d de dz (cr_fixed w ra) hx hy).symm
  refine ⟨fun h => (equiv (ad_axis w h)).mp h,?_⟩
  intro h
  obtain ⟨_,hf⟩ := d.right f
  have w' := rw_across d.flip de dz hf w
  exact (equiv ((cr_axis_pull w a).mpr (ad_axis w' h))).mpr h

#print axioms cr_sum_action
#print axioms cr_scale_action
#print axioms cr_sum_pull
#print axioms cr_axis_pull
#print axioms cr_mul_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
