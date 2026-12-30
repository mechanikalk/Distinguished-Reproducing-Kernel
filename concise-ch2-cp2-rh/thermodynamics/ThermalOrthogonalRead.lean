import ThermalShellProjection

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

/-- Split a shell point into its component along the unit and its
    perpendicular remainder. Record their two actual diagonals. -/
def OrthogonalRead (Q : X → X → Prop) (e o r a b : X) : Prop :=
  ∃ z u v, ap_value Q e o z z r ∧ IntrinsicSum Q u v z ∧
    ap_value Q e o z e u ∧ ap_value Q e o v e o ∧
    ap_value Q e o u u a ∧ ap_value Q e o v v b

/-- Every nonnegative split is realized. No transverse axis has to
    be specified in the observation. -/
theorem thermal_orthogonal_iff (w : rw_marked Q e o f M D P) :
    OrthogonalRead Q e o r a b ↔
      ro_real_square Q e o a ∧ ro_real_square Q e o b ∧ IntrinsicSum Q a b r := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  constructor
  · rintro ⟨z,u,v,zz,uv,zu,vo,uu,vv⟩
    have uo := ap_linear w (ap_swap w vo am_star_zero) (am_one_right w zu.1)
      (am_zero_right w zu.1)
    have vu := ap_swap w uo am_star_zero
    have na := ro_diag w uu
    have nb := ro_diag w vv
    have uz := ap_swap w (ap_add w uu vu uv (zero a).2) (ro_self w na)
    have vz := ap_swap w (ap_add w uo vv uv (zero b).1) (ro_self w nb)
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    exact ⟨na,nb,(ag_rows w am_refl am_refl (ap_unique w (ap_add w uz vz uv ab) zz)).mp ab⟩
  rintro ⟨⟨u,us,uu⟩,⟨v,vs,vv⟩,ab⟩
  obtain ⟨y,vy,_⟩ := am_total w (ad_axis w vv) f
  obtain ⟨z,uy⟩ := (an_group w).reversible.toProbeSum.total u y
  exact ⟨z,u,y,ap_formula w uy vy uy vy us vs uu vv ab,uy,
    (ap_coordinates w uy vy (ad_axis w uu)).1,
    (ap_coordinates w (zero y).1 vy (am_null w)).1,hs_pair_product w us uu,
    ap_formula w (zero y).1 vy (zero y).1 vy am_star_zero vs am_zero_left vv (zero b).1⟩

theorem thermal_orthogonal_first (w : rw_marked Q e o f M D P) :
    (∃ b, OrthogonalRead Q e o r a b) ↔ ShellProjection Q e o r a := by
  constructor
  · rintro ⟨_,z,u,_,zz,_,zu,_,uu,_⟩
    exact ⟨z,u,zz,zu,uu⟩
  intro p
  obtain ⟨na,b,nb,ab⟩ := (thermal_projection_iff w).mp p
  exact ⟨b,(thermal_orthogonal_iff w).mpr ⟨na,nb,ab⟩⟩

#print axioms OrthogonalRead
#print axioms thermal_orthogonal_iff
#print axioms thermal_orthogonal_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
