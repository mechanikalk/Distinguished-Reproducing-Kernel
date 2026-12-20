import ThermalRadialOrder
import ThermalMeanSpan
import RHBandGrid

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

/-- Squared magnitude of the projection of a point on the shell
    onto the recovered unit. No bound or count occurs in this test. -/
def ShellProjection (Q : X → X → Prop) (e o m a : X) : Prop :=
  ∃ x u, ap_value Q e o x x m ∧ ap_value Q e o x e u ∧ ap_value Q e o u u a

/-- Every value permitted by the Gram comparison is attained. -/
theorem thermal_projection_iff (w : rw_marked Q e o f M D P) :
    ShellProjection Q e o m a ↔ ro_real_square Q e o a ∧ RadialLe Q e o a m := by
  constructor
  · rintro ⟨x,u,xx,xu,uu⟩
    obtain ⟨v,_,us,vs,_⟩ := am_star_total w xu.1
    obtain ⟨_,uv,_⟩ := am_total w xu.1 v
    have ua := am_move w uv am_refl am_refl (ap_unique w (hs_pair_product w vs uv) uu)
    exact ⟨ro_diag w uu,(rm_cauchy w xx (ap_scalar w am_unit) xu (ap_swap w xu us)
      (am_one_right w xx.1) ua).1⟩
  rintro ⟨⟨u,us,uu⟩,b,⟨v,vs,vv⟩,ab⟩
  obtain ⟨p,vf,_⟩ := am_total w (ad_axis w vv) f
  obtain ⟨x,up⟩ := (an_group w).reversible.toProbeSum.total u p
  exact ⟨x,u,ap_formula w up vf up vf us vs uu vv ab,
    (ap_coordinates w up vf (ad_axis w uu)).1,hs_pair_product w us uu⟩

/-- For counts, the observed interval through m is precisely the
    half-open range below its measured form diagonal h. -/
theorem thermal_projection_count (w : rw_marked Q e o f M D P)
    (cm : rc_count Q e o m) (ca : rc_count Q e o a) (em : IntrinsicSum Q e m h) :
    (ShellProjection Q e o m a ↔ ro_less Q e o a h) ∧
    (ro_less Q e o a h ↔ Within Q e o a m) := by
  have ch := rc_succ cm (an_swap w em)
  have gap : ro_less Q e o a h → Within Q e o a m := by
    intro ah
    obtain ⟨t,ct,nt,at'⟩ := (roc_gap w ca ch).mp ah
    obtain ⟨b,cb,be⟩ := (rc_cases ct).resolve_left nt
    obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
    have ce := (rc_add_step w be ab).mp at'
    exact ⟨b,cb,(ag_rows w am_refl am_refl ((an_group w).cancel (an_swap w ce) em am_refl)).mp ab⟩
  have lt : ShellProjection Q e o m a → ro_less Q e o a h := fun obs =>
    thermal_le_lt w ((thermal_projection_iff w).mp obs).2 (roc_next w (an_swap w em))
  have make : Within Q e o a m → ShellProjection Q e o m a := by
    rintro ⟨b,cb,ab⟩
    exact (thermal_projection_iff w).mpr ⟨roc_nonnegative w ca,b,roc_nonnegative w cb,ab⟩
  exact ⟨⟨lt,fun ok => make (gap ok)⟩,gap,fun ab => lt (make ab)⟩

#print axioms ShellProjection
#print axioms thermal_projection_iff
#print axioms thermal_projection_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
