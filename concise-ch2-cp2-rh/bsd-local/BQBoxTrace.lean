import BQCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d p t : X}

/-- When the affine count lies strictly between zero and twice
    the side length, the signed trace fits in the preceding box. -/
theorem bq_box_trace (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (be : IntrinsicSum Q b e p)
    (pp : IntrinsicSum Q p p d) (ad : Smaller Q e o a d)
    (at' : IntrinsicSum Q a t p) : Box Q e o t b := by
  have grp := an_group w
  have bound : ∀ x, Smaller Q e o x p → Within Q e o x b := by
    rintro x ⟨v,hv,nv,xv⟩
    obtain ⟨u,hu,uv⟩ := (rc_cases hv).resolve_left nv
    obtain ⟨_,xu⟩ := grp.reversible.toProbeSum.total x u
    have eq := rc_injective w (defect_assoc w xu uv xv) be am_refl
    exact ⟨u,hu,(ag_rows w am_refl am_refl eq).mp xu⟩
  obtain ⟨r,hr,ar|pr⟩ := rc_distance w ha (rc_succ hb be)
  · exact ⟨r,hr,bound r ⟨a,ha,na,an_swap w ar⟩,.inl (grp.cancel at' ar am_refl)⟩
  obtain ⟨v,hv,nv,av⟩ := ad
  have rv := an_swap w (az_difference w av pp pr)
  have rt := an_swap w (az_difference w at' (grp.reversible.toProbeSum.zero (ra_origin w) p).2 pr)
  exact ⟨r,hr,bound r ⟨v,hv,nv,rv⟩,.inr rt⟩

#print axioms bq_box_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
