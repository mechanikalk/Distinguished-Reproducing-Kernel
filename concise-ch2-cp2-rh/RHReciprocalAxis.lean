import RHDefectProjectorReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n p u v : X}

/-- When u v = p p* is live, dividing u and v* by p gives two scalars
    whose mixed product is one. Their rows coincide exactly at u* = v. -/
theorem reciprocal_axis (w : rw_marked Q e o f M D P)
    (live : ¬ SameRow Q n o) (pn : NormAt Q e o p n)
    (rv : Aligned Q e v) (uv : am_mul Q e o u v n) :
    ∃ a c, Aligned Q e a ∧ Aligned Q e c ∧ am_mul Q e o a p u ∧
      (∃ l, am_star Q e o v l ∧ am_mul Q e o c p l) ∧
      (∃ j, am_star Q e o c j ∧ am_mul Q e o a j e) ∧
      (SameRow Q a c ↔ am_star Q e o u v) := by
  have np := fun h => live ((norm_zero w pn).mpr h)
  obtain ⟨q,pq,pp⟩ := pn
  have rp := am_star_axis w pq
  obtain ⟨l,rl,vl,lv,_⟩ := am_star_total w rv
  obtain ⟨a,ap⟩ := ap_divide w rp (ad_axis w uv) np
  obtain ⟨c,cp⟩ := ap_divide w rp rl np
  have ra := ad_axis w ap
  have rc := ad_axis w cp
  obtain ⟨j,_,cj,_⟩ := am_star_total w rc
  have jq := mul_star w cp cj pq lv
  obtain ⟨t,aj,_⟩ := am_total w ra j
  have tn := aq_quad w ap jq aj pp uv
  have rn := am_closed w uv rv
  have te := (am_cancel w live (aq_comm w tn rn) (am_one_right w rn)).mpr am_refl
  refine ⟨a,c,ra,rc,ap,⟨l,vl,cp⟩,⟨j,cj,am_move w aj am_refl am_refl te⟩,?_⟩
  refine (am_cancel w np (aq_comm w ap rp) (aq_comm w cp rp)).trans ?_
  exact ⟨fun h => am_star_move w lv (am_rev h) am_refl,
    fun h => am_star_congr w (am_star_rev w h) vl am_refl⟩

#print axioms reciprocal_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
