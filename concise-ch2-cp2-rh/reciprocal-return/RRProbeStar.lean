import RRProbeRatio
import RRProbeSix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- Scalar adjunction preserves row distinctions, both ring operations
    and the marked zero and one. Yet on a distinct sixth pair it gives
    the exact multiplier in the opposite order, and fails in the
    original order. Even the norm and cube agree in this example. -/
def RRProbeStar (Q : X → X → Prop) (e o : X) : Prop :=
  am_star Q e o o o ∧ am_star Q e o e e ∧
  (∀ x, Aligned Q e x → ∃ u, am_star Q e o x u ∧ am_star Q e o u x) ∧
  (∀ x u y v, am_star Q e o x u → am_star Q e o y v →
    (SameRow Q x y ↔ SameRow Q u v)) ∧
  (∀ x u y v z p, am_star Q e o x u → am_star Q e o y v →
    (IntrinsicSum Q x y z → IntrinsicSum Q u v p → am_star Q e o z p) ∧
    (am_mul Q e o x y z → am_mul Q e o u v p → am_star Q e o z p)) ∧
  ∃ s t r v, SixthPair Q e o s t ∧ ¬ SameRow Q s t ∧
    RRMultiplier Q e o s t r ∧ am_star Q e o r v ∧ ¬ SameRow Q r v ∧
    RRMultiplier Q e o t s v ∧ ¬ RRMultiplier Q e o s t v ∧
    NormAt Q e o r e ∧ NormAt Q e o v e ∧ hs_cube Q e o r e ∧ hs_cube Q e o v e

theorem rr_probe_star (w : rw_marked Q e o f M D P) : RRProbeStar Q e o := by
  refine ⟨am_star_zero,am_star_one,?_,?_,?_,?_⟩
  · intro x rx
    obtain ⟨u,_,xu,ux,_⟩ := am_star_total w rx
    exact ⟨u,xu,ux⟩
  · intro x u y v xu yv
    exact ⟨am_star_congr w xu yv,am_star_congr w (am_star_rev w xu) (am_star_rev w yv)⟩
  · intro x u y v z p xu yv
    exact ⟨ap_star_add w xu yv,ac_star_product w xu yv⟩
  obtain ⟨s,t,r,n,_,_,_,_,pair,ne,ns,_,mul,nr,cube,norm,_,en,sn,tn,_⟩ := rr_probe_six w
  have rs := ad_axis w pair.2.2
  have rt := pair.1
  have rr := ad_axis w mul
  obtain ⟨v,star,rv⟩ := norm
  have rev := am_star_rev w star
  have av := am_star_axis w rev
  have vr := aq_comm w rv av
  obtain ⟨x,vx,_⟩ := am_total w av t
  have xs := am_congr w (am_compose w vr mul vx) am_one_left am_refl am_refl
  have back := am_move w vx am_refl am_refl xs
  have diff : ¬ SameRow Q r v := by
    intro same
    obtain ⟨q,rq,qe⟩ := cube
    have eq := am_congr w rv rq am_refl (am_rev same)
    exact nr (am_congr w (am_one_right w rr) qe am_refl eq)
  have fail : ¬ RRMultiplier Q e o s t v := by
    intro alt
    have vs := (rr_multiplier w rs rt).mp alt
    exact diff ((am_cancel w ns (aq_comm w mul rs) (aq_comm w vs rs)).mpr am_refl)
  have nn : ¬ SameRow Q n o := fun h => am_one_live w ((rc_add_zero w h).mp en)
  exact ⟨s,t,r,v,pair,ne,(rr_multiplier w rs rt).mpr mul,star,diff,
    (rr_multiplier w rt rs).mpr back,fail,⟨v,star,rv⟩,⟨r,rev,vr⟩,cube,
    rr_probe_cube w rt back tn sn nn⟩

#print axioms RRProbeStar
#print axioms rr_probe_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

