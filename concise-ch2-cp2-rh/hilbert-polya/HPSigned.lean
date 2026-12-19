import HPAdjoint
import RHIncidenceColumns

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f g s t a b c d h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {φ ψ ρ σ : α → X}

/-- A single live point separates scalar actions, even off the axis.
    Pair both proposed outputs with that very point. -/
theorem hp_action_iff (w : rw_marked Q e o f M D P) (nx : ¬ SameRow Q x o)
    (hx : am_mul Q e o h x u) (gx : am_mul Q e o g x v) :
    SameRow Q u v ↔ SameRow Q h g := by
  refine ⟨?_,fun hg => am_congr w hx gx hg am_refl⟩
  intro uv
  obtain ⟨m,p,_⟩ := ap_total w x x
  obtain ⟨a,ha,_⟩ := am_total w (ad_axis w hx) m
  obtain ⟨b,gb,_⟩ := am_total w (ad_axis w gx) m
  have ab := ap_unique w (ap_compat w (ap_linear w p hx ha) uv am_refl am_refl)
    (ap_linear w p gx gb)
  have live := fun mo : SameRow Q m o => nx ((ah_anisotropic w p).mp mo)
  exact (am_cancel w live (aq_comm w ha p.1) (aq_comm w gb p.1)).mpr ab

/-- Both signs pass the very same graph test. Their proposed outputs
    at a live input agree precisely at the blank displacement. -/
theorem hp_signed (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F) (dd : am_mul Q e o d d z)
    (mode : HPMode Q e o K L d I F R φ ρ) (hi : Turn Q e o i) :
    ∃ c h g a, am_star Q e o d c ∧ IntrinsicSum Q d c o ∧
      am_mul Q e o i h d ∧ am_mul Q e o i g c ∧
      am_star Q e o h h ∧ am_star Q e o g g ∧ IntrinsicSum Q h g o ∧
      (SameRow Q h g ↔ SameRow Q d o) ∧
      (∀ b, am_mul Q e o i b d → SameRow Q b h) ∧
      am_mul Q e o h h a ∧ IntrinsicSum Q a z o ∧
      HPMode Q e o K L c I F R φ ρ ∧
      (∃ j, I j ∧ ¬ SameRow Q (φ j) o ∧
        ∃ u v, am_mul Q e o h (φ j) u ∧ am_mul Q e o g (φ j) v ∧
          (∀ b, PullsColumn Q e o K L h (φ j) b ↔ SameRow Q b u) ∧
          (∀ b, PullsColumn Q e o K L g (φ j) b ↔ SameRow Q b v) ∧
          (SameRow Q u v ↔ SameRow Q d o)) ∧
      (∀ x y u v t b, am_mul Q e o d x y → am_mul Q e o d u v → IntrinsicSum Q v t o →
        (ap_value Q e o y u b ↔ ap_value Q e o x t b)) ∧
      (∀ x y u v b, am_mul Q e o h x y → am_mul Q e o h u v →
        (ap_value Q e o y u b ↔ ap_value Q e o x v b)) := by
  obtain ⟨c,h,g,a,dc,sk,ih,ig,sh,sg,neg,test,un,hh,az,again,rest⟩ :=
    hp_adjoint w k' l' idx dd mode hi
  obtain ⟨j,hj,nx⟩ := mode.2.1
  obtain ⟨u,hu,_⟩ := am_total w (am_star_axis w sh) (φ j)
  obtain ⟨v,gv,_⟩ := am_total w (am_star_axis w sg) (φ j)
  have column : ∀ a b, am_star Q e o a a → am_mul Q e o a (φ j) b →
      ∀ t, PullsColumn Q e o K L a (φ j) t ↔ SameRow Q t b := by
    intro a b sa ab t
    exact (pulls_column_iff w k' l' sa).trans
      ⟨fun at' => am_congr w at' ab am_refl am_refl,
       fun tb => am_move w ab am_refl am_refl (am_rev tb)⟩
  exact ⟨c,h,g,a,dc,sk,ih,ig,sh,sg,neg,test,un,hh,az,again,
    ⟨j,hj,nx,u,v,hu,gv,column h u sh hu,column g v sg gv,
      (hp_action_iff w nx hu gv).trans test⟩,rest⟩

#print axioms hp_action_iff
#print axioms hp_signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
