import SignedUnitDepth
import SignedFocusReport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Work on the face whose contact at the unit is positive.
    The mark used in every test must itself be the returned unit. -/
theorem hs_unit_select (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (one : Q e e) (keep : hs_unit_trial Q e)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e) (g : hs_col_action Q G) (oe : G o e) :
    ∃ K L, rax_solution Q e K L ∧ Equivalent Q (Links L) ∧
      hs_unit K e ∧ hs_unit L e ∧
      ∀ U V, rax_solution Q e U V →
        (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z) := by
  obtain ⟨z,off⟩ := hs_unit_outside zero one keep
  obtain ⟨i,A,B,h⟩ := hs_focus_forward sym zero
    ⟨e,e,rw_line.mp (.inl am_refl),one⟩ turn joint ⟨G,e,z,g,oe,off⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp h)
  have mark : rw_at Q e := (un_mark_norm w).mpr ((un_level w).mpr (.inl one))
  obtain ⟨K,L,sol⟩ := un_support.mp mark
  have side := ((hs_input_faces sol).mp sol).resolve_left
    (fun d => (hs_face_order sol).1 ((d e e).mp one))
  exact ⟨K,L,sol,side,(hs_common_unit sol).1.mpr am_refl,
    (hs_common_unit sol).2.mpr am_refl,fun _ _ => rax_same_mark sol⟩

/-- The witness of a failed old comparison can be supplied using
    the geometry of any genuine pair. No selected direction is
    needed in the test. -/
theorem hs_unit_joint :
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧ hs_unit_trial Q e ∧
      (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      hs_rectangle Q e ∧ ∃ o G, Origin Q o ∧ hs_col_action Q G ∧ G o e) ↔
    ∃ K L, rax_solution Q e K L ∧ Equivalent Q (Links L) := by
  constructor
  · rintro ⟨sym,one,keep,turn,joint,o,G,zero,g,oe⟩
    obtain ⟨K,L,sol,side,_⟩ := hs_unit_select sym zero one keep turn joint g oe
    exact ⟨K,L,sol,side⟩
  rintro ⟨K,L,sol,side⟩
  obtain ⟨_,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have one := (side e e).mpr (hs_face_order sol).2
  obtain ⟨sym,_,⟨k,rect,place⟩,H,o,u,v,zero,h,ou,off⟩ :=
    hs_focus_joint.mpr ⟨e,K,L,sol⟩
  have first : hs_focus Q k o :=
    ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single rect) al,
      place,H,u,v,h,ou,off⟩
  obtain ⟨G,g,oe⟩ := hs_focus_hom first e
  have live : ¬ Origin Q e := fun a => a e one
  obtain ⟨z,away⟩ := hs_focus_outside first live
  have joint := (hs_rectangle_all sol).2 e live
  have turn := rs_turns w (ra_origin w)
  have base : hs_focus Q e o :=
    ⟨sym,zero,fun al => hs_orbit_axes zero (hs_rectangle_single joint) al,
      fun x _ => turn x,G,e,z,g,oe,away⟩
  exact ⟨sym,one,hs_unit_trials base one,fun x _ => turn x,joint,o,G,zero,g,oe⟩

#print axioms hs_unit_select
#print axioms hs_unit_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
