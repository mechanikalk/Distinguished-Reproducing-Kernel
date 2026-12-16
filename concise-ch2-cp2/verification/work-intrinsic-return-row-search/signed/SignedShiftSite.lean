import SignedShiftPoint
import SignedRayGrid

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

/-- The two directions and their contact tests, before there is a
    motion displacing the blank row. -/
def hs_shift_site (Q : X → X → Prop) (e o f : X) (R : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧ hs_perp_motion Q R ∧ R f e ∧
  ¬ Aligned Q e f ∧
  (∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) ∧
  (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧ hs_interchange Q e

theorem hs_shift_weaken (s : hs_shift_site Q e o f R) : hs_shift_plane Q e o f R := by
  obtain ⟨sym,zero,rot,fe,off,cover,turn,test⟩ := s
  exact ⟨sym,zero,rot,fe,off,cover,turn,fun al => hs_orbit_axes zero test al⟩

theorem hs_local_site (s : hs_shift_site Q e o f R) : hs_local_plane Q e o f R :=
  hs_local_forget (hs_shift_weaken s)

theorem hs_shift_restore (s : hs_shift_plane Q e o f R) (test : hs_interchange Q e) :
    hs_shift_site Q e o f R := by
  obtain ⟨sym,zero,rot,fe,off,cover,turn,_⟩ := s
  exact ⟨sym,zero,rot,fe,off,cover,turn,test⟩

theorem hs_shift_frame (s : hs_shift_site Q e o f R)
    (move : ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y) :
    ∃ M, hs_ray_frame Q e o f R M ∧ ¬ Aligned Q e f := by
  obtain ⟨M,slide,oe⟩ := hs_shift_construct (hs_local_site s) move
  obtain ⟨sym,zero,rot,fe,off,cover,turn,test⟩ := s
  exact ⟨M,⟨sym,zero,rot,fe,slide,oe,cover,turn,test⟩,off⟩

theorem hs_shift_drop (frame : hs_ray_frame Q e o f R M) (off : ¬ Aligned Q e f) :
    hs_shift_site Q e o f R ∧
      ∃ N x y, pmx_map Q N ∧ Origin Q x ∧ N x y ∧ ¬ Origin Q y := by
  obtain ⟨sym,zero,rot,fe,slide,oe,cover,turn,test⟩ := frame
  have s : hs_shift_site Q e o f R := ⟨sym,zero,rot,fe,off,cover,turn,test⟩
  exact ⟨s,M,o,e,pmx_of slide.toParallel,zero,oe,(hs_shift_marks (hs_local_site s)).1⟩

#print axioms hs_shift_site
#print axioms hs_shift_weaken
#print axioms hs_local_site
#print axioms hs_shift_restore
#print axioms hs_shift_frame
#print axioms hs_shift_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
