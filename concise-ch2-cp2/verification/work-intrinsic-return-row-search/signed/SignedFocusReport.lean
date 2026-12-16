import SignedFocusReturn
import SignedAltReport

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

/-- No second ray, perpendicular placement, coverage or transitive
    action is part of this test. -/
theorem hs_focus_joint :
    ((∀ x y, Q x y → Q y x) ∧ (∃ x y, Aligned Q x y ∧ Q x y) ∧
      (∃ e, hs_rectangle Q e ∧
        ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
      (∃ G o w z, Origin Q o ∧ hs_col_action Q G ∧ G o w ∧ ¬ Aligned Q w z)) ↔
      ∃ i K L, rax_solution Q i K L := by
  constructor
  · rintro ⟨sym,axial,⟨e,joint,turn⟩,G,o,w,z,zero,g,ow,off⟩
    exact hs_focus_forward sym zero axial turn joint ⟨G,w,z,g,ow,off⟩
  intro solution
  obtain ⟨⟨e,o,f,R,s⟩,move,_⟩ := hs_alt_joint.mpr solution
  obtain ⟨i,K,L,h⟩ := solution
  have ne := (hs_shift_marks s).1
  obtain ⟨a,ea,hit⟩ := hs_col_axis s ne
  obtain ⟨G,w,z,g,ow,off⟩ := move o
  exact ⟨s.1,⟨e,a,ea,hit⟩,⟨e,(hs_rectangle_all h).2 e ne,s.2.2.2.2.2.2.1⟩,
    G,o,w,z,s.2.1,g,ow,fun wz => off ((hs_col_pivot s.2.1).mpr wz)⟩

/-- Recover the missing reference, its coverage, and all live
    placements, and keep them in the two returned tables. -/
theorem hs_focus_fold (s : hs_focus Q e o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (joint : hs_rectangle Q e) :
    ∃ i a b K L, ∀ T, pure_chain K L
      (hs_geometry Q i a b K L ∧ hs_focus Q e o ∧ hs_rectangle Q e ∧
       (∃ f R, hs_local_plane Q e o f R) ∧
       (∀ x, ∃ G, hs_col_action Q G ∧ G o x) ∧
       (∀ x, ¬ Origin Q x → ∃ y, Aligned Q x y ∧ Q x y) ∧
       (∀ k, ¬ Origin Q k → hs_rectangle Q k)) T → T := by
  obtain ⟨i,K,L,h⟩ := hs_focus_forward s.1 s.2.1 axial s.2.2.2.1 joint s.2.2.2.2
  obtain ⟨a,b,geo⟩ := hs_report h
  refine ⟨i,a,b,K,L,rax_register _ ?_ X Q i K L h⟩
  exact ⟨geo,s,joint,hs_focus_plane s axial,hs_focus_hom s,
    fun _ nx => hs_focus_axial s axial nx,(hs_rectangle_all h).2⟩

#print axioms hs_focus_joint
#print axioms hs_focus_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
