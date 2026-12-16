import SignedFocusCover
import SignedAltReturn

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

/-- One axial contact is enough. Its witnesses have no prescribed
    relation to the blank, its image or the mixed placements. -/
theorem hs_focus_forward (sym : ∀ x y, Q x y → Q y x)
    (zero : Origin Q o) (axial : ∃ x y, Aligned Q x y ∧ Q x y)
    (turn : ∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a)
    (joint : hs_rectangle Q e)
    (move : ∃ G w z, hs_col_action Q G ∧ G o w ∧ ¬ Aligned Q w z) :
    ∃ i K L, rax_solution Q i K L := by
  have test := hs_rectangle_single joint
  have s : hs_focus Q e o :=
    ⟨sym,zero,fun al => hs_orbit_axes zero test al,turn,move⟩
  obtain ⟨f,R,p⟩ := hs_focus_plane s axial
  have comm : hs_pair_order Q := fun h m xa ab xc cd => hs_rectangle_order sym zero (hs_focus_off s) (hs_focus_live s) joint h m xa ab xc cd
  obtain ⟨_,_,raw⟩ := hs_alt_grid p (hs_focus_hom s) test comm
  exact hs_alt_normal raw

#print axioms hs_focus_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
