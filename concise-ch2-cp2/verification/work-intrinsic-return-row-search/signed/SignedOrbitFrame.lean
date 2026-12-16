import SignedOrbitForce
import SignedFrameShift

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- The incident level makes the mark live. Its perpendicular
    preimage supplies the transverse direction needed for reflection. -/
theorem hs_orbit_outside (base : hs_frame_base Q e o f R N) :
    ¬ Origin Q e ∧ ¬ ∀ y, Aligned Q e y := by
  obtain ⟨sym,_,level,rot,fe,_⟩ := base
  have ne : ¬ Origin Q e := by
    rcases level with ee|⟨n,_,ne⟩
    · exact fun blank => blank e ee
    exact fun blank => blank n (sym _ _ ne)
  have nf : ¬ Origin Q f := fun blank => ne ((Bridge.origin rot.1 fe).mp blank)
  exact ⟨ne,ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))⟩

/-- On the geometric frame the two comparisons recover exactly the
    former closed class condition. No universal class occurs in the
    comparison test itself. -/
theorem hs_orbit_frame (base : hs_frame_base Q e o f R N) :
    hs_interchange Q e ↔ hs_axis_closure Q e := by
  obtain ⟨ne,off⟩ := hs_orbit_outside base
  obtain ⟨sym,zero,_,rot,fe,slide,oe,_⟩ := base
  exact ⟨hs_orbit_closure sym zero off,
    fun h => hs_orbit_of_roots (hs_closure_roots sym rot fe zero slide oe off ne h)⟩

/-- Recover the original repeated motions and path grid from the
    two forward comparison moves and the common frame. -/
theorem hs_orbit_grid (base : hs_frame_base Q e o f R N) (test : hs_interchange Q e) :
    ∃ M P, il_raw Q e o f M P :=
  hs_frame_restore ⟨base,(hs_orbit_frame base).mp test⟩

#print axioms hs_orbit_outside
#print axioms hs_orbit_frame
#print axioms hs_orbit_grid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
