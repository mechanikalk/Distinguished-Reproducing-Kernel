import RHOrthogonal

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

variable {K L : X → X → X → Prop} {g h : X}
variable {A B C E F G H I J S T U V W Y Z : X}

/-- The compact polar hyperplane contains a nonnull point, including when
    projection of the given vector vanishes. Use a unit coordinate in
    one of the two slots and solve for the other. -/
theorem compact_incident_point (w : rw_marked Q e o f M D P) (rb : Aligned Q e b) (y : X) :
    ∃ a x, hs_pair Q e o true a x b y o ∧ ¬ hs_pair Q e o true a x a x o := by
  have g := an_group w
  obtain ⟨i,ri,bi,_⟩ := am_star_total w rb
  rcases ro_cases w i with io|ni
  · have bo := am_star_move w bi am_refl io
    exact ⟨e,o,⟨o,o,o,o,bo,am_one_left,ap_zero w y,am_refl,
      (g.reversible.toProbeSum.zero g.origin o).1⟩,
      fun h => am_one_live w ((hs_anisotropic w).mp h).1⟩
  obtain ⟨r,ey,_⟩ := ap_total w e y
  obtain ⟨s,rs⟩ := g.reversible.onto r o
  obtain ⟨a,ai⟩ := ap_divide w ri (az_diff_axis w ey.1 (am_null w) rs) ni
  exact ⟨a,e,⟨i,s,r,r,bi,ai,ey,am_refl,an_swap w rs⟩,
    fun h => am_one_live w ((hs_anisotropic w).mp h).2⟩

#print axioms compact_incident_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
