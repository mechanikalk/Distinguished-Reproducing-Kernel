import ThermalLabelsFixed

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- A pattern on three positions supplied in every solution.
    The third row agrees with the unit at the unit but differs at f. -/
theorem thermal_contact_pattern (w : rw_marked Q e o f M D P) (ee : Q e e) :
    ∃ j, Q j e ∧ Q j f ∧ ¬ Q e f := by
  obtain ⟨j,ej⟩ := (an_group w).reversible.toProbeSum.total e f
  obtain ⟨je,jf⟩ := ap_coordinates w ej am_one_left am_unit
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ef := (ap_coordinates w (zero e).2 am_zero_left am_unit).2
  exact ⟨j,(ap_contact je).mpr ee,(ap_contact jf).mpr ee,
    fun hit => ra_origin w e ((ap_contact ef).mp hit)⟩

/-- Every solution contains the three-position pattern. Any comparison
    map preserving and reflecting its entries must leave the label axis.
    Even an arbitrary renaming of the points cannot avoid this. -/
theorem thermal_no_label_copy (w : rw_marked Q e o f M D P)
    {U' : X → Prop} (axis : ∀ z, U' z → Aligned Q e z)
    {Y : Type} {R : Y → Y → Prop} {i : Y} {B C : Y → Y → Y → Prop}
    (ii : R i i) (sol : rax_solution R i B C)
    (g : Y → X) (test : ∀ a b, R a b ↔ Q (g a) (g b)) : ¬ ∀ y, U' (g y) := by
  obtain ⟨_,p,_,_,_,v,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨j,ji,jp,ip⟩ := thermal_contact_pattern v ii
  have live := (test i i).mp ii
  have other := (test j i).mp ji
  have distinct : ¬ SameRow Q (g j) (g i) :=
    fun eq => ip ((test i p).mpr ((eq (g p)).mp ((test j p).mp jp)))
  intro inside
  exact distinct ((ac_level w (axis _ (inside j)) (axis _ (inside i)) live).mpr other)

#print axioms thermal_contact_pattern
#print axioms thermal_no_label_copy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
