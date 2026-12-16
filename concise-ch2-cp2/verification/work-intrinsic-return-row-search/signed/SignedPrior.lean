import SignedRebuildInput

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

/-- The exact domain of nonempty reconstruction. The unit names
    must agree in the contact table, which must support the mark. -/
theorem hs_prior_usable :
    (∃ x y z, hs_rebuild K x y z) ↔
      ∃ e, hs_unit K e ∧ (∀ i, hs_unit K i → SameRow (Links K) e i) ∧
        rw_at (Links K) e := by
  constructor
  · rintro ⟨_,_,_,e,o,f,M,D,P,one,coh,w,_⟩
    exact ⟨e,one,coh,o,f,M,D,P,w⟩
  rintro ⟨e,one,coh,o,f,M,D,P,w⟩
  have sol := hs_lengths_solution w
  have sel := hs_rebuild_select sol one coh
  rcases (hs_input_faces sol).mp sol with d|d
  · obtain ⟨x,y,z,t⟩ := (hs_rebuild_fixed.mp (hs_face_of sol).1).1
    exact ⟨x,y,z,(sel.1 d x y z).mpr t⟩
  obtain ⟨x,y,z,t⟩ := (hs_rebuild_fixed.mp (hs_face_of sol).2).1
  exact ⟨x,y,z,(sel.2 d x y z).mpr t⟩

/-- Validity is checked on the output itself. The proposed source
    of this output need not be valid. -/
theorem hs_prior_range :
    hs_face K ↔ (∃ x y z, K x y z) ∧
      ∃ F : X → X → X → Prop, ∀ x y z, hs_rebuild F x y z ↔ K x y z := by
  constructor
  · intro h
    exact ⟨(hs_rebuild_fixed.mp h).1,K,hs_rebuild_kept h⟩
  rintro ⟨⟨x,y,z,hit⟩,F,eq⟩
  have valid := (hs_rebuild_valid ((eq x y z).mpr hit)).1
  obtain ⟨Q,e,L,s|s⟩ := hs_face_iff.mp valid
  · exact (hs_face_of (hs_replace_tables s (fun a b c => (eq a b c).symm)
      (fun _ _ _ => Iff.rfl))).1
  exact (hs_face_of (hs_replace_tables s (fun _ _ _ => Iff.rfl)
    (fun a b c => (eq a b c).symm))).2

/-- On valid tables every predecessor has exactly the same entries
    as its result. No earlier time or smaller record is asserted. -/
theorem hs_prior_unique :
    hs_face K ↔ ∃ F : X → X → X → Prop, hs_face F ∧
      (∀ x y z, hs_rebuild F x y z ↔ K x y z) ∧
      ∀ G : X → X → X → Prop, hs_face G →
        (∀ x y z, hs_rebuild G x y z ↔ K x y z) →
        ∀ x y z, G x y z ↔ K x y z := by
  constructor
  · intro h
    exact ⟨K,h,hs_rebuild_kept h,fun G valid eq x y z =>
      (hs_rebuild_kept valid x y z).symm.trans (eq x y z)⟩
  rintro ⟨F,h,eq,_⟩
  obtain ⟨x,y,z,hit⟩ := (hs_rebuild_fixed.mp h).1
  exact hs_prior_range.mpr ⟨⟨x,y,z,(eq x y z).mp ((hs_rebuild_kept h x y z).mpr hit)⟩,F,eq⟩

/-- A populated candidate need not yield even one reading. -/
theorem hs_prior_empty :
    ∃ K : Bool → Bool → Bool → Prop,
      (∃ x y z, K x y z) ∧ (∀ x y z, ¬ hs_rebuild K x y z) := by
  refine ⟨fun _ y _ => y = true,⟨false,true,false,rfl⟩,?_⟩
  rintro _ _ _ ⟨_,_,_,_,_,_,⟨_,h⟩,_⟩
  have bad : false = true := h false
  cases bad

#print axioms hs_prior_usable
#print axioms hs_prior_range
#print axioms hs_prior_unique
#print axioms hs_prior_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
