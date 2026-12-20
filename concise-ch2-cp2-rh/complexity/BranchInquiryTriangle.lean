import BranchInquiryEncounter

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The three pairwise contacts cannot all exchange
    one binary reading. No row touches all three, since any two
    distinct rows already fix their common contact up to rows. -/
theorem branch_inquiry_triangle (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let triangle := fun x y z => Q x y ∧ Q x z ∧ Q y z ∧
      ¬ SameRow Q x y ∧ ¬ SameRow Q x z ∧ ¬ SameRow Q y z
    ∃ x, IntrinsicSum Q e e x ∧ (∃ y z, triangle x y z) ∧
      ∀ a b c, triangle a b c →
        (¬ ∃ u, Q a u ∧ Q b u ∧ Q c u) ∧
        ∀ B : X → Prop, ¬ ((B a ↔ ¬ B b) ∧ (B b ↔ ¬ B c) ∧ (B c ↔ ¬ B a)) := by
  intro triangle
  obtain ⟨x,two⟩ := (an_group w).reversible.toProbeSum.total e e
  refine ⟨x,two,branch_inquiry_encounter w ee x two,?_⟩
  rintro a b c ⟨ab,ac,bc,dab,dac,dbc⟩
  constructor
  · rintro ⟨u,au,bu,cu⟩
    exact dbc (am_trans (branch_unique w ee dac ab (w.1 _ _ bc) au cu)
      (branch_unique w ee dab au bu ac bc))
  rintro B ⟨p,q,r⟩
  have no : ¬ B a := fun ha => p.mp ha (q.mpr (fun hc => r.mp hc ha))
  exact no (p.mpr (fun hb => q.mp hb (r.mpr no)))

#print axioms branch_inquiry_triangle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
