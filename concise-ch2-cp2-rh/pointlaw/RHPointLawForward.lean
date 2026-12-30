import RHPointLawDetection


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}
/-- Forward implication. The route and path tests recover the full
    contact equation before any solution or arithmetic is available. -/
theorem pointlaw_extract (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a := by
  have sym := pointlaw_symmetry h
  have ret := pointlaw_reverse h
  intro r k t x
  constructor
  · intro kt
    obtain ⟨o,d,blank,left⟩ := (recenter_split.mp (unitrow_reverse_iff.mp ret).2).1 r k t kt
    obtain ⟨a,u,along,_,all,back⟩ := pointlaw_read h kt x
    exact ⟨o,d,k,a,u,blank,left,recenter_rev left,sym _ _ kt,
      pointlaw_reach h kt (along k (.inl am_refl)),all,back⟩
  rintro ⟨o,d,z,_,_,blank,left,right,tz,_⟩
  exact sym _ _ ((ret r k t).mpr ⟨o,d,z,blank,left,right,sym _ _ tz⟩)

#print axioms pointlaw_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
