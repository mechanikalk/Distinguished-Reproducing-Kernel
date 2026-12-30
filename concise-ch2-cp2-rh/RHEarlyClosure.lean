import RHEarlyJoint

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
variable {H G A B U V R S N T : X → X → Prop}


/-- A constructed example provides all witnesses. Both adjoint
    identities and the recovered comparisons are recorded together. -/
theorem early_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      DistinctAxis Q e ∧ rax_solution Q e K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧ DirectionTests Q e ∧
        WholeReading Q e ∧ (∀ x y, Q x y ↔ RawRead Q e x y e) ∧
        (∃ x y, ¬ Contact.Match Q x y y x) ∧ (∃ x H G, ¬ SameRow Q e x ∧ sc_pair Q H G ∧ H e x ∧ H x e) ∧
        ∃ o H R i n b, Origin Q o ∧ Contact.Paired Q H H ∧ hs_perp_motion Q R ∧
      H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n ∧
      am_star Q e o i b ∧ am_star Q e o n n ∧
      (∀ x y z, H x y → H y z → IntrinsicSum Q x z o) ∧
      (∀ x y u v a c, H x u → H y v → RawRead Q e u y a → RawRead Q e x v c →
        IntrinsicSum Q a c o) ∧
      (∀ x y u v r s, H x u → H u r → H y v → H v s → ∀ a,
        RawRead Q e r y a ↔ RawRead Q e x s a) ∧
      (∀ x y u v, H x u → H y v → Contact.Match Q u v x y ∧
        (∀ z t, H z t → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v t)) ∧
        (∀ a, am_mul Q e o a x y → am_mul Q e o a u v)) ∧
      (∀ x y u v, R x u → R y v → Contact.Match Q u v y x) ∧
      (∀ d, R e d → ¬ SameRow Q i d) ∧
      ∀ x y z u v l k, H x y → H y z → R x u → R u v → R y l → H u k →
        SameRow Q z v ∧ IntrinsicSum Q x z o ∧ IntrinsicSum Q x v o ∧ IntrinsicSum Q l k o) := by
  obtain ⟨X,Q,e,K,L,h,pin,s,old⟩ := raw_model
  obtain ⟨datum,whole,unit,_⟩ := hs_member_read old
  obtain ⟨common,turn⟩ := early_solution.mp ⟨h.2.1,K,L,s⟩
  obtain ⟨sep,move⟩ := early_orbit h.2.1 turn
  exact ⟨X,Q,e,K,L,pin,s,(hs_member_rule s _).mp
    ⟨datum,h,whole,unit,sep,move,early_joint common turn⟩⟩

#print axioms early_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
