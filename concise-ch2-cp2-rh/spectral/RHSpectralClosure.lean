import RHSpectralBounds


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
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- At every recovered unit the two cubic tables carry the spectral
    bounds for their underlying Gram entries on one common scalar axis. -/
theorem spectral_closure (h : (∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    ∃ o f, Origin Q o ∧ rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      hs_member (PathCompact Q e) (PathPartner Q e)
        (GramBounds Q e o f ∧
        ((∀ x y z, PathCompact Q e x y z ↔
          PacketCubic Q e o (GramEntry Q e o true) (e,x) (e,y) z) ∧
        ∀ x y z, PathPartner Q e x y z ↔ ∃ r a t,
          GramEntry Q e o false (e,x) (e,y) r ∧ IntrinsicSum Q r a o ∧
          hs_cube Q e o a t ∧ ac_recip Q e o t z)) := by
  obtain ⟨mark,all⟩ := pointlaw_closure h
  refine ⟨mark,?_⟩
  intro e ee
  have sol := (all e ee).1
  obtain ⟨o,f,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨o,f,ra_origin w,sol,(hs_member_rule sol _).mp ⟨spectral_bounds w,spectral_faces w⟩⟩

/-- An inhabited example. The universal implication above does not
    use the construction giving this witness. -/
theorem spectral_exists :
    ∃ (X : Type) (Q : X → X → Prop),
    ((∃ x y, Q x y) ∧
    ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) ∧
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    ∃ o f, Origin Q o ∧ rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧
      hs_member (PathCompact Q e) (PathPartner Q e)
        (GramBounds Q e o f ∧
        ((∀ x y z, PathCompact Q e x y z ↔
          PacketCubic Q e o (GramEntry Q e o true) (e,x) (e,y) z) ∧
        ∀ x y z, PathPartner Q e x y z ↔ ∃ r a t,
          GramEntry Q e o false (e,x) (e,y) r ∧ IntrinsicSum Q r a o ∧
          hs_cube Q e o a t ∧ ac_recip Q e o t z)) := by
  obtain ⟨X,Q,h,_⟩ := pointlaw_exists
  exact ⟨X,Q,h,spectral_closure h⟩

#print axioms spectral_closure
#print axioms spectral_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
