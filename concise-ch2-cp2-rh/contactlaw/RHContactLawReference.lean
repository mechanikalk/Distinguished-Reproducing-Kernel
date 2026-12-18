import RHContactLawReturn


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

/-- The images of two equal rows agree on every column by
    surjectivity of the second component. -/
theorem contactlaw_image (p : Contact.Paired Q H G) (kz : Contact.Row Q k z)
    (ki : H k i) (zj : H z j) : Contact.Row Q i j := by
  intro t
  obtain ⟨b,bt⟩ := p.2.1.2.1 t
  exact (p.2.2 ki bt).symm.trans ((kz b).trans (p.2.2 zj bt))

theorem contactlaw_first (kz : Contact.Row Q k z) : Contact.Match Q k a z a :=
  fun _ _ p _ _ ki zj => contactlaw_image p kz ki zj a

/-- Recover the comparison at k itself. The returned names can
    vary even when they represent exactly the same row. -/
theorem contactlaw_project (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      PairLink Q r k d o ∧ PairLink Q d o r z ∧ Q t z ∧
      (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H z a) ∧
      (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q z y →
        H y i → G x j → Contact.Match Q i j y a) ∧
      ∀ v, Contact.Match Q u z z v → Contact.Match Q v u z a)
    (kt : Q k t) (x : X) :
    ∃ a u, (Origin Q a ∨ ∃ H G, Contact.Paired Q H G ∧ H k a) ∧
    (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q k y →
      H y i → G x j → Contact.Match Q i j y a) ∧
    ∀ v, Contact.Match Q u k k v → Contact.Match Q v u k a := by
  obtain ⟨_,_,z,a,u,_,left,right,_,hit,all,back⟩ := (h k k t x).mp kt
  have kz := contactlaw_row h (recenter_join left right)
  refine ⟨a,u,?_,?_,?_⟩
  · rcases hit with zero|⟨_,_,p,za⟩
    · exact .inl zero
    obtain ⟨b,kb⟩ := p.1.1 k
    exact .inr ⟨_,_,reread_names p,b,kb,contactlaw_image p kz kb za⟩
  · intro H G p y i j ky yi xj
    have yz := am_along (frame_direction.mp (local_incidence ky)) kz
    exact all H G p y i j (local_incidence (frame_direction.mpr yz)) yi xj
  intro v m
  have uz : Contact.Match Q u z u k :=
    raw_transpose (contactlaw_symmetry h) (contactlaw_first (am_rev kz))
  exact raw_chain (back v (raw_chain uz (raw_chain m (contactlaw_first kz))))
    (contactlaw_first (am_rev kz))

#print axioms contactlaw_image
#print axioms contactlaw_first
#print axioms contactlaw_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
