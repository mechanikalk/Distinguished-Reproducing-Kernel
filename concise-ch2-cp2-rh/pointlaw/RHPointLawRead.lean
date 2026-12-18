import RHPointLawPaths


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
/-- Recover a reading at k. The reported row a is not required
    to be the image of k. A positive test concerns x itself. -/
theorem pointlaw_read (h : ∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a)
    (kt : Q k t) (x : X) :
    ∃ a u, (∀ i, Contact.A Q i k → Contact.A Q i a) ∧
    (Origin Q a ∨ ∃ H G i, Contact.Paired Q H G ∧ H k i ∧ Q i x) ∧
    (∀ H G, Contact.Paired Q H G → ∀ y i j, Contact.A Q k y →
      H y i → G x j → Contact.Match Q i j y a) ∧
    ∀ v, Contact.Match Q u k k v → Contact.Match Q v u k a := by
  obtain ⟨_,_,z,a,u,_,_,l,r,_,along,e,p,q,ret,hit,all,back⟩ := (h k k t x).mp kt
  have kz := pointlaw_row h (recenter_join (recenter_rev (pointlaw_link l)) (pointlaw_link r))
  have sym := pointlaw_symmetry h
  have cover := pointlaw_cover ret
  have push (i : X) (ik : Contact.A Q i k) :=
    frame_direction.mpr (am_along (frame_direction.mp ik) kz)
  refine ⟨a,u,fun i ik => along i (push i ik),?_,?_,?_⟩
  · rcases hit with blank|⟨i,zi,ix⟩
    · exact .inl blank
    have pair := incidence_return.mp ret
    obtain ⟨j,kj⟩ := pair.1.1 k
    exact .inr ⟨_,_,j,pair,kj,(contactlaw_image pair kz kj zi x).mpr ix⟩
  · intro H G pair y i j ky yi xj
    obtain ⟨b,c,rev,f,g⟩ := pointlaw_paths sym cover pair
    exact (pointlaw_match sym cover).mp (all b c rev y i j
      (local_incidence (push y (local_incidence ky))) (f y i yi) (g x j xj))
  intro v m
  have uz : Contact.Match Q u z u k := raw_transpose sym (contactlaw_first (am_rev kz))
  have nz := raw_chain uz (raw_chain m (contactlaw_first kz))
  exact raw_chain ((pointlaw_match sym cover).mp
    (back v ((pointlaw_match sym cover).mpr nz))) (contactlaw_first (am_rev kz))

#print axioms pointlaw_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
