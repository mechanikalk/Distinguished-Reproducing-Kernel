import RHAxisReadReverse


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

/-- Read just the aligned inputs. Two equivalent names give
    equivalent images in every pair of tests. -/
theorem axisread_own (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x := by
  intro k x kk kx
  obtain ⟨z,kz,zz,test⟩ := axisread_probe (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h kk x
  have zx := local_incidence (frame_direction.mpr
    (am_along (frame_direction.mp (local_incidence kx)) kz))
  refine ⟨kx,raw_self,?_⟩
  rcases (test zz).1 zx with zero|⟨_,_,i,p,zi,ix⟩
  · exact .inl zero
  obtain ⟨j,kj⟩ := p.1.1 k
  exact .inr ⟨_,_,j,p,kj,(contactlaw_image p kz kj zi x).mpr ix⟩

/-- The second point v is unconstrained in direction. The same x
    is the first component of the link and the column tested here. -/
theorem axisread_cycle (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u := by
  intro k x kk
  obtain ⟨z,kz,zz,test⟩ := axisread_probe (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h kk x
  obtain ⟨u,v,zu,uv,all⟩ := (test zz).2
  have ku := local_incidence (frame_direction.mpr
    (am_along (frame_direction.mp (local_incidence zu)) (am_rev kz)))
  have sym := unitrow_reverse (axisread_reverse (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h)
  refine ⟨u,v,ku,raw_chain (raw_transpose sym (contactlaw_first kz))
    (raw_chain uv (contactlaw_first (am_rev kz))),?_⟩
  intro H G p i j ki xj
  obtain ⟨a,za⟩ := p.1.1 z
  exact raw_chain (contactlaw_first (contactlaw_image p kz ki za)) (all H G p a j za xj)

/-- Reproducing a cell and all its images through the same pair
    makes the full comparison invariant. -/
theorem axisread_preserve (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u)
    (kk : Q k k) (p : Contact.Paired Q H G) (ki : H k i) (xj : G x j) :
    Contact.Match Q k x i j := by
  obtain ⟨_,_,_,_,all⟩ := cyc k x kk
  exact raw_chain (all Eq Eq (repeat_paired.mpr (sc_refl Q)) k x rfl rfl)
    (raw_flip (all H G p i j ki xj))

#print axioms axisread_own
#print axioms axisread_cycle
#print axioms axisread_preserve
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
