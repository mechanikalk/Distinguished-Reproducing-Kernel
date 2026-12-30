import RHFirst
import RHModes

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d x y z t s q u v k m n j : X}
variable {K L : X → X → X → Prop}
variable {r h g p l : X}

/-- A finite exterior zero alone selects the nonreal critical branch.
    The two entries are read on the given tables, before any change of
    names. The reciprocal and adjoint loops use the same input mode. -/
theorem boundary_certificate (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ i j z, K i j z ↔ ac_compact Q e o i j z)
    (l' : ∀ i j z, L i j z ↔ ac_partner Q e o i j z)
    (root : Boundary Q e o n s) :
    (¬ am_star Q e o s s) ∧ Critical Q e o s ∧
    ∃ t a, IntrinsicSum Q s t e ∧ am_star Q e o s t ∧
      (∃ i, K s s i ∧ K t t i) ∧ (∃ j, L s s j ∧ L t t j) ∧
      am_mul Q e o a t s ∧ hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a) ∧
      ∀ x, (¬ SameRow Q x o) → ∃ m r y z v,
        am_star Q e o a m ∧ am_mul Q e o a r e ∧ am_mul Q e o a x y ∧
        am_mul Q e o m y z ∧ am_mul Q e o r y v ∧ SameRow Q v x ∧ SameRow Q z v := by
  obtain ⟨rs,nr,line⟩ := boundary_line w pin root
  obtain ⟨t,star,st⟩ := line
  have fixed : Critical Q e o s := ⟨t,star,st⟩
  obtain ⟨a,at',_,central,loop⟩ := mode_test w pin k' l' rs st nr
  obtain ⟨left,right⟩ := central.mpr fixed
  refine ⟨nr,fixed,t,a,st,star,(channel_diagonal w pin (.inl k') rs st).mpr fixed,
    (channel_diagonal w pin (.inr l') rs st).mpr fixed,at',left,right,?_⟩
  intro x nx
  obtain ⟨m,r,y,z,v,am',ar,xy,yz,yv,vx,equal⟩ := loop x nx
  exact ⟨m,r,y,z,v,am',ar,xy,yz,yv,vx,equal.mpr fixed⟩

/-- The finite response and its first zero, packaged for subsequent
    recordings. The parameter z in the recurrence ranges over the
    entire recovered axis. No external sequence of numbers is used. -/
def EndpointLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∀ z, Aligned Q e z → ∀ d, rc_count Q e o d → ∀ n, IntrinsicSum Q d e n →
    ∃ r h, Prefix Q e o z n r h ∧ ∀ u v, Prefix Q e o z n u v → u=r ∧ v=h) ∧
  (∃ b a j s c, IntrinsicSum Q e e b ∧ IntrinsicSum Q b e a ∧
    IntrinsicSum Q a a j ∧ IntrinsicSum Q j c o ∧ Casimir Q e o s c ∧ Boundary Q e o b s) ∧
  ∀ n s, Boundary Q e o n s →
    (¬ am_star Q e o s s) ∧ Critical Q e o s ∧
    ∃ t a, IntrinsicSum Q s t e ∧ am_star Q e o s t ∧
      (∃ i, K s s i ∧ K t t i) ∧ (∃ j, L s s j ∧ L t t j) ∧
      am_mul Q e o a t s ∧ hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a) ∧
      ∀ x, (¬ SameRow Q x o) → ∃ m r y z v,
        am_star Q e o a m ∧ am_mul Q e o a r e ∧ am_mul Q e o a x y ∧
        am_mul Q e o m y z ∧ am_mul Q e o r y v ∧ SameRow Q v x ∧ SameRow Q z v

theorem endpoints (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ i j z, K i j z ↔ ac_compact Q e o i j z)
    (l' : ∀ i j z, L i j z ↔ ac_partner Q e o i j z) :
    EndpointLaws Q e o K L := by
  refine ⟨?_, first_boundary w,fun _ _ => boundary_certificate w pin k' l'⟩
  intro z rz d count n dn
  obtain ⟨r,h,path⟩ := prefix_total w pin rz count n dn
  exact ⟨r,h,path,(prefix_unique w pin path).2.2⟩

#print axioms boundary_certificate
#print axioms endpoints
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
