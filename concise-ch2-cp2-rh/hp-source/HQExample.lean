import HQBlind
import HQEndpoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : X → X → X → X → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- Compare the prime and its square at a single displacement.
    The trace changes from zero to the negative of twice the norm. -/
def HQExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q m h d z u t, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    am_mul Q e o p p m ∧ am_mul Q e o h h q ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z ∧
    IntrinsicSum Q q z o ∧ IntrinsicSum Q n u o ∧ IntrinsicSum Q u u t ∧
    HQEndpoint Q e o K L i d p o ∧ HQEndpoint Q e o K L i d m t ∧ HQBlind Q e o K L i d m t

theorem hq_example (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    HQExample Q e o K L i := by
  obtain ⟨p,n,ei,two,norm,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨r,pr,pn⟩ := id norm
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  obtain ⟨m,pp,_⟩ := am_total w (ad_axis w pn) p
  obtain ⟨h,_,_,_,_,_,hh,_⟩ := ho_roots w k' l' pr pn en
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨z,qz,_⟩ := (an_group w).inverse q
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em qz)
  obtain ⟨_,fr,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  obtain ⟨_,u,t,_,nu,uu,_,lead,walk,next,live⟩ := hj_double w k' l' hi hp norm dd en qz pp fr
  refine ⟨p,n,q,m,h,d,z,u,t,ei,two,hp,norm,en,pp,hh,ih,dd,qz,nu,uu,
    (hq_trace w hi k' l' dd).mpr lead,(hq_trace w hi k' l' dd).mpr next,?_⟩
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨_,_,_,_,_,_,U,H,uo,_,col⟩ := probe_to_columns w hi eq k' l' dd walk
  rcases string_of_columns w hi k' l' dd col with ⟨_,_,_,_,ue⟩|⟨T,path,rep⟩
  · have pe := (ro_unit w).1
    subst u
    exact (am_one_live w (ro_proper w (ro_add w pe pe two) pe nu).2).elim
  have same := (rc_add_zero w (am_refl (x:=o))).mp uo
  exact hq_blind w hi k' l' dd path col rep
    ⟨n,nu,(ag_rows w am_refl am_refl same).mp (ro_back w uu (an_swap w nu))⟩ live

#print axioms HQExample
#print axioms hq_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
