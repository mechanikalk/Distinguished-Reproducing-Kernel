import HWRoot

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z S T : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

/-- At the recovered norm-two prime, both signed components exist
    and each has mass one half. -/
def HWExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z s, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    am_mul Q e o h h q ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z ∧ IntrinsicSum Q q z o ∧
    ProbeTrace Q e o K L i d p o ∧ HWRoot Q e o K L i p z e e s ∧ SameRow Q s e ∧
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop)
      (R : (α → X) → (α → X) → Prop) (N U V Y Z : (X × (α → X)) × (X × (α → X)))
      (g r : X), IndexSum Q o I F ∧ IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      HWShare Q e o I F R N U V h s ∧ HWShare Q e o I F R N Y Z g s ∧
      HWWeight Q e o F N U r ∧ HWWeight Q e o F N Y r ∧ IntrinsicSum Q r r e

theorem hw_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HWExample Q e o K L i := by
  obtain ⟨p,n,q,h,d,z,ei,two,hp,pn,en,hh,ih,dd,qz,trace,_⟩ := hv_example w hi k' l'
  have rz := am_closed w dd (ad_axis w dd)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨a,ea,_⟩ := id hi
  have rn := (norm_pair_axis w pn).1
  have nz := an_swap w (az_difference w qz ea en)
  have left : HVStep Q e o z n e o o o a z e e :=
    ⟨⟨z,n,am_one_right w rz,(zero z).1,am_one_right w rn,nz⟩,
      e,(zero e).1,second_start w rz rn⟩
  have right : HVStep Q e o z n o e o o e e o o :=
    ⟨second_start w rz rn,o,(zero o).1,
      o,o,am_zero_right w rz,(zero o).1,am_zero_right w rn,(zero o).1⟩
  have walk : HVWalk Q e o i z p a z e e e e o o := fun _ start step =>
    step e e o o e o o o o p p n a z e e e e o o start hp
      (am_one_right w (gaussian_axis w hp.1)) pn left right
  obtain ⟨s,es,hit⟩ := hw_root w k' l' hi rz walk (an_swap w ea) (zero e).2
  have se := am_congr w am_one_left es am_refl am_refl
  refine ⟨p,n,q,h,d,z,s,ei,two,hp,pn,en,hh,ih,dd,qz,trace,hit,se,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,twin,_,_,_,_,_,_,_,_,_,_,_,signs⟩ := hit
  obtain ⟨g,j,k,l,hg,diff,_,_,plus,minus,_⟩ := signs h d (ad_axis w hh) ih dd
  obtain ⟨_,r,B,_,rr,part,bb,_⟩ := id plus
  obtain ⟨ev,_,_,_,_,_,_,_,other,_⟩ := id minus
  exact ⟨_,_,_,_,_,_,_,_,_,g,r,twin.1,hg,diff,plus,minus,⟨B,part,bb⟩,
    ((other _ _ ev).2.2 r).mpr rr,(ag_rows w am_refl am_refl se).mp rr⟩

#print axioms HWExample
#print axioms hw_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
