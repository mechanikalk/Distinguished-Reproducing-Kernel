import HVLaw
import HVProbe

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

variable {U V H G Y Z J R₀ R₁ : X}
variable {K L : X → X → X → Prop}

variable {α : Type} {I : α → Prop}
variable {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (α → X) → (α → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

theorem hv_order (coeff : HVCoefficient Q e o i z q c t) :
    ∃ C, HVSequence Q e o i q C ∧ HVAt Q C z z c t := by
  obtain ⟨u,h,v,g,U,H,V,G,walk,ug,UG⟩ := coeff
  obtain ⟨C,seq,path⟩ := hv_sequence walk
  exact ⟨C,seq,u,h,v,g,U,H,V,G,path,ug,UG⟩

/-- A joint realization with the same arithmetic coefficient, the
    double return of the changed readings and a signed eigenpair. -/
def HVFound (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i q h z t : X) : Prop :=
  ∃ (C : X → X → X → X → X → X → X → X → X → X → Prop) (W : X → X → X → (X → X → X → Prop) → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop)
      (J : ((X → X → X) × α × α) → Prop)
      (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
      (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X)))
      (x : X) (Φ Ρ : ((X → X → X) × α × α) → X) (m : X),
    HVSequence Q e o i q C ∧ HVCopy Q e o K L i q C W I F ι A B ∧
    HQTwin Q e o I F ι A J H N ∧ HVAt Q C z z o t ∧
    HVReturnPair Q e o I F ι A z q o t x Φ Ρ ∧ HRSlope Q e o I F ι A H z x Φ m t ∧
    ∃ U V, HMEigen Q e o H (HKJoin ι ι A A o o)
      (HMCore Q e o H (HKJoin ι ι A A o o) N) h U V

theorem hv_found (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rh : Aligned Q e h) (ih : am_mul Q e o i h d) (dd : am_mul Q e o d d z) :
    HVCoefficient Q e o i z q o t ↔ HVFound Q e o K L i q h z t := by
  constructor
  · intro coeff
    obtain ⟨C,seq,val⟩ := hv_order coeff
    rcases hv_copy w hi k' l' seq with ⟨_,rfl⟩|⟨W,α,I,F,ι,A,B,copy⟩
    · obtain ⟨_,_,_,_,_,_,_,_,⟨rfl,_,_,rfl,_⟩,ug,_⟩ := val
      exact (ri_two_live w ug am_refl).elim
    have law := hv_law w hi k' l' seq copy
    obtain ⟨J,H,N,twin⟩ := law.1.1.2.1
    obtain ⟨_,realize,_,spectral⟩ := law.2.2.2 J H N twin
    obtain ⟨x,Φ,Ρ,m,both,slope⟩ := realize z (am_closed w dd (ad_axis w dd)) t val
    exact ⟨C,W,α,I,F,ι,A,B,J,H,N,x,Φ,Ρ,m,seq,copy,twin,val,both,slope,
      (spectral h d z rh ih dd).mp ⟨t,val⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,seq,_,_,val,_⟩
  exact hv_at seq val

def HVExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    am_mul Q e o h h q ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z ∧ IntrinsicSum Q q z o ∧
    ProbeTrace Q e o K L i d p o ∧ HVCoefficient Q e o i z p o e ∧ HVFound Q e o K L i p h z e

theorem hv_example (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    HVExample Q e o K L i := by
  obtain ⟨p,n,ei,two,norm,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨r,pr,pn⟩ := id norm
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  obtain ⟨h,_,_,_,_,_,hh,_⟩ := ho_roots w k' l' pr pn en
  obtain ⟨d,ih,_⟩ := am_total w (turn_axis w hi) h
  obtain ⟨z,qz,_⟩ := (an_group w).inverse q
  obtain ⟨_,em,ii⟩ := id hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em qz)
  have coeff := hv_one w hi hp norm en (am_closed w dd (ad_axis w dd)) qz
  exact ⟨p,n,q,h,d,z,ei,two,hp,norm,en,hh,ih,dd,qz,
    (hv_trace w hi k' l' dd).mpr ⟨e,coeff⟩,coeff,(hv_found w hi k' l' (ad_axis w hh) ih dd).mp coeff⟩

#print axioms hv_order
#print axioms HVFound
#print axioms hv_found
#print axioms HVExample
#print axioms hv_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
