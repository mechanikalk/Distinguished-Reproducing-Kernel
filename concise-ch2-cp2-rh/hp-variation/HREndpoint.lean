import HRLaw
import HRBuild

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
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {U V χ θ : α → X} {ν : α}
variable {l w' d' z' s' v' c' y' j' r' t' x' h' q' u' a' b' g' m' n' k'₀ : X}

/-- The endpoint comparison ranges over orders. Each witness keeps
    the actual measured graph, accepted pair and change on that graph. -/
def HREndpoint (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (i z q : X) : Prop :=
  ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
    (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A B : X → X → (α → X) → (α → X) → Prop)
    (J : ((X → X → X) × α × α) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X)))
    (x : X) (Φ Ρ : ((X → X → X) × α × α) → X) (m t : X),
    HNCopy Q e o K L i q W I F ι A B ∧ HRDrive Q e o I F A ∧ HQTwin Q e o I F ι A J H N ∧
    HRFixed Q e o I F ι A z q o x Φ Ρ ∧ HRResponse Q e o I F ι A J H z x Φ ∧
    HRSlope Q e o I F ι A H z x Φ m t

theorem hr_trace (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) :
    HREndpoint Q e o K L i z q ↔ ProbeTrace Q e o K L i d q o := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  apply Iff.trans _ (probe_trace_iff w hi eq k' l' dd).symm
  constructor
  · rintro ⟨W,α,I,F,ι,A,B,J,H,N,x,Φ,Ρ,m,t,copy,_,_,fixed,_⟩
    have path := hk_at copy.1 d
    obtain ⟨u,a,v,g,col,rep⟩ := columns_of_string w hi k' l' dd path
    have fit := copy.2.2.2.2.2.1 d z dd
    exact ⟨u,a,v,g,col,(hr_columns w hi k' l' dd path fit copy.2.1.1 col rep fixed).1⟩
  rintro ⟨u,a,v,g,col,diag⟩
  rcases string_of_columns w hi k' l' dd col with ⟨_,_,_,vo,_⟩|⟨T,path,rep⟩
  · subst v
    exact (weak_midpoint_live w hi k' l' (am_closed w dd (ad_axis w dd)) col diag am_refl).elim
  obtain ⟨W,word,rfl⟩ := hk_word path
  obtain ⟨α,I,F,ι,A,B,copy,drive⟩ := hr_copy w hi k' l' word
  have fit := copy.2.2.2.2.2.1 d z dd
  have law := hr_law w hi k' l' copy drive
  obtain ⟨J,H,N,twin⟩ := law.1.2.1
  have read := (hq_value w hi k' l' dd path fit col rep).mpr diag
  obtain ⟨x,Φ,Ρ,fixed⟩ := (law.2.1 d z dd o).mp read
  obtain ⟨answer,m,t,slope⟩ := ((law.2.2 J H N twin).2 d z dd).1 _ _ _ fixed
  exact ⟨W,α,I,F,ι,A,B,J,H,N,x,Φ,Ρ,m,t,copy,drive,twin,fixed,answer,slope⟩

def HRExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q h d z, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
    PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧
    am_mul Q e o h h q ∧ am_mul Q e o i h d ∧ am_mul Q e o d d z ∧
    IntrinsicSum Q q z o ∧ ProbeTrace Q e o K L i d p o ∧ HREndpoint Q e o K L i z p

theorem hr_example (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    HRExample Q e o K L i := by
  obtain ⟨p,n,q,_,h,d,z,_,_,ei,two,hp,norm,en,_,hh,ih,dd,qz,_,_,value,_⟩ :=
    hq_example w hi k' l'
  have trace := (hq_trace w hi k' l' dd).mp value
  exact ⟨p,n,q,h,d,z,ei,two,hp,norm,en,hh,ih,dd,qz,trace,(hr_trace w hi k' l' dd).mpr trace⟩

#print axioms HREndpoint
#print axioms hr_trace
#print axioms HRExample
#print axioms hr_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
