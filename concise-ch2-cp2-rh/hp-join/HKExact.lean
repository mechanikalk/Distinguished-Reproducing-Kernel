import HKRecover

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

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

variable {ν : α}

/-- Visible eigenvalues of one fixed action, with no graph member
    or prescribed coordinates supplied to the spectral test. -/
def HKValue (Q : X → X → Prop) (e o : X) {α : Type}
    (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ν : α)
    (R : (α → X) → (α → X) → Prop) (h : X) : Prop :=
  ∃ U V, HKVisible Q e o I ν U ∧ HKEigen Q e o F R h U V

/-- One displacement-independent graph realizes the whole family of
    comparison forms. No spectral condition occurs in this certificate. -/
def HKFamily (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (W : X → X → X → (X → X → X → Prop) → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
    (A : X → X → (α → X) → (α → X) → Prop) : Prop :=
  HKReady Q e o I F ι A ∧ I ν ∧ ¬ ι = ν ∧
    ∀ d z, am_mul Q e o d d z → HKMatch Q e o K L d I F ν (A o o) (W d)

/-- Recover the original stationary trial even when the two input
    weights, the response and the output are all initially unknown. -/
theorem hk_exact (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (fam : HKFamily Q e o K L W I F ι ν A)
    (hi : Turn Q e o i) (ih : am_mul Q e o i h d) (rh : Aligned Q e h) :
    HKValue Q e o I F ν (A o o) h ↔ JoinedMode Q e o (W d) := by
  obtain ⟨ready,mid,_,fit⟩ := fam
  have idx := ready.1
  obtain ⟨a,hh,_⟩ := am_total w rh h
  obtain ⟨z,az,_⟩ := (an_group w).inverse a
  obtain ⟨_,em,ii⟩ := hi
  have dd := aq_quad w ii hh ih ih (sign_mul w em az)
  refine Iff.trans ?_ (hk_mode w k' l' idx mid dd (fit d z dd)).symm
  constructor
  · rintro ⟨U,V,vis,ev⟩
    obtain ⟨φ,ρ,mem,axis,live,full⟩ := hk_normal w ready mid vis ev
    exact ⟨φ,ρ,axis,live,ht_recover w k' l' idx dd hh az mem ⟨ν,mid,live⟩ full⟩
  rintro ⟨φ,ρ,axis,live,mode⟩
  obtain ⟨k,ev⟩ := ht_lift w k' l' idx dd hh az mode
  exact ⟨_,_,hk_observe w idx mode.1 axis live ev⟩

/-- Existence precedes any question about a zero. -/
theorem hk_family (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (word : HKWord Q e o K L i q W) :
    ∃ (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι ν : α)
      (A : X → X → (α → X) → (α → X) → Prop),
      HKFamily Q e o K L W I F ι ν A ∧ HKLaw Q e o I F (A o o) := by
  obtain ⟨α,I,F,ι,ν,A,ready,mid,diff,law,all⟩ := hk_assemble w k' l' word
  exact ⟨α,I,F,ι,ν,A,⟨ready,mid,diff,all⟩,law⟩

#print axioms HKValue
#print axioms HKFamily
#print axioms hk_exact
#print axioms hk_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
