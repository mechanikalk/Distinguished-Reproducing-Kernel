import HQValue
import HQEmpty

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

/-- A nonempty order has a graph. With no cover both readings are
    simply carried along unchanged. -/
def HQEndpoint (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i d q c : X) : Prop :=
  (q = e ∧ HQRead Q e o (HQIdle Q) q c) ∨
    ∃ (W : X → X → X → (X → X → X → Prop) → Prop)
      (α : Type) (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
      (A B : X → X → (α → X) → (α → X) → Prop),
      HNCopy Q e o K L i q W I F ι A B ∧ HQRead Q e o (HQTrial Q e o K L d I F A) q c

/-- Keep all trace values, including the reading on the empty word. -/
theorem hq_trace (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) :
    HQEndpoint Q e o K L i d q c ↔ ProbeTrace Q e o K L i d q c := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  apply Iff.trans _ (probe_trace_iff w hi eq k' l' dd).symm
  constructor
  · rintro (⟨qe,idle⟩|⟨W,α,I,F,ι,A,B,copy,read⟩)
    · subst q
      exact ⟨e,e,o,e,fun _ base _ => base,(hq_empty w).mp idle⟩
    have path := hk_at copy.1 d
    obtain ⟨u,a,v,g,col,rep⟩ := columns_of_string w hi k' l' dd path
    have fit := copy.2.2.2.2.2.1 d z dd
    exact ⟨u,a,v,g,col,(hq_value w hi k' l' dd path fit col rep).mp read⟩
  rintro ⟨u,a,v,g,col,diag⟩
  rcases string_of_columns w hi k' l' dd col with ⟨qe,ue,ae,vo,ge⟩|⟨T,path,rep⟩
  · subst q u a v g
    exact .inl ⟨rfl,(hq_empty w).mpr diag⟩
  obtain ⟨W,word,rfl⟩ := hk_word path
  obtain ⟨α,I,F,ι,A,B,copy⟩ := hn_copy w k' l' hi word
  have fit := copy.2.2.2.2.2.1 d z dd
  exact .inr ⟨W,α,I,F,ι,A,B,copy,(hq_value w hi k' l' dd path fit col rep).mpr diag⟩

#print axioms HQEndpoint
#print axioms hq_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
