import HVStep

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

/-- One rule for two squared shifts. On the diagonal this is the
    coefficient rule of HVStep. There is no division by a shift gap. -/
def HVDelta (Q : X → X → Prop) (e o z s n u h U H y j Y J : X) : Prop :=
  NormStep Q e o z n u h y j ∧
    ∃ a, IntrinsicSum Q H u a ∧ NormStep Q e o s n U a Y J

def HVId (e o : X) (_z _s u h v g U H V G : X) : Prop :=
  u = e ∧ h = o ∧ v = o ∧ g = e ∧ U = o ∧ H = o ∧ V = o ∧ G = o

def HVNext (Q : X → X → Prop) (e o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (n z s x j y k x' j' y' k' : X) : Prop :=
  ∃ u h v g U H V G, C z s u h v g U H V G ∧
    HVDelta Q e o z s n u h U H x j x' j' ∧ HVDelta Q e o z s n v g V G y k y' k'

/-- Keep the order before giving either shift. -/
def HVSequence (Q : X → X → Prop) (e o i q : X) (C : X → X → X → X → X → X → X → X → X → X → Prop) : Prop :=
  ∀ P : X → (X → X → X → X → X → X → X → X → X → X → Prop) → Prop, P e (HVId e o) →
    (∀ a T p b n, P a T → PrimeEquation Q e o i p →
      am_mul Q e o p a b → NormAt Q e o p n → P b (HVNext Q e o T n)) → P q C

variable {C₀ : X → X → X → X → X → X → X → X → X → X → Prop}

theorem hv_sequence (walk : HVWalk Q e o i z q u h v g U H V G) :
    ∃ C, HVSequence Q e o i q C ∧ C z z u h v g U H V G := by
  refine walk (fun q u h v g U H V G =>
    ∃ C, HVSequence Q e o i q C ∧ C z z u h v g U H V G)
    ⟨HVId e o,fun _ base _ => base,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_
  rintro a u h v g U H V G p b n x j y k X₁ J Y T ⟨C,seq,old⟩ hp pa pn one two
  exact ⟨HVNext Q e o C n,fun _ base more => more a C p b n (seq _ base more) hp pa pn,
    u,h,v,g,U,H,V,G,old,one,two⟩

theorem hv_diagonal (seq : HVSequence Q e o i q C₀) (path : C₀ z z u h v g U H V G) :
    HVWalk Q e o i z q u h v g U H V G := by
  suffices ∀ u h v g U H V G, C₀ z z u h v g U H V G → HVWalk Q e o i z q u h v g U H V G
    from this _ _ _ _ _ _ _ _ path
  refine seq (fun q C => ∀ u h v g U H V G, C z z u h v g U H V G →
    HVWalk Q e o i z q u h v g U H V G) ?_ ?_
  · rintro _ _ _ _ _ _ _ _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact fun _ base _ => base
  rintro a C p b n prev hp pa pn x j y k X₁ J Y T ⟨u,h,v,g,U,H,V,G,old,one,two⟩
  exact fun _ base more => more a u h v g U H V G p b n x j y k X₁ J Y T
    (prev _ _ _ _ _ _ _ _ old _ base more) hp pa pn one two

#print axioms HVDelta
#print axioms HVId
#print axioms HVNext
#print axioms HVSequence
#print axioms hv_sequence
#print axioms hv_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
