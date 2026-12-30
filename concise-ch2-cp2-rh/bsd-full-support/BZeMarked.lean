import BZePair
import BZeLarge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- One factor of the actual first multiplier consists exactly of the
    primes left by the marked comparison. It exceeds n^k, contains
    more than k primes and supplies the comparison at every one. -/
def BZeMarked (Q : X → X → Prop) (e o A B k r : X) (F G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ b, rc_count Q e o b ∧
    ∀ n c x j d t u y l, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      Within Q e o r n → BZdCross Q e o n m c x j d t u y l G →
      ∃ v a h i, rpow_at Q e o n k v ∧ rc_count Q e o a ∧ rc_count Q e o h ∧
        am_mul Q e o a h t ∧ CountDvd Q e o h r ∧ Smaller Q e o v a ∧
        CountLength Q e o a i ∧ Smaller Q e o k i ∧
        ∀ p, CountPrime Q e o p →
          (CountDvd Q e o p a ↔ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p r) ∧
          (CountDvd Q e o p a → BZeAt Q e o A B r n x j t u y p F G)

theorem bze_marked (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (large : BZeLarge Q e o k G) (pair : BZePair Q e o A B r F G) :
    BZeMarked Q e o A B k r F G := by
  intro m hm
  obtain ⟨b,hb,all⟩ := large m hm
  refine ⟨b,hb,?_⟩
  intro n c x j d t u y l hn nn bn rn cross
  obtain ⟨v,_,nv,_,_,_,many⟩ := all n c x j d t u y l hn nn bn cross
  obtain ⟨a,h,i,ha,hh,ah,div,which,va,len,ki⟩ := many r hr nr rn
  refine ⟨v,a,h,i,nv,ha,hh,ah,div,va,len,ki,?_⟩
  intro p hp
  refine ⟨which p hp,?_⟩
  intro pa
  obtain ⟨pt,miss⟩ := (which p hp).mp pa
  exact pair n m c x j d t u y l hn cross p hp pt miss

#print axioms BZeMarked
#print axioms bze_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
