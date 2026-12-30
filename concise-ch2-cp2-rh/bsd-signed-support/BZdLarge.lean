import BZdCross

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

/-- A large *full* value requires a multiplier beyond n^k, even
    after all prime factors of n are present. The argument only uses
    the inside estimate and the orientation of the full value. -/
def BZdLarge (Q : X → X → Prop) (e o k r : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ a, rc_count Q e o a ∧
    ∀ n c x j d t u y l, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o a n →
      BZdCross Q e o n m c x j d t u y l (BSpRough Q e o r G) →
      BSpAvoid Q e o r t ∧ ∃ v, rpow_at Q e o n k v ∧ Smaller Q e o v t

theorem bzd_large (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (ks : IntrinsicSum Q k e s)
    (uniform : BZcUniform Q e o s r G) : BZdLarge Q e o k r G := by
  intro m hm
  obtain ⟨a,ha,all⟩ := uniform m hm
  refine ⟨a,ha,?_⟩
  rintro n c x j d t u y l hn nn late ⟨_,side,_,⟨b,sq,high⟩,first,_⟩
  obtain ⟨v,power,hv⟩ := bmo_pow w hn hk
  refine ⟨bzd_clean w hn first,v,power,(bds_bound w (.inl first.1) hv).resolve_right ?_⟩
  intro tv
  obtain ⟨ht,live,nt,part,jy,dl,_⟩ := first
  obtain ⟨z,_,nv⟩ := cd_mul w hn hv
  have hu := count_mul w hn ht nt
  have nu := fun uo => ((am_zero w nt).mp uo).elim nn live
  have low := (all n u z y hn nn late hu nu (rpow_succ power ks nv)
    (be_mono w hn tv nt nv)).1 part
  have sign : SameRow Q j m ∨ IntrinsicSum Q j m o :=
    side.elim Or.inl (fun neg => .inr (an_swap w neg))
  exact read_no_back w high (within_trans w dl (byn_bound w sign low jy sq am_one_left))

#print axioms BZdLarge
#print axioms bzd_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
