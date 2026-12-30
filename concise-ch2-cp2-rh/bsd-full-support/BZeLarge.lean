import BZeMany
import BZeUniform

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

/-- A single threshold works for all exclusions through the endpoint,
    on the original row and the first multiplier of its actual crossing. -/
def BZeLarge (Q : X → X → Prop) (e o k : X) (G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ∃ a, rc_count Q e o a ∧
    ∀ n c x j d t u y l, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o a n →
      BZdCross Q e o n m c x j d t u y l G → BZeMany Q e o n k t

theorem bze_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) : BZeLarge Q e o k G := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨s,ks⟩ := plus k e
  obtain ⟨q,sq⟩ := plus s e
  intro m hm
  obtain ⟨a,ha,all⟩ := bze_uniform w hA hB mask nh path (rc_succ (rc_succ hk ks) sq) m hm
  refine ⟨a,ha,?_⟩
  rintro n c x j d t u y l hn nn late ⟨_,side,_,⟨b,nb,high⟩,first,_⟩
  obtain ⟨v,power,hv⟩ := bmo_pow w hn hk
  obtain ⟨z,hz,nv⟩ := cd_mul w hn hv
  refine bze_many w hn nn hk first power nv ((bds_bound w (.inl first.1) hz).resolve_right ?_)
  intro tz
  obtain ⟨ht,live,nt,part,jy,dl,_⟩ := first
  obtain ⟨L',_,nz⟩ := cd_mul w hn hz
  have low := all n u L' y hn nn late (count_mul w hn ht nt) (aq_live w nt nn live)
    (rpow_succ (rpow_succ power ks nv) sq nz) (be_mono w hn tz nt nz) part
  have sign : SameRow Q j m ∨ IntrinsicSum Q j m o :=
    side.elim Or.inl (fun neg => .inr (an_swap w neg))
  exact read_no_back w high (within_trans w dl (byn_bound w sign low jy nb am_one_left))

#print axioms BZeLarge
#print axioms bze_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
