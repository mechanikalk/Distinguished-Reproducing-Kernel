import BZbDelete
import BZbSign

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

/-- The sign k and the failing total x are fixed before selecting the
    prime. At each deletion the smaller total passes and the signed
    contribution of exactly the deleted multiples is strictly positive. -/
def BZbLoss (Q : X → X → Prop) (e o m n h t u x k : X) (G : X → X → Prop) : Prop :=
  ∀ p, CountPrime Q e o p → CountDvd Q e o p t →
    Within Q e o p n ∧ ¬ CountDvd Q e o p h ∧
    ∀ a v, rc_count Q e o a → am_mul Q e o p a t → am_mul Q e o h a v →
      ¬ CountDvd Q e o p a ∧ ¬ CountDvd Q e o p v ∧ am_mul Q e o p v u ∧
      ∃ y z l, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y ∧
        BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
          (BFsKeep Q o (BFsInside Q e o u) G)) n z ∧
        IntrinsicSum Q y z x ∧ BEBox Q e o m e n y ∧
        am_mul Q e o k z l ∧ Smaller Q e o o l

theorem bzb_loss (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (hh : rc_count Q e o h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (least : BZbLeast Q e o m n h t G)
    (ht : am_mul Q e o h t u)
    (obs : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x)
    (bad : ¬ BEBox Q e o m e n x) :
    ∃ k d b, (SameRow Q k m ∨ IntrinsicSum Q m k o) ∧
      am_mul Q e o k x d ∧ am_mul Q e o n n b ∧ Smaller Q e o b d ∧
      BZbLoss Q e o m n h t u x k G := by
  have src := bfs_keep w data (bfs_inside w (count_mul w hh least.1 ht))
  obtain ⟨k,d,b,sign,kx,sq,high,all⟩ :=
    bzb_sign w hm hn (bo_signed w (bo_sum_data w src) obs) bad
  refine ⟨k,d,b,sign,kx,sq,high,?_⟩
  rintro p hp ⟨a',ha',pa'⟩
  obtain ⟨v',_,hv'⟩ := cd_mul w hh ha'
  obtain ⟨pn,fresh,_⟩ := bzb_needed w hn hh least ht obs bad hp ha' pa' hv'
  refine ⟨pn,fun ph => fresh (cd_trans w ph ⟨a',ha',hv'⟩),?_⟩
  intro a v ha pa hv
  have cv := count_mul w hh ha hv
  obtain ⟨_,clean,pv⟩ := bzb_needed w hn hh least ht obs bad hp ha pa hv
  obtain ⟨y,z,part,lost,yz⟩ := bzb_delete w data hp cv pv clean hn nn obs
  have small := least.2.2.2 a v y ha (fun ao => least.2.1 ((am_zero w pa).mpr (.inr ao)))
    (cd_drop w ha hp.1 least.2.1 (aq_comm w pa (cd_axis w ha)) hp.2.2.1) hv part
  have hy := bo_signed w (bo_sum_data w (bfs_keep w data (bfs_inside w cv))) part
  obtain ⟨l,kz,pos⟩ := all y z hy small yz
  exact ⟨fun hit => clean (cd_trans w hit ⟨h,hh,aq_comm w hv (cd_axis w ha)⟩),
    clean,pv,y,z,l,part,lost,yz,small,kz,pos⟩

#print axioms BZbLoss
#print axioms bzb_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
