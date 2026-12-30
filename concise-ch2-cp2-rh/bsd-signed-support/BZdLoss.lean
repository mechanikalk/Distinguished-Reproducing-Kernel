import BZdExchange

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

/-- Write L_p for the signed total lost on deletion and E for
    the full middle difference at the deleted support. The actual
    full row separates every competing L_q from L_p. -/
def BZdLoss (Q : X → X → Prop) (e o n x j t u y : X) (H : X → X → Prop) : Prop :=
  ∀ p a v, CountPrime Q e o p → rc_count Q e o a → am_mul Q e o p a t → am_mul Q e o n a v →
    Within Q e o p n ∧ ¬ CountDvd Q e o p v ∧ am_mul Q e o p v u ∧
    ∃ z E g z₂ l₂, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) H) n z ∧
      BZcChange Q e o v n E H ∧ IntrinsicSum Q z E x ∧ am_mul Q e o j E g ∧
      Smaller Q e o o g ∧ BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p) (BFsKeep Q o (BFsInside Q e o u) H)) n z₂ ∧
      IntrinsicSum Q z z₂ y ∧ am_mul Q e o j z₂ l₂ ∧ Within Q e o g l₂ ∧
      ∀ q r, CountPrime Q e o q → Smaller Q e o q p → ¬ CountDvd Q e o q v →
        am_mul Q e o q v r →
        ∃ z₁ y₁ l₁, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o r) H) n y₁ ∧
          BOTotal Q e o (BFsKeep Q o (CountDvd Q e o q) (BFsKeep Q o (BFsInside Q e o r) H)) n z₁ ∧
          IntrinsicSum Q z z₁ y₁ ∧ am_mul Q e o j z₁ l₁ ∧ Smaller Q e o l₁ g

theorem bzd_loss (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (jx : am_mul Q e o j x d) (first : BZdFirst Q e o n j d t u y l H)
    (mid : BZdMiddle Q e o n c x j t u y H) : BZdLoss Q e o n x j t u y H := by
  intro p a v hp ha pa nv
  obtain ⟨pn,fresh,pv⟩ := bzd_needed w hn first hp ha pa nv
  have hv := count_mul w hn ha nv
  have na := fun ao => first.2.1 ((am_zero w pa).mpr (.inr ao))
  have low := cd_drop w ha hp.1 first.2.1 (aq_comm w pa (cd_axis w ha)) hp.2.2.1
  obtain ⟨_,z,E,g,base,change,zE,jE,pos⟩ := mid.2.2 a v ha na low nv
  obtain ⟨z',z₂,old,lost,add⟩ := bzb_delete w data hp hv pv fresh hn nn first.2.2.2.1
  have total := bo_sum_data w (bo_sum_data w (bfs_keep w data (bfs_inside w hv)))
  have zz := (ag_rows w (total.2.2 n n z' z hn nn am_refl old base) am_refl am_refl).mp add
  obtain ⟨b,jz,_⟩ := am_total w (ad_axis w jx) z
  obtain ⟨l₂,j₂,_⟩ := am_total w (ad_axis w jx) z₂
  have bg := ag_distrib w zE jz jE jx
  have bl := ag_distrib w zz jz j₂ first.2.2.2.2.1
  exact ⟨pn,fresh,pv,z,E,g,z₂,l₂,base,change,zE,jE,pos,lost,zz,j₂,
    bpg_cancel w bg bl first.2.2.2.2.2.1,fun _ _ =>
      bzd_exchange w data hn nn first ha pa nv base jz bg⟩

#print axioms BZdLoss
#print axioms bzd_loss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
