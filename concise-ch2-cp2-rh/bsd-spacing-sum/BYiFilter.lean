import BXdAll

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

variable {E₀ : Prop}

/-- One cutoff works for every period whose surviving count m
    satisfies t ≤ ml. The period may be selected after n. -/
theorem byi_filter (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (thin : BOThin Q e o (BODiv Q e o F))
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) :
    ∃ b, rc_count Q e o b ∧ ∀ n t m x v y s,
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      rc_count Q e o t → ¬ SameRow Q t o →
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m →
      am_mul Q e o m l x → Within Q e o t x →
      BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v →
      am_mul Q e o k v y → am_mul Q e o n n s → Box Q e o y s := by
  obtain ⟨j,hj,lk⟩ := cd_mul w hl hk
  obtain ⟨b,hb,late⟩ := bxd_all w data thin j hj (aq_live w lk nl nk)
  refine ⟨b,hb,?_⟩
  intro n t m x v y s hn nn bn ht nt scan ml tx hit kv sq
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  have hx := count_mul w hm hl ml
  obtain ⟨z,_,mj⟩ := cd_mul w hm hj
  have big := late n t m z v hn nn bn ht nt scan mj hit
  have out := bds_data w (bsp_rough_data w (ba_ones w) ht nt) data
  exact be_read w (be_reduce w hx (aq_live w ml nm nl) hk (count_one w) hn
    (bo_signed w (bo_sum_data w out) hit) (am_compose w ml lk mj)
    (am_one_right w (cd_axis w hx)) (be_more w hn tx big)) kv sq am_one_left

#print axioms byi_filter
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
