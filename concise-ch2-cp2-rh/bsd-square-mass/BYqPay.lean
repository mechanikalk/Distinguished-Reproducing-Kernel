import BYqAll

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

/-- One fixed multiplier controls the loss at every sufficiently late
    endpoint. The surviving magnitude can be made as small as requested
    relative to that same loss. -/
def BYqPay (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ n a x c, rc_count Q e o n → ¬ SameRow Q n o →
        Within Q e o b n → BClLoss Q e o F n a x c →
        ∃ z u v, am_mul Q e o n n z ∧ am_mul Q e o k c u ∧ am_mul Q e o m x v ∧
          Within Q e o z u ∧ Within Q e o v c

theorem byq_pay (w : rw_marked Q e o f M D P)
    (tail : BYqTail Q e o F) (thin : BOThin Q e o F) : BYqPay Q e o F := by
  obtain ⟨_,_,_,d,_,g,_,hd,_,_,_,hg,ng,_,all⟩ := tail
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨k,hk,gp⟩ := cd_mul w hg (rc_succ (count_one w) two)
  have nk := aq_live w gp ng (ri_two_live w two)
  obtain ⟨i,hi,late⟩ := thin k hk nk
  refine ⟨k,hk,nk,?_⟩
  intro m hm nm
  obtain ⟨t,ht,km⟩ := cd_mul w hk hm
  obtain ⟨j,hj,later⟩ := thin t ht (aq_live w km nk nm)
  obtain ⟨a₁,ha₁,first⟩ := bb_middle_after w hd hi
  obtain ⟨b,hb,last⟩ := bb_middle_after w ha₁ hj
  refine ⟨b,hb,?_⟩
  intro n a x c hn nn bn loss
  obtain ⟨an',jn,_⟩ := last n bn
  obtain ⟨dn,inn,_⟩ := first n an'
  obtain ⟨z,r,sq,ga,zr⟩ := all n a hn dn loss.1
  obtain ⟨u,_,kc,_,zu,_⟩ := bmd_pay w hg ng two gp loss ga zr
    (fun s y read ky => late n s y z hn nn inn read ky sq)
  obtain ⟨_,⟨hx,s,read,sgn⟩,hc,_⟩ := loss
  obtain ⟨v,hv,mx⟩ := cd_mul w hm hx
  obtain ⟨l,_,tx⟩ := cd_mul w ht hx
  obtain ⟨y,ty,_⟩ := am_total w (cd_axis w ht) s
  have box := later n s y z hn nn jn read ty sq
  have lz : Within Q e o l z := by
    rcases sgn with eq|neg
    · exact bk_upper w (bo_box w (am_congr w ty tx am_refl eq) box)
    exact bk_upper w (be_neg w (ag_distrib w (an_swap w neg) ty tx
      (am_zero_right w (cd_axis w ht))) box)
  exact ⟨z,u,v,sq,kc,mx,zu,be_order w hk nk hv hc (bhc_assoc w km mx tx) kc
    (within_trans w lz zu)⟩

#print axioms BYqPay
#print axioms byq_pay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
