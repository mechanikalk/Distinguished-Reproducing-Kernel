import BWyTransferPrefix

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
variable {E₀ : X → Prop}

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A common exclusion makes the earlier-layer comparison apply.
    At each endpoint take the restriction supplied by that comparison,
    then restore all primes allowed by the original t. -/
theorem bwy_transfer_base (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (all : ∀ s, rc_count Q e o s → ¬ SameRow Q s o →
      BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o s G)))
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BAUnbounded Q e o (BNpOnly Q e o (BSpRough Q e o t F)) := by
  have hi := (bo_layer w data path).1
  obtain ⟨k,ik⟩ := (an_group w).reversible.toProbeSum.total i e
  have hk := rc_succ hi ik
  obtain ⟨d,hd,nd,early⟩ := count_common_multiple w hk
  obtain ⟨s,hs,td⟩ := cd_mul w ht hd
  have ns := aq_live w td nt nd
  have ts : CountDvd Q e o t s := ⟨d,hd,td⟩
  have big : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s → Within Q e o k p := by
    intro p hp miss
    rcases bsp_compare w hk (.inl hp.1) with kp|⟨a,ha,_,pa⟩
    · exact kp
    exact (miss (cd_trans w (early p hp.1 hp.2.1 ⟨a,ha,pa⟩)
      ⟨t,ht,aq_comm w td (cd_axis w hd)⟩)).elim
  have together := bws_together w data one path hs ns ik big (all s hs ns)
  have zero : Within Q e o o i :=
    ⟨i,hi,((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1⟩
  intro j hj
  obtain ⟨b,hb,late⟩ := together j hj
  refine ⟨b,hb,?_⟩
  intro n hn bn
  obtain ⟨u,hu,nu,su,_,avail,lower⟩ := late n hn bn
  refine ⟨avail,?_⟩
  intro l hl nl cover
  obtain ⟨⟨x,part⟩,bound⟩ := lower l hl nl cover o F (bo_begin am_refl) zero
  refine ⟨ba_supply w (bnp_only w (bsp_rough_data w data ht nt)) hn hl cover,?_⟩
  intro z y jl full
  exact within_trans w (bound x z part jl)
    (bwy_support_prefix w (bnp_only w (bsp_rough_data w data hu nu))
      (bnp_only w (bsp_rough_data w data ht nt))
      (fun _ _ => bwy_transfer_prefix w (cd_trans w ts su)) hn hl nl cover part full)

#print axioms bwy_transfer_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
