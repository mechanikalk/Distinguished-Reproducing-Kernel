import BZcBand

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

/-- To preserve the final weight at n it suffices to preserve the
    coefficient readings at its divisors. A spacing that misses n
    gives a zero product for every supplied weight. -/
theorem bzc_local (w : rw_marked Q e o f M D P) (out : BOData Q e o G)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (move : ∀ d x, rc_count Q e o d → CountDvd Q e o d n → F d x → G d x)
    (obs : BLWeight Q e o F n v) : BLWeight Q e o G n v := by
  refine row_count_descent w (fun i => ¬ SameRow Q i o →
    (∀ d x, rc_count Q e o d → CountDvd Q e o d i → F d x → G d x) →
    ∀ y, BLWeight Q e o F i y → BLWeight Q e o G i y) ?_ hn nn move v obs
  intro i _ ih _ same y read
  obtain ⟨a,s,ha,ai,scan,sy⟩ := bl_last read
  refine bl_take ha ai (bqr_scan w ?_ scan) sy
  rintro m z hm nm ma ⟨u,b,mu,stride,ub⟩
  rcases stride with ⟨d,hd,md,db⟩|⟨miss,bo⟩
  · have mi : CountDvd Q e o m i := ⟨d,hd,md⟩
    have di : CountDvd Q e o d i := ⟨m,hm,aq_comm w md (cd_axis w hd)⟩
    have old := ih m hm (bl_before w ma ai) nm
      (fun q x hq qm => same q x hq (cd_trans w qm mi)) u mu
    exact ⟨u,b,old,.inl ⟨d,hd,md,same d b hd di db⟩,ub⟩
  obtain ⟨c,mc,hc⟩ := bl_supply w out hm nm
  have zo := (am_zero w ub).mpr (.inr bo)
  exact ⟨c,o,mc,.inr ⟨miss,am_refl⟩,
    am_move w (am_zero_right w (am_star_axis w (whole_real w hc))) am_refl am_refl (am_rev zo)⟩

/-- Both prime tests descend to every divisor of n. The two restricted
    rows therefore retain the same weight with its original representative. -/
theorem bzc_shared (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ht : rc_count Q e o t) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (clean : BSpAvoid Q e o r n) (inside : BFsInside Q e o t n)
    (obs : BLWeight Q e o G n v) :
    BLWeight Q e o (BFsKeep Q o (BFsInside Q e o t) (BSpRough Q e o r G)) n v ∧
    BLWeight Q e o (BSpRough Q e o r G) n v := by
  have out := bsp_rough_data w data hr nr
  have first := bzc_local w out hn nn
    (fun _ _ _ dn dx => .inr ⟨fun p hp pd => clean p hp (cd_trans w pd dn),dx⟩) obs
  exact ⟨bzc_local w (bfs_keep w out (bfs_inside w ht)) hn nn
    (fun _ _ _ dn dx => .inl ⟨fun p hp pd => inside p hp (cd_trans w pd dn),dx⟩) first,first⟩

#print axioms bzc_local
#print axioms bzc_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
