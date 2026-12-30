import BZbLeast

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

/-- A prime in a first failure must be new, must occur exactly once
    in its support multiplier and must be visible by this endpoint.
    Otherwise the entire scan would survive its deletion unchanged. -/
theorem bzb_needed (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hh : rc_count Q e o h)
    (least : BZbLeast Q e o m n h t G)
    (ht : am_mul Q e o h t u)
    (obs : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x)
    (bad : ¬ BEBox Q e o m e n x)
    (hp : CountPrime Q e o p) (ha : rc_count Q e o a)
    (pa : am_mul Q e o p a t) (hv : am_mul Q e o h a v) :
    Within Q e o p n ∧ ¬ CountDvd Q e o p v ∧ am_mul Q e o p v u := by
  have pv := aq_comm w (am_compose w hv (aq_comm w pa (cd_axis w ha)) ht) (cd_axis w hp.1)
  have cv := count_mul w hh ha hv
  have na := fun ao => least.2.1 ((am_zero w pa).mpr (.inr ao))
  have at' := cd_drop w ha hp.1 least.2.1 (aq_comm w pa (cd_axis w ha)) hp.2.2.1
  have need : ¬ (∀ d, rc_count Q e o d → ¬ SameRow Q d o → Within Q e o d n →
      CountDvd Q e o p d → CountDvd Q e o p v) := by
    intro all
    apply bad
    apply least.2.2.2 a v x ha na at' hv
    refine bqr_scan w ?_ obs
    intro j y _ _ jn run
    refine bqr_scan w ?_ run
    intro d z hd nd dj cell
    have equiv := bfs_inside_more w hp cv pv d
    exact bqr_keep ⟨fun hit => equiv.mpr ⟨hit,all d hd nd (within_trans w dj jn)⟩,
      fun hit => (equiv.mp hit).1⟩ cell
  refine ⟨(bds_bound w (.inl hp.1) hn).resolve_left ?_,
    fun yes => need (fun _ _ _ _ _ => yes),pv⟩
  intro high
  exact need (fun _ _ nd dn pd =>
    (read_no_back w high (within_trans w (divisor_within w hp.1 nd pd) dn)).elim)

/-- Keep all multiples of the deleted prime that are inside the
    support, even ones also divisible by other deleted directions. -/
theorem bzb_delete (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hp : CountPrime Q e o p) (hv : rc_count Q e o v)
    (pv : am_mul Q e o p v u) (fresh : ¬ CountDvd Q e o p v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (obs : BOTotal Q e o (BFsKeep Q o (BFsInside Q e o u) G) n x) :
    ∃ y z, BOTotal Q e o (BFsKeep Q o (BFsInside Q e o v) G) n y ∧
      BOTotal Q e o (BFsKeep Q o (CountDvd Q e o p)
        (BFsKeep Q o (BFsInside Q e o u) G)) n z ∧ IntrinsicSum Q y z x := by
  have ok := bic_test w hp.1
  have src := bfs_keep w data (bfs_inside w (count_mul w hp.1 hv pv))
  have l := bfs_keep w src ok
  have r := bfs_keep w src (bfs_neg ok)
  obtain ⟨z,left⟩ := (bo_sum_data w (bo_sum_data w l)).1 n hn nn
  obtain ⟨y,right⟩ := (bo_sum_data w (bo_sum_data w r)).1 n hn nn
  refine ⟨y,z,?_,left,an_swap w ((bfs_totals w l r src (bfs_add w src ok)).1 n z y x left right obs)⟩
  refine bqr_scan w ?_ right
  intro j c _ _ _ run
  refine bqr_scan w ?_ run
  intro d b _ _ _
  have equiv := bfs_inside_more w hp hv pv d
  rintro (⟨no,⟨yes,db⟩|⟨no',bo⟩⟩|⟨yes,bo⟩)
  · exact .inl ⟨equiv.mpr ⟨yes,fun hit => (no hit).elim⟩,db⟩
  · exact .inr ⟨fun hit => no' (equiv.mp hit).1,bo⟩
  exact .inr ⟨fun hit => yes (fun pd => fresh ((equiv.mp hit).2 pd)),bo⟩

#print axioms bzb_needed
#print axioms bzb_delete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
