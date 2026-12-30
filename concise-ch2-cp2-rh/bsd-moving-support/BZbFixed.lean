import BZbLength
import BZbMove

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

/-- The depth of G is fixed. Every product of exactly j prime motions
    extends the support of t, with all powers and intersections retained. -/
def BZbAt (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j t m b : X) : Prop :=
  ∀ a z, CountLength Q e o a j → am_mul Q e o t a z →
    BZbBand Q e o m b e b (BFsKeep Q o (BFsInside Q e o z) G)

/-- Choose the radius and threshold before any of the j prime motions. -/
def BZbFixed (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (j : X) : Prop :=
  ∀ t m, rc_count Q e o t → ¬ SameRow Q t o → rc_count Q e o m → ¬ SameRow Q m o →
    ∃ b, rc_count Q e o b ∧ BZbAt Q e o G j t m b

theorem bzb_support (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ht : rc_count Q e o t) (tz : SameRow Q t z)
    (band : BZbBand Q e o k r d b (BFsKeep Q o (BFsInside Q e o t) G)) :
    BZbBand Q e o k r d b (BFsKeep Q o (BFsInside Q e o z) G) := by
  refine bzb_move w (bfs_keep w data (bfs_inside w (count_move w ht tz)))
    (bfs_keep w data (bfs_inside w ht)) ?_ band
  intro n x y hn nn left right
  have same : BFsInside Q e o z n ↔ BFsInside Q e o t n :=
    ⟨fun h p hp pn => cd_move w (h p hp pn) am_refl (am_rev tz),
      fun h p hp pn => cd_move w (h p hp pn) am_refl tz⟩
  rcases left with ⟨yes,nx⟩|⟨no,xo⟩
  · exact data.2.2 n n x y hn nn am_refl nx
      (right.resolve_right (fun miss => miss.1 (same.mp yes))).2
  exact am_trans xo (am_rev (right.resolve_left (fun hit => no (same.mpr hit.1))).2)

/-- One fixed support supplies both radii by bounding the finite prefix. -/
theorem bzb_base (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (jo : SameRow Q j o) : BZbFixed Q e o G j := by
  intro t m ht nt hm nm
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have kept := bfs_keep w data (bfs_inside w ht)
  have thin := (bfs_thin w kept (bo_begin am_refl)).mp
    ((bfs_order w hA hB mask path ht nt o).mpr am_refl)
  obtain ⟨b,hb,late⟩ := (be_after w).mp thin m hm nm
  obtain ⟨r,hr,early⟩ := be_prefix w kept hm hb
  obtain ⟨s,rb⟩ := (an_group w).reversible.toProbeSum.total r b
  obtain ⟨l,se⟩ := (an_group w).reversible.toProbeSum.total s e
  have hs := count_add w hr hb rb
  have sl : Within Q e o s l := ⟨e,count_one w,se⟩
  have bl := within_trans w ⟨r,hr,an_swap w rb⟩ sl
  refine ⟨l,rc_succ hs se,?_⟩
  intro a z len ta
  have ae := bzb_length_zero w jo len
  refine bzb_support w data ht (am_congr w (am_one_right w (cd_axis w ht))
    ta am_refl (am_rev ae)) ?_
  intro n x hn nn read
  refine ⟨?_,fun ln => late n x hn nn (within_trans w bl ln) read⟩
  obtain ⟨c,hc,nb|bn⟩ := rc_distance w hn hb
  · exact be_more w hn (within_trans w ⟨b,hb,rb⟩ sl) (early n x hn nn ⟨c,hc,nb⟩ read)
  exact be_more w hn ⟨s,hs,an_swap w se⟩ (late n x hn nn ⟨c,hc,bn⟩ read)

#print axioms BZbAt
#print axioms BZbFixed
#print axioms bzb_support
#print axioms bzb_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
