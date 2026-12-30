import BZeStart
import BZeDiff
import BZeRestore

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

/-- The restoration at a fixed prime uses the same support throughout
    all passes. This includes the prime two and every masked prime. -/
theorem bze_walk (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hp : CountPrime Q e o p)
    (hs : rc_count Q e o s) (sj : IntrinsicSum Q s e j)
    (ee : IntrinsicSum Q e e v) (ve : IntrinsicSum Q v e u)
    (uq : IntrinsicSum Q u e q) (ul : am_mul Q e o u q l)
    (lj : Within Q e o l j) (uj : rpow_at Q e o u j r)
    (pp : am_mul Q e o p p x) (xx : am_mul Q e o x x y)
    (xy : am_mul Q e o x y z) (large : Within Q e o z j) :
    BZeRestore Q e o j s p G := by
  have src := (bu_reading w hA hB mask).1
  have hr := bmo_count w (rc_succ (rc_succ (count_one w) ee) ve) uj
  let result := fun (_ : X) (U : X → X → Prop) =>
    BOData Q e o U ∧ ∃ l, rc_count Q e o l ∧
      ∀ C, BFsTest Q e o C → BFsStable Q e o p C →
      ∀ n V W, BORepeat Q e o U n V → BORepeat Q e o (BSpCut Q e o p U) n W →
      ∀ c d, rc_count Q e o c → am_mul Q e o l c d →
      BZcBand Q e o j s c (BFsKeep Q o C W) → BZcBand Q e o j s d (BFsKeep Q o C V)
  have restore : result i G := by
    refine path result ?_ ?_
    · intro m _
      exact ⟨src,bze_start w hA hB mask hp hs sj pp xx xy large⟩
    rintro m z U ⟨data,l,hl,ih⟩ _
    obtain ⟨y,hy,lr⟩ := cd_mul w hl hr
    have div := bo_repeat_data w data
    refine ⟨div,y,hy,?_⟩
    intro C ok stable n V W left right c d hc yc band
    have cut := bsp_cut_data w div hp
    have out := bo_repeat_data w (bsp_cut_data w data hp)
    obtain ⟨I,back,diff⟩ := bge_walk w out cut hp (bsp_cut_div w data hp) right
    have first := bfs_keep w (bo_layer w out back).2 ok
    have last := bfs_keep w (bo_layer w cut right).2 ok
    obtain ⟨q,hq,rc⟩ := cd_mul w hr hc
    have step := bze_diff w first last hp (bfs_diff w hp ok stable diff)
      hs sj ee ve uq ul lj uj hc rc band
    obtain ⟨g,en⟩ := (an_group w).reversible.toProbeSum.total e n
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact ih C ok stable g V I
      (bsp_join w (bo_more (bo_begin am_refl) oe) left en)
      (bsp_join w (bo_more (bo_begin am_refl) oe) back en)
      q d hq (bhc_assoc w lr rc yc) step
  obtain ⟨l,hl,step⟩ := restore.2
  exact ⟨l,hl,fun t ht pt => step _ (bfs_inside w ht) (bfs_stable w hp ht pt)
    o G _ (bo_begin am_refl) (bo_begin am_refl)⟩

#print axioms bze_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
