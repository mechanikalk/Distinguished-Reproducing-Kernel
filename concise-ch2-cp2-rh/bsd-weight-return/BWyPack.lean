import BWyMap
import BSpTailIndex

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

/-- The two earlier copies and the distinct successors fit in
    three copies of the later scan. Keep the omitted column visible. -/
theorem bwy_pack (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ij : IntrinsicSum Q i e j)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (keep : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t → ¬ CountDvd Q e o p h)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n m)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (cover : BACovers Q e o m l)
    (first : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t G)) l) o n x)
    (last : BOScan Q e o (BACharge Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G))) l) o m y)
    (yy : IntrinsicSum Q y y a) (ay : IntrinsicSum Q a y b)
    (err : BOScan Q e o (BWyError Q e o (BODiv Q e o G) r t l) o n g)
    (bound : Within Q e o g c) (bc : IntrinsicSum Q b c z) : Within Q e o x z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)
  have nm := count_square_bound w hn nn
  have early : BACovers Q e o n l :=
    fun d hd nd dn => cover d hd nd (within_trans w dn nm)
  obtain ⟨u,pre,uy⟩ := bsp_tail_prefix w dst hn nm last
  have old := bws_charge w src (fun d _ _ hd nd => src.2.2 d d _ _ hd nd am_refl)
    hn hl nl early first
  have part := bws_charge w dst (fun d _ _ hd nd => dst.2.2 d d _ _ hd nd am_refl)
    hn hl nl early pre
  have full := bws_charge w dst (fun d _ _ hd nd => dst.2.2 d d _ _ hd nd am_refl)
    (count_mul w hn hn nn) hl nl cover last
  have prev := bnp_part w (bnp_flip w src) hl
  have out := bnp_part w (bnp_flip w dst) hl
  have extra := (bwy_error w hA hB mask (bo_more path ij) hr cut ht nt hl).1
  have pair := bwy_sum w out out
  have mix := bwy_sum w pair extra
  obtain ⟨v,twice⟩ := bo_exists w pair (rc_null am_refl) hn
  obtain ⟨s,charges⟩ := bo_exists w mix (rc_null am_refl) hn
  have uu := bwy_scan w out out part part twice
  have vg := bwy_scan w pair extra twice err charges
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨α,sy⟩ := plus s y
  obtain ⟨β,vy⟩ := plus v y
  have xa := bws_pack w (R := fun d m => BWsNext Q e o m d) mix prev out
    (fun _ _ _ _ => bnp_count w) (count_one w) charges old full
    (fun _ _ _ => bwy_map w hA hB mask path ij hr cut ht nt keep hn nn hl cover)
    (fun _ _ _ _ => bwy_inj w) am_one_left am_one_left sy
  have vb := bds_harmonic_add w (bds_harmonic_add w uy uy uu yy) (bo_inside w) vy ay
  exact within_trans w xa (bds_harmonic_add w vb bound (bp_swap w vg sy vy) bc)

#print axioms bwy_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
