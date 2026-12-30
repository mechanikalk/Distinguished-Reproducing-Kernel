import BCdMap
import BWsPack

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

/-- Accumulate the original signed readings. The extra scan is a
    count on both sides, with an injective assignment of predecessors. -/
theorem bcd_pack (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (good : BCdGood Q e o A B h G t g)
    (hl : rc_count Q e o l) (lg : am_mul Q e o l g k)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (first : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x)
    (last : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) n y)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n a)
    (kx : am_mul Q e o k x u) (ky : am_mul Q e o k y v)
    (la : am_mul Q e o l a b) (ub : IntrinsicSum Q u b z) : Within Q e o z v := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)
  have ones := bpg_unit w ht
  have hk := count_mul w hl hg lg
  obtain ⟨cost,pos⟩ := bcd_credit w hA hB data ht nt hg good hl lg
  have old := bl_at_data w (ba_ones w) src hn
  have new := bl_at_data w (ba_ones w) dst hn
  have extra := bl_at_data w (ba_ones w) ones hn
  have hold := bl_at_data w (ba_ones w) cost hn
  have scale := bcd_scale w old hk
  have add := bcd_scale w extra hl
  have pair := bwy_sum w scale add
  have left := bcd_scale_scan w new hk (ba_fold w dst hn last) ky
  have right := bcd_scale_scan w old hk (ba_fold w src hn first) kx
  have more := bcd_scale_scan w extra hl (ba_fold w ones hn unit) la
  have ho : rc_count Q e o o := rc_null am_refl
  obtain ⟨c,mix⟩ := bo_exists w pair ho hn
  obtain ⟨d,pay⟩ := bo_exists w hold ho hn
  obtain ⟨r,all⟩ := bo_exists w (bwy_sum w pair hold) ho hn
  have cz := (an_group w).single (bwy_scan w scale add right more mix) ub
  have zd := (ag_rows w cz am_refl am_refl).mp (bwy_scan w pair hold mix pay all)
  obtain ⟨q,vd⟩ := (an_group w).reversible.toProbeSum.total v d
  refine be_skip w zd vd (bws_pack w (R := BWsNext Q e o)
    (bcd_scale w new hk) (bwy_sum w pair hold) hold ?_ (count_one w) left all pay
    (fun _ _ _ => bcd_map w hA hB mask path ht nt hg good hl lg hn cover)
    (fun _ _ _ _ => bws_inj w) am_one_left am_one_left vd)
  rintro m s hm nm ⟨a,b,read,wt,ab⟩
  exact count_mul w (pos m a hm nm read) (bcd_spacing_count w hn hm nm wt) ab

#print axioms bcd_pack
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
