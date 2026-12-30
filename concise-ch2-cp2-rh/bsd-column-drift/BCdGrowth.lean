import BCdBound
import BPgGrowth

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

/-- Every fixed multiple of n² is eventually beaten at every endpoint.
    The sums use signed entries from all surviving positive powers. -/
theorem bcd_growth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (good : BCdGood Q e o A B h G t g) :
    ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
      ∀ n x y u z p, rc_count Q e o n → Within Q e o b n →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
        BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G)))) n y →
        am_mul Q e o n n u → am_mul Q e o k u z → IntrinsicSum Q x z p → Within Q e o p y := by
  intro k hk
  obtain ⟨j,hj,gk⟩ := cd_mul w hg hk
  obtain ⟨b,hb,large⟩ := bpg_growth w ht nt hj
  refine ⟨b,hb,?_⟩
  intro n x y u z p hn bn first last nn ku xz
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w data) ht nt)
  have hx := bo_signed w (bo_sum_data w (bo_repeat_data w src)) first
  have hy := bo_signed w (bo_sum_data w (bo_repeat_data w dst)) last
  have hu := count_mul w hn hn nn
  have hp := whole_add w hx (.inl (count_mul w hk hu ku)) xz
  obtain ⟨a,unit⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w ht))) (rc_null am_refl) hn
  obtain ⟨r,_,ju⟩ := cd_mul w hj hu
  obtain ⟨v,gx,_⟩ := am_total w (cd_axis w hg) x
  obtain ⟨s,gy,_⟩ := am_total w (cd_axis w hg) y
  obtain ⟨q,gp,_⟩ := am_total w (cd_axis w hg) p
  obtain ⟨m,va⟩ := (an_group w).reversible.toProbeSum.total v a
  have qm := bds_harmonic_add w (bo_inside w) (large n a u r hn bn unit nn ju)
    (ag_distrib w xz gx (bhc_assoc w gk ku ju) gp) va
  exact bcd_order w hg ng hp hy gp gy (within_trans w qm
    (bcd_bound w hA hB mask path ht nt hg good hn first last unit gx gy va))

#print axioms bcd_growth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
