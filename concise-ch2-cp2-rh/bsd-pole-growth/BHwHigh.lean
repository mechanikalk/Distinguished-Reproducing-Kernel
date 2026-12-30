import BHwGap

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

/-- A test of the remaining scan alone, in units of the prime
    multiplicity already present in a change of depth. -/
def BHwHigh (Q : X → X → Prop) (e o h : X) (H : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
    ∀ n y u v, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o H) n y →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o h)) n u →
      am_mul Q e o k u v → Smaller Q e o v y

/-- A fading total fits inside one copy of the prime multiplicity
    total at every sufficiently late endpoint. -/
theorem bhw_small (w : rw_marked Q e o f M D P)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (thin : BOThin Q e o (BODiv Q e o G)) :
    ∃ b, rc_count Q e o b ∧ ∀ n x u, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → BOTotal Q e o (BODiv Q e o G) n x →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o h)) n u → Box Q e o x u := by
  obtain ⟨a,ha,bound⟩ := thin e (count_one w) (am_one_live w)
  obtain ⟨c,hc,grow⟩ := bpg_growth w hh nh (count_one w)
  obtain ⟨b,hb,ab,cb⟩ := bzk_gather w ha hc
  refine ⟨b,hb,?_⟩
  intro n x u hn nn bn full unit
  obtain ⟨q,_,sq⟩ := cd_mul w hn hn
  exact be_extent w (grow n u q q hn (within_trans w cb bn) unit sq am_one_left)
    (bound n x x q hn nn (within_trans w ab bn) full am_one_left sq)

theorem bhw_absorb (w : rw_marked Q e o f M D P)
    (box : Box Q e o x u) (vu : IntrinsicSum Q v u l)
    (xl : IntrinsicSum Q x l z) : Within Q e o v z := by
  obtain ⟨r,xr⟩ := (an_group w).reversible.onto x o
  obtain ⟨a,vr⟩ := (an_group w).reversible.toProbeSum.total v r
  have al := bds_harmonic_add w (bo_inside w) (bk_upper w (be_neg w xr box)) vr vu
  have xa := az_rotate w xr (an_swap w vr)
    (((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1)
  exact bds_harmonic_add w (bo_inside w) al xa xl

/-- Independence and a small full scan force a large positive remaining
    scan. The original index, depth and coefficient are fixed first. -/
theorem bhw_high (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (thin : BOThin Q e o (BODiv Q e o G)) (ind : BUIndependent Q e o A B e) :
    BHwHigh Q e o h (BHwCut Q e o A B h d i G) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨a,ha,bound⟩ := bhw_small w hh nh thin
  have plus := (an_group w).reversible.toProbeSum.total
  intro k hk
  obtain ⟨m,ke⟩ := plus k e
  obtain ⟨c,hc,gap⟩ := bhw_gap w hA hB mask nh two prime ind m (rc_succ hk ke)
  obtain ⟨b,hb,ab,cb⟩ := bzk_gather w ha hc
  refine ⟨b,hb,?_⟩
  intro n y u v hn nn bn rest unit ku
  obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) (rc_null am_refl) hn
  obtain ⟨l,mu,_⟩ := am_total w (cd_axis w (rc_succ hk ke)) u
  obtain ⟨z,xl⟩ := plus x l
  have box := bound n x u hn nn (within_trans w ab bn) full unit
  exact bh_then w (bhw_absorb w box (ad_right w (an_group w) ke ku am_one_left mu) xl)
    (gap i G path n x y u l z hn nn (within_trans w cb bn) full rest unit mu xl)

#print axioms BHwHigh
#print axioms bhw_small
#print axioms bhw_absorb
#print axioms bhw_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
