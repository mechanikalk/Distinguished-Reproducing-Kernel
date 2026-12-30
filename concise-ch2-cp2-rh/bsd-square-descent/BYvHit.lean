import BYvSpan
import BYvRoom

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

/-- Every sufficiently late starting point works. Only the first
    running sum of G and the double total of its successor are used. -/
theorem byv_hit (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (small : BCrSmall Q e o G) (thin : BOThin Q e o (BODiv Q e o G))
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) :
    ∃ b, rc_count Q e o b ∧ ∀ c s N, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → IntrinsicSum Q c e s → am_mul Q e o c s N →
      ∃ n v x z, rc_count Q e o n ∧ Smaller Q e o c n ∧ Within Q e o n N ∧
        BOTotal Q e o G n v ∧ am_mul Q e o m v x ∧ am_mul Q e o n n z ∧ Box Q e o x z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  obtain ⟨q,four⟩ := plus p p
  obtain ⟨k,eight⟩ := plus q q
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have hk := count_add w hq hq eight
  have nq := (ro_rise w (roc_nonnegative w hp)
    ⟨roc_nonnegative w hp,ri_two_live w two⟩ four).2
  have nk := (ro_rise w (roc_nonnegative w hq) ⟨roc_nonnegative w hq,nq⟩ eight).2
  obtain ⟨b,hb,hit⟩ := byv_span w data small thin hm nm hk nk
  refine ⟨b,hb,?_⟩
  intro c s N hc nc bc cs csN
  have hs := rc_succ hc cs
  have ns := roc_live w hc cs
  have hN := count_mul w hc hs csN
  have cN := be_mono w hc (be_pos w hs ns) (am_one_right w (cd_axis w hc)) csN
  obtain ⟨l,h,cover,hl,nl,_,F,rows,rule,scan⟩ := byv_read w hN
  obtain ⟨u,old⟩ := bo_exists w rows (rc_null am_refl) hc
  obtain ⟨t,r,g,ut,kt,hh,gap⟩ := byv_room w hc nc cs csN nl rows rule old scan two four eight
  exact hit c N l F u h t r g hc bc cN hN (aq_live w csN nc ns)
    hl nl cover rows rule old scan ut kt hh gap

#print axioms byv_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
