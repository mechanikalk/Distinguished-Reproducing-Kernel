import BOrReturn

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

/-- A fixed nonintegral ordinate gives a uniform upper bound on
    every multiplier z in the range z c ≤ p. Use any clearing d. -/
theorem bam_fixed (w : rw_marked Q e o f M D P) (ny : ¬ Whole Q e o y) :
    ∀ d u l, rc_count Q e o d → ¬ SameRow Q d o → Whole Q e o u →
      am_mul Q e o d y u → IntrinsicSum Q d d l →
      BVOutside Q e o (fun p => ∀ c z r, rc_count Q e o c → BVAt Q e o p y c →
        rc_count Q e o z → am_mul Q e o z c r → Within Q e o r p → Within Q e o z l) := by
  intro d u l hd nd hu dy dl
  refine bv_map (bor_proportion w hd nd hu dy ny) ?_
  intro p hp late c z r hc yc hz zc rp
  obtain ⟨v,_,dc⟩ := cd_mul w hd hc
  have hl := count_add w hd hd dl
  obtain ⟨t,_,lc⟩ := cd_mul w hl hc
  have pt := late c v t hc yc dc (ad_right w (an_group w) dl dc dc lc)
  have nc : ¬ SameRow Q c o := by
    intro co
    have to' := (am_zero w lc).mpr (.inr co)
    obtain ⟨a,ha,pa⟩ := pt
    exact hp.2.1 (ro_proper w (roc_nonnegative w hp.1) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl to').mp pa)).1
  exact be_order w hc nc hz hl (aq_comm w zc (cd_axis w hc))
    (aq_comm w lc (cd_axis w hc)) (within_trans w rp pt)

#print axioms bam_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
