import ParticleTripodExpand
import ParticleTripodMiddle
import ParticleTripodNeighbor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- No perpendicular axes are prescribed in this comparison.
    The endpoint contribution cancels the mixed contribution
    exactly at twice the squared norm equal to one. -/
theorem particle_tripod_orthogonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (mn : IntrinsicSum Q m n g)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (aa : am_mul Q e o a a m) (bb : am_mul Q e o b b n)
    (first : ∀ y a, F' y a ↔ ap_value Q e o y e a)
    (second : ∀ y a, G' y a ↔ ap_value Q e o y f a)
    (six : IntrinsicSum Q t t s)
    (all : ∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a)
    (read : ∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
      CyclicMean Q e o t x y z H' b → am_mul Q e o s a b)
    (pd : PowerSpace Q e o K r D') (fg : SectionProduct Q e o F' G' D')
    (fix : SectionMove R' D' D')
    (ph : PowerSpace Q e o K r H') (rc : Aligned Q e c)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) c e c o)
    (unit : CyclicMean Q e o t x y z H' e)
    (pi : PowerSpace Q e o K r I')
    (ck : TableAction K R') (move : SectionMove R' I' H')
    (star : am_star Q e o c C) :
    ColumnPair Q e o K r H' I' o ↔ ∃ h, am_mul Q e o c C h ∧ am_mul Q e o r h e := by
  obtain ⟨A',ce,_⟩ := particle_metric_column w kc two three e
  obtain ⟨B',cf,_⟩ := particle_metric_column w kc two three f
  have eq := particle_tripod_expand w kc lp two three first second ce cf pd fg ph rc fit
  obtain ⟨u,v,p,eu,fv,uv,cp⟩ := particle_tripod_neighbor w kc
    first second fr gr aa bb neg mn ph rc fit ck move
  obtain ⟨l,middle,rl⟩ := particle_tripod_middle w kc lp two three six all read pd fix ph unit pi ck move
  obtain ⟨h,cc,_⟩ := am_total w rc C
  obtain ⟨k,ends,hk⟩ := particle_tripod_ends_pair w ce cf
    (particle_section_aligned w kc pi.1 eu) eu fv uv cp star cc
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have nt := roc_live w (rc_succ (count_one w) two) three
  constructor
  · intro empty
    obtain ⟨_,sum⟩ := (an_group w).reversible.toProbeSum.total k l
    have value := particle_metric_move (particle_metric_add ends middle sum) eq am_refl
    have blank := particle_metric_scale empty (am_zero_right w rt)
    have zo := particle_metric_single w kc lp two three all pi value blank
    have lh := an_unique w ((ag_rows w am_refl am_refl zo).mp sum) (an_swap w hk)
    exact ⟨h,cc,am_move w rl am_refl lh am_refl⟩
  rintro ⟨i,prod,ri⟩
  have lh := am_trans ((am_cancel w (ri_two_live w two) rl ri).mpr am_refl)
    (am_congr w prod cc am_refl am_refl)
  have cancel := (ag_rows w am_refl (am_rev lh) am_refl).mp (an_swap w hk)
  have val := particle_metric_move (particle_metric_add ends middle cancel) eq am_refl
  obtain ⟨_,hit,toZero⟩ := particle_metric_divide w kc ph rt nt val
  exact particle_metric_move hit (fun _ _ => Iff.rfl)
    ((am_cancel w nt toZero (am_zero_right w rt)).mpr am_refl)

#print axioms particle_tripod_orthogonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
