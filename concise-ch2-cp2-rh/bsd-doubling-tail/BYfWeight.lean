import BYfSwing
import BDsDown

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

/-- The two neighbouring factors come from the difference between
    the comparisons at j and at j+1. No logarithm is chosen. -/
def BYfWeight (Q : X → X → Prop) (e o i y : X) : Prop :=
  ∃ d j p l u b q, IntrinsicSum Q e e d ∧ rpow_at Q e o d j p ∧
    IntrinsicSum Q j d l ∧ IntrinsicSum Q l e u ∧ am_mul Q e o u l y ∧
    IntrinsicSum Q p p b ∧ Within Q e o i b ∧ IntrinsicSum Q i e q ∧ Within Q e o p q

theorem byf_index (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (pow : rpow_at Q e o d j p) :
    Within Q e o j p := by
  refine rpow_induct pow (fun j p => Within Q e o j p) ?_ ?_
  · intro j p jo pe
    exact ⟨p,count_move w (count_one w) (am_rev pe),an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
  intro j l p b prev jp jl db
  have ep := be_pos w (bmo_count w (rc_succ (count_one w) two) prev) (bmo_live w (ri_two_live w two) prev)
  exact bds_harmonic_add w jp ep jl ((ri_double w two).mp db)

/-- All allowed weights on a finite prefix are bounded together.
    The admissible scale may vary with the endpoint. -/
theorem byf_finite (w : rw_marked Q e o f M D P) (ha : rc_count Q e o a) :
    ∃ b, rc_count Q e o b ∧ ∀ i y, Within Q e o i a → BYfWeight Q e o i y →
      rc_count Q e o y ∧ Within Q e o y b := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  obtain ⟨d,two⟩ := plus e e
  obtain ⟨q,aq⟩ := plus a e
  obtain ⟨l,ql⟩ := plus q d
  obtain ⟨u,lu⟩ := plus l e
  have hl := count_add w (rc_succ ha aq) (rc_succ he two) ql
  obtain ⟨b,hb,ul⟩ := cd_mul w (rc_succ hl lu) hl
  refine ⟨b,hb,?_⟩
  rintro i y ia ⟨t,j,p,g,h,s,r,tt,pow,jg,gh,hg,_,_,ir,pr⟩
  have jq := within_trans w (within_trans w (byf_index w tt pow) pr)
    (bds_harmonic_add w ia (bo_inside w) ir aq)
  have td : Within Q e o t d :=
    bds_harmonic_add w (bo_inside w) (bo_inside w) tt two
  have gl := bds_harmonic_add w jq td jg ql
  have hu := bds_harmonic_add w gl (bo_inside w) gh lu
  have hg' := count_add w (rpow_count pow) (rc_succ he tt) jg
  have hh := rc_succ hg' gh
  exact ⟨count_mul w hh hg' hg,bmo_mul w hh hl hu gl hg ul⟩

#print axioms BYfWeight
#print axioms byf_index
#print axioms byf_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
