import BPzRun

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

/-- Divide the finite estimate at twice the magnification by two
    once its one fixed initial cost is covered. -/
theorem bpz_lower (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (bound : BPzBound Q e o G) : BPzSmall Q e o G := by
  intro k hk nk
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨j,hj,pk⟩ := cd_mul w hp hk
  obtain ⟨c,hc,run⟩ := bpz_run w data bound hj (aq_live w pk (ri_two_live w two) nk)
  refine ⟨c,hc,?_⟩
  intro n l u x y hn _ cn hl nl cover scan ku ln
  have hu : rc_count Q e o u := by
    refine scan (fun _ v => rc_count Q e o v) (fun _ _ _ vo => rc_null vo) ?_
    intro i d t v hi ht id' step
    obtain ⟨_,_,size,add⟩ := step.resolve_right (fun no => no.1 (cd_zero w (rc_succ hi id') am_refl))
    exact count_add w ht size.1 add
  obtain ⟨z,_,ju⟩ := cd_mul w hj hu
  obtain ⟨t,_,lc⟩ := cd_mul w hl hc
  obtain ⟨s,ty⟩ := plus t y
  obtain ⟨r,yy⟩ := plus y y
  exact be_order w hp (ri_two_live w two) (count_mul w hk hu ku) (count_mul w hl hn ln)
    (bhc_assoc w pk ku ju) ((ri_double w two).mpr yy)
    (within_trans w (run n hn l u z t y s hl nl cover scan ju lc ln ty)
      (bds_harmonic_add w (be_mono w hl cn lc ln) (bo_inside w) ty yy))

#print axioms bpz_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
