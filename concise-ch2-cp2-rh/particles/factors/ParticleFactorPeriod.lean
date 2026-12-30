import ParticleFactorInverse
import ParticleFactorTest

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Three steps negate every point. This uses only the two isometries
    whose outputs add to the input, before any test of a product. -/
theorem particle_factor_three (w : rw_marked Q e o f M D₀ P)
    (cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y)
    (xy : R' x y) (yz : R' y z) (zi : R' z i) :
    IntrinsicSum Q x i o := by
  have law := an_group w
  obtain ⟨d,xi⟩ := law.reversible.toProbeSum.total x i
  have zd := az_rotate w (an_swap w (cycle x y z xy yz)) xi (cycle y z i yz zi)
  have zero := law.cancel zd (law.reversible.toProbeSum.zero (ra_origin w) z).2 am_refl
  exact (ag_rows w am_refl am_refl zero).mp xi

/-- The second iterate cannot fix a live point. Otherwise its first
    image would equal both twice the input and its negative. -/
theorem particle_factor_second (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sum : IntrinsicSum Q x z y) (neg : IntrinsicSum Q x i o)
    (yi : SameRow Q y i) (xz : SameRow Q x z) : SameRow Q x o := by
  have xx := (ag_rows w am_refl (am_rev xz) am_refl).mp sum
  have ry := (ri_double w two).mpr xx
  have rt := an_sum_axis w (ad_axis w ry) am_unit three
  obtain ⟨k,tk,_⟩ := am_total w rt x
  have yx := ad_right w (an_group w) three ry am_one_left tk
  have ko := (an_group w).single ((ag_rows w yi am_refl am_refl).mp yx) (an_swap w neg)
  rcases (am_zero w tk).mp ko with to'|xo
  · exact False.elim (roc_live w (rc_succ (count_one w) two) three to')
  exact xo

theorem particle_factor_period (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (test : SplitMotion Q K H' R') :
    ∀ x y z i j l m, R' x y → R' y z → R' z i → R' i j → R' j l → R' l m →
      IntrinsicSum Q x i o ∧ SameRow Q x m ∧
        ((¬ SameRow Q x o) → (¬ SameRow Q x y) ∧ (¬ SameRow Q x z) ∧
          (¬ SameRow Q x i) ∧ (¬ SameRow Q x j) ∧ ¬ SameRow Q x l) := by
  obtain ⟨ck,_,S',dk,back⟩ := test
  have inv := particle_factor_inverse w kc lp ck dk back
  have cycle : ∀ x y z, R' x y → R' y z → IntrinsicSum Q x z y :=
    fun x y z xy yz => an_swap w (back y z x yz ((inv x y).mp xy))
  intro x y z i j l m xy yz zi ij jl lm
  have xi := particle_factor_three w cycle xy yz zi
  have im := particle_factor_three w cycle ij jl lm
  have xm := an_unique w (an_swap w xi) im
  have next : ∀ {x y u v}, R' x y → R' u v → SameRow Q x u → SameRow Q y v := by
    intro x y u v xy uv xu
    exact (hs_action_linear w kc lp ck).2.1
      (ck.respects ((hs_point_rows w kc lp x u).2.mp xu) am_refl xy) uv
  refine ⟨xi,xm,?_⟩
  intro live
  have line := cycle x y z xy yz
  have second : ¬ SameRow Q x z := fun xz =>
    live (particle_factor_second w two three line xi (next xy zi xz) xz)
  have first : ¬ SameRow Q x y := fun eq => second (am_trans eq (next xy yz eq))
  exact ⟨first,second,fun eq => live ((an_fixed w xi).mp eq),
    fun eq => second (am_trans xm (am_rev (next yz lm (next xy jl eq)))),
    fun eq => first (am_trans xm (am_rev (next xy lm eq)))⟩

#print axioms particle_factor_three
#print axioms particle_factor_second
#print axioms particle_factor_period
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
