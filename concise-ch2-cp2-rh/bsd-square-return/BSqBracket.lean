import BSqBase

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

/-- Bracket each positive endpoint by the next power of two.
    The upper bound is the sum of two copies of the endpoint. -/
theorem bsq_bracket (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (hc : rc_count Q e o c) :
    ∀ d, IntrinsicSum Q c e d → ∃ k n t, rpow_at Q e o a k n ∧
      Within Q e o d n ∧ IntrinsicSum Q d d t ∧ Within Q e o n t := by
  have plus := (an_group w).reversible.toProbeSum.total
  have he := count_one w
  have ha := rc_succ he two
  refine rc_induct hc (fun x => ∀ d, IntrinsicSum Q x e d →
    ∃ k n t, rpow_at Q e o a k n ∧ Within Q e o d n ∧
      IntrinsicSum Q d d t ∧ Within Q e o n t) ?_ ?_
  · intro x xo d xd
    have ed := (rc_add_zero w xo).mp (an_swap w xd)
    exact ⟨o,e,a,rpow_zero (cd_axis w ha),
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev ed)⟩,
      (ag_rows w ed ed am_refl).mp two,⟨e,he,two⟩⟩
  intro x b hx ih xb d bd
  obtain ⟨k,n,t,power,bn,bb,nt⟩ := ih b xb
  obtain ⟨v,dd⟩ := plus d d
  have hn := bmo_count w ha power
  have back : Within Q e o b d := ⟨e,he,bd⟩
  rcases bds_bound w (.inl hn) (rc_succ hx xb) with lt|nb
  · exact ⟨k,n,v,power,bcv_less w lt bd,dd,
      within_trans w nt (bds_harmonic_add w back back bb dd)⟩
  obtain ⟨j,kj⟩ := plus k e
  obtain ⟨u,nn⟩ := plus n n
  have nd := within_trans w nb back
  exact ⟨j,u,v,(rpow_step w power kj).mpr ((ri_double w two).mpr nn),
    bds_harmonic_add w bn (be_pos w hn (bmo_live w (ri_two_live w two) power)) bd nn,
    dd,bds_harmonic_add w nd nd nn dd⟩

#print axioms bsq_bracket
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
