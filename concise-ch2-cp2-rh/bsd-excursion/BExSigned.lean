import BSgReturn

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

/-- Use the actual signed multiplier throughout. The fading test itself
    only quantifies over strictly positive magnifications. -/
theorem bex_signed (w : rw_marked Q e o f M D P) (hj : Whole Q e o j)
    (thin : BOThin Q e o G) :
    ∃ b, rc_count Q e o b ∧ ∀ n v x s, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → BOTotal Q e o G n v → am_mul Q e o j v x →
      am_mul Q e o n n s → Box Q e o x s := by
  rcases hs_row_cases w j o with jo|nj
  · refine ⟨o,rc_null am_refl,?_⟩
    intro n v x s hn _ _ _ jv nn
    exact ⟨o,rc_null am_refl,⟨s,count_mul w hn hn nn,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) s).1⟩,
      .inl ((am_zero w jv).mpr (.inl jo))⟩
  rcases hj with hj|⟨m,hm,mj⟩
  · exact thin j hj nj
  have nm := fun mo => nj ((rc_add_zero w mo).mp (an_swap w mj))
  obtain ⟨b,hb,late⟩ := thin m hm nm
  refine ⟨b,hb,?_⟩
  intro n v x s hn nn bn total jv sq
  obtain ⟨a,mv,_⟩ := am_total w (cd_axis w hm) v
  exact be_neg w (ad_right w (an_group w) mj mv jv am_zero_left) (late n v a s hn nn bn total mv sq)

/-- A head below minus twice the square and a full total at least
    minus the square force a strict excess on the complementary tail. -/
theorem bex_excess (w : rw_marked Q e o f M D P) (hy : Whole Q e o y)
    (hs : rc_count Q e o s) (xy : IntrinsicSum Q x y z) (ss : IntrinsicSum Q s s d)
    (xd : IntrinsicSum Q x d q) (low : Smaller Q e o q o) (zs : IntrinsicSum Q z s t) (ot : Within Q e o o t) :
    Smaller Q e o s y := by
  have grp := an_group w
  refine (bds_bound w hy hs).resolve_right ?_
  intro ys
  obtain ⟨b,yb⟩ := grp.reversible.toProbeSum.total y s
  have bd := bds_harmonic_add w ys (bo_inside w) yb ss
  exact read_no_back w low (within_trans w ot
    (bds_harmonic_add w (bo_inside w) bd (az_rotate w xy yb zs) xd))

#print axioms bex_signed
#print axioms bex_excess
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
