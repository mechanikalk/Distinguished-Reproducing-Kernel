import BHqReturn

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

theorem bpg_cancel (w : rw_marked Q e o f M D P)
    (ax : IntrinsicSum Q a x u) (ay : IntrinsicSum Q a y v)
    (uv : Within Q e o u v) : Within Q e o x y :=
  be_skip w (an_swap w ax) (an_swap w ay) uv

/-- When each pair of entries supplies at least one unit, the sum
    of their scans supplies at least the common endpoint. -/
theorem bpg_cover_sum (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G)
    (cover : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → IntrinsicSum Q x y z → Within Q e o e z)
    (hn : rc_count Q e o n) (first : BOScan Q e o F o n x)
    (last : BOScan Q e o G o n y) (xy : IntrinsicSum Q x y z) : Within Q e o n z := by
  have plus := (an_group w).reversible.toProbeSum.total
  refine rc_induct hn (fun i => ∀ x y z, BOScan Q e o F o i x → BOScan Q e o G o i y →
    IntrinsicSum Q x y z → Within Q e o i z) ?_ ?_ x y z first last xy
  · intro i io x y z left right xy
    have xi := am_trans (bk_empty w io left) (am_rev io)
    exact ⟨y,rc_null (bk_empty w io right),(ag_rows w xi am_refl am_refl).mp xy⟩
  intro a b ha ih ab x y z left right xy
  have hb := rc_succ ha ab
  have nb := roc_live w ha ab
  obtain ⟨p,old⟩ := bo_exists w src (rc_null am_refl) ha
  obtain ⟨q,prev⟩ := bo_exists w mid (rc_null am_refl) ha
  obtain ⟨r,pq⟩ := plus p q
  obtain ⟨u,fu⟩ := src.1 b hb nb
  obtain ⟨v,gv⟩ := mid.1 b hb nb
  obtain ⟨s,uv⟩ := plus u v
  have pu := bk_next w src ha ab old fu left
  have qv := bk_next w mid ha ab prev gv right
  exact bds_harmonic_add w (ih p q r old prev pq) (cover b u v s hb nb fu gv uv)
    ab (bp_grid w pu qv xy pq uv)

/-- Double the joint lower bound and cancel the endpoint once the
    second scan uses at most half of it. -/
theorem bpg_cover (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (mid : BOData Q e o G)
    (cover : ∀ n x y z, rc_count Q e o n → ¬ SameRow Q n o →
      F n x → G n y → IntrinsicSum Q x y z → Within Q e o e z)
    (hn : rc_count Q e o n) (first : BOScan Q e o F o n x)
    (last : BOScan Q e o G o n y) (two : IntrinsicSum Q e e k)
    (bound : am_mul Q e o k y t) (small : Within Q e o t n)
    (xx : IntrinsicSum Q x x z) : Within Q e o n z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨r,xy⟩ := plus x y
  have nr := bpg_cover_sum w src mid cover hn first last xy
  obtain ⟨s,rr⟩ := plus r r
  obtain ⟨u,nn⟩ := plus n n
  obtain ⟨v,nz⟩ := plus n z
  have zt := bp_grid w xy xy rr xx ((ri_double w two).mp bound)
  exact bpg_cancel w nn nz (within_trans w (bds_harmonic_add w nr nr nn rr)
    (bds_harmonic_add w small (bo_inside w) (an_swap w zt) nz))

#print axioms bpg_cancel
#print axioms bpg_cover_sum
#print axioms bpg_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
