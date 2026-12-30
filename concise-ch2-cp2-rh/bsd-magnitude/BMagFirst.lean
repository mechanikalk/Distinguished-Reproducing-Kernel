import BLfReturn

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

/-- Every scanned index is at least one, so the sum of the cleared
    reciprocal terms fits under the cleared sum of the raw terms. -/
theorem bmag_first (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o → G i a → rc_count Q e o a)
    (hv : BOData Q e o V) (hl : rc_count Q e o l)
    (rule : ∀ i y, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i n →
      V i y → rc_count Q e o y ∧ ∃ a, G i a ∧ ∀ b, am_mul Q e o l a b → am_mul Q e o i y b)
    (hn : rc_count Q e o n) (raw : BOScan Q e o G o n a)
    (scan : BOScan Q e o V o n v) (la : am_mul Q e o l a b) :
    Within Q e o v b := by
  refine rc_induct hn (fun i => ∀ x z u, Within Q e o i n →
    BOScan Q e o G o i x → BOScan Q e o V o i z → am_mul Q e o l x u →
    Within Q e o z u) ?_ ?_ a v b (bo_inside w) raw scan la
  · intro i io x z u _ left right lx
    have uo := (am_zero w lx).mpr (.inr (bk_empty w io left))
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (bk_empty w io right) (am_rev uo))⟩
  intro j i hj ih ji x z u lim left right lx
  have hi := rc_succ hj ji
  have ni := roc_live w hj ji
  obtain ⟨p,prior⟩ := bo_exists w data (rc_null am_refl) hj
  obtain ⟨q,prev⟩ := bo_exists w hv (rc_null am_refl) hj
  obtain ⟨s,lp,_⟩ := am_total w (cd_axis w hl) p
  have qs := ih p q s (within_trans w ⟨e,count_one w,ji⟩ lim) prior prev lp
  obtain ⟨y,iy⟩ := hv.1 i hi ni
  obtain ⟨hy,g,ig,eq⟩ := rule i y hi ni lim iy
  obtain ⟨r,_,lg⟩ := cd_mul w hl (pos i g hi ni ig)
  have yr := be_mono w hy (be_pos w hi ni) (am_one_right w (cd_axis w hy))
    (aq_comm w (eq r lg) (cd_axis w hy))
  exact bds_harmonic_add w qs yr (bk_next w hv hj ji prev iy right)
    (ag_distrib w (bk_next w data hj ji prior ig left) lp lg lx)

#print axioms bmag_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
