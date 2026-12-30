import BPgAdd
import BPgPrime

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

/-- One pass adds one at each retained prime. At a rejected index
    all three entries vanish together. -/
theorem bpg_pass_change (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (norm : F e e) (ht : rc_count Q e o t)
    (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o (BFsKeep Q o (BPgPrime Q e o t) F)) n a)
    (last : BOTotal Q e o (BODiv Q e o
      (BFsKeep Q o (BPgPrime Q e o t) (BODiv Q e o F))) n b)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n x) :
    IntrinsicSum Q a x b := by
  have keep := bfs_keep w src (bpg_test w ht)
  have ones := bpg_unit w ht
  have next := bfs_keep w (bo_repeat_data w src) (bpg_test w ht)
  refine bpg_total_add w (bo_repeat_data w keep) (bo_repeat_data w ones)
    (bo_repeat_data w next) (bpg_div_add w keep ones next ?_) n a x b hn first unit last
  intro p u v z _ _ left mid right
  change BFsKeep Q o (BPgPrime Q e o t) (BAOnes Q e) p v at mid
  rcases left with ⟨yes,pu⟩|⟨no,uo⟩
  · have ve : SameRow Q v e := (mid.resolve_right (fun h => h.1 yes)).2
    have pz := (right.resolve_right (fun h => h.1 yes)).2
    have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact (ag_rows w am_refl ve am_refl).mpr
      (bo_prime w src norm (bo_more (bo_begin am_refl) oe) yes.1 pu pz)
  have vo := (mid.resolve_left (fun h => no h.1)).2
  have zo := (right.resolve_left (fun h => no h.1)).2
  exact (rc_add_zero w vo).mpr (am_trans uo (am_rev zo))

/-- At every depth the retained prime contribution changes by that
    depth times the same double total of the retained units. -/
theorem bpg_change (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (norm : F e e) (hi : rc_count Q e o i)
    (path : BORepeat Q e o F i G) (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o (BFsKeep Q o (BPgPrime Q e o t) F)) n a)
    (last : BOTotal Q e o (BODiv Q e o (BFsKeep Q o (BPgPrime Q e o t) G)) n b)
    (unit : BOTotal Q e o (BODiv Q e o (BPgUnit Q e o t)) n x)
    (prod : am_mul Q e o i x y) : IntrinsicSum Q a y b := by
  refine (path (fun j H => BORepeat Q e o F j H ∧ ∀ c z, rc_count Q e o j →
    BOTotal Q e o (BODiv Q e o (BFsKeep Q o (BPgPrime Q e o t) H)) n c →
    am_mul Q e o j x z → IntrinsicSum Q a z c) ?_ ?_).2 b y hi last prod
  · intro j jo
    refine ⟨bo_begin jo,?_⟩
    intro c z _ total jx
    have data := bo_sum_data w (bo_repeat_data w (bfs_keep w src (bpg_test w ht)))
    exact (rc_add_zero w ((am_zero w jx).mpr (.inl jo))).mpr (bk_same w data first total)
  rintro j k H ⟨prev,ih⟩ jk
  refine ⟨bo_more prev jk,?_⟩
  intro c z _ total kx
  obtain ⟨hj,data⟩ := bo_layer w src prev
  have sums := bo_sum_data w (bo_repeat_data w (bfs_keep w data (bpg_test w ht)))
  obtain ⟨d,old⟩ := bo_exists w sums (rc_null am_refl) hn
  obtain ⟨v,jx,_⟩ := am_total w (cd_axis w hj) x
  exact az_rotate w (ih d v hj old jx) (ad_right w (an_group w) jk jx am_one_left kx)
    (bpg_pass_change w data (bk_unit w norm prev) ht hn old total unit)

#print axioms bpg_pass_change
#print axioms bpg_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
