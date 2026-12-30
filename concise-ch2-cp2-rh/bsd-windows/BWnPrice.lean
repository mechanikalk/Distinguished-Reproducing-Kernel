import BWnRoot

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

/-- At spacing i the entire first sum is the original sum through
    the quotient. The sign and endpoint are both retained. -/
theorem bwn_price (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hc : rc_count Q e o c) (hb : rc_count Q e o b)
    (early : ∀ j v x, rc_count Q e o j → Within Q e o j b → BOScan Q e o F o j v →
      am_mul Q e o k v x → Box Q e o x c)
    (late : ∀ j r v x y, rc_count Q e o j → ¬ SameRow Q j o → Within Q e o b j →
      BWnRoot Q e o j r → BOScan Q e o F o j v → am_mul Q e o k v x →
      am_mul Q e o j r y → Box Q e o x y)
    (cost : BWnCost Q e o n i u) (ua : am_mul Q e o u e a) (ac : IntrinsicSum Q a c y) :
    rc_count Q e o y ∧ ∀ v x, BOScan Q e o (BKStride Q e o F i) o n v →
      am_mul Q e o k v x → Box Q e o x y := by
  obtain ⟨j,r,t,div,root,jr⟩ := cost
  have hu := count_mul w div.1 root.1 jr
  have ha := count_mul w hu (count_one w) ua
  refine ⟨count_add w ha hc ac,?_⟩
  intro v x read kv
  have src := bk_stride w data hi ni
  obtain ⟨_,total⟩ := bo_exists w (bo_sum_data w src) (rc_null am_refl) hn
  obtain ⟨_,q,_,_,_,_,_,_,_,_,_,_,actual,_,_,_,_,_,first,stride,_⟩ :=
    bk_interpolate w data hi ni hn total
  obtain ⟨d,scan⟩ := bo_exists w data (rc_null am_refl) div.1
  have dv := am_trans (bo_prefix w am_refl (fun i j h k hi ni _ =>
    data.2.2 i j h k hi ni) scan first (residue_unique w hi div actual).1) (bk_same w src stride read)
  have hit := ba_fold_move w scan dv
  rcases bds_bound w (.inl div.1) hb with bj|jb
  · obtain ⟨l,hl,nl,bl⟩ := bj
    have nj : ¬ SameRow Q j o := fun jo => nl (ro_proper w (roc_nonnegative w hb)
      (roc_nonnegative w hl) ((ag_rows w am_refl am_refl jo).mp bl)).2
    have ja := am_move w jr am_refl am_refl
      (am_congr w (am_one_right w (cd_axis w hu)) ua am_refl am_refl)
    exact be_extent w ⟨c,hc,ac⟩ (late j r v x a div.1 nj ⟨l,hl,bl⟩ root hit kv ja)
  exact be_extent w ⟨a,ha,an_swap w ac⟩ (early j v x div.1 jb hit kv)

#print axioms bwn_price
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
