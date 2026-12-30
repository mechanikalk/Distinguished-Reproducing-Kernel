import BLoLower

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


/-- The timing constraint already holds for one signed deletion,
    even with no claim about incidence or grid calibration. -/
theorem blo_limit (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ni : ¬ SameRow Q i o) (eight : BGbEight Q e m)
    (hp : CountPrime Q e o p) (hf : rc_count Q e o g) (fe : IntrinsicSum Q g e p)
    (fy : rpow_at Q e o g i q) (pv : rpow_at Q e o p j v)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (pass : BSqAt Q e o A B m q v e p n s F G) :
    ∀ t d l k, BOTotal Q e o (BAOnes Q e) n t →
      am_mul Q e o m g d → am_mul Q e o m t l → IntrinsicSum Q t l k → Within Q e o d k := by
  intro t d l k tri mg mt tl
  obtain ⟨a,c,b,u,⟨_,_,read⟩,ae,ce,bq,obs⟩ := pass
  have hb := rc_succ (rc_succ (count_read_counts w read).2.1 ae) ce
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have out := bo_repeat_data w (bfs_keep w data (bfs_neg (bfs_inside w hp.1)))
  have totals := bo_sum_data w (bo_sum_data w out)
  obtain ⟨x,nx⟩ := totals.1 n hn nn
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,tt⟩ := plus t t
  obtain ⟨_,_,sq⟩ := cd_mul w hn hn
  obtain ⟨ht,nt,_⟩ := bgb_triangle w hn nn sq tri tt
  obtain ⟨y,ux,_⟩ := am_total w (cd_axis w (count_mul w hb (bmo_count w hf fy) bq)) x
  obtain ⟨z,_,vt⟩ := cd_mul w (bmo_count w hp.1 pv) ht
  obtain ⟨r,yz⟩ := plus y z
  obtain ⟨s',mr,_⟩ := am_total w (cd_axis w (bgb_size w eight).1) r
  obtain ⟨_,_,hw,gw,lt⟩ := blo_multiple w hf fe ni fy pv hb bq
    (totals.2.1 n x hn nn nx) ht ux vt yz
  exact blo_lower w eight hf ht nt hw gw lt mr (obs x t y z r s' nx tri ux vt yz mr) mg mt tl

#print axioms blo_limit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
