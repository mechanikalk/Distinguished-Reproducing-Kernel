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

/-- Match the marked and unmarked counts to the same fixed grid. -/
theorem bsq_sum (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hp : CountPrime Q e o p) (grid : BUCount Q e o A B p N)
    (split : BGbSplit Q e o A B p l F) (read : BARead Q e o A B p F a s)
    (ae : IntrinsicSum Q a e d) :
    rc_count Q e o d ∧ IntrinsicSum Q d l N := by
  obtain ⟨_,_,_,N',other,_,be,dl,all,_⟩ := split
  obtain ⟨_,_,_,same⟩ := bu_count w hA hB hp
  have eq := am_trans (am_rev (same p N' am_refl all)) (same p N am_refl grid)
  obtain ⟨_,_,scan⟩ := id read
  exact ⟨rc_succ (count_read_counts w scan).2.1 ae,
    (ag_rows w am_refl am_refl eq).mp (bgb_refit w read ae other be dl)⟩

/-- Compare the two proposed integers on one common endpoint. -/
theorem bsq_dual (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (eight : BGbEight Q e m)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o)
    (ha : rc_count Q e o a)
    (upper : ∃ r, IntrinsicSum Q v v r ∧ ∃ s, IntrinsicSum Q r v s ∧ Within Q e o a s)
    (hb : rc_count Q e o b) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (first : BSqCheck Q e o m v a n F) (second : BSqCheck Q e o m v b n F) :
    SameRow Q a b := by
  have add := (an_group w).reversible.toProbeSum.total
  have out := bo_sum_data w (bo_sum_data w data)
  obtain ⟨x,nx⟩ := out.1 n hn nn
  obtain ⟨t,tri⟩ := (bo_sum_data w (bo_sum_data w (ba_ones w))).1 n hn nn
  obtain ⟨z,_,xx⟩ := cd_mul w hn hn
  obtain ⟨q,tt⟩ := add t t
  obtain ⟨ht,nt,_⟩ := bgb_triangle w hn nn xx tri tt
  obtain ⟨s,_,vt⟩ := cd_mul w hv ht
  obtain ⟨r,ax,_⟩ := am_total w (cd_axis w ha) x
  obtain ⟨d,bx,_⟩ := am_total w (cd_axis w hb) x
  obtain ⟨u,rs⟩ := add r s
  obtain ⟨l,ds⟩ := add d s
  have real := cd_axis w (bgb_size w eight).1
  obtain ⟨U,mu,_⟩ := am_total w real u
  obtain ⟨V,ml,_⟩ := am_total w real l
  exact bgb_lock w eight hv nv ha upper hb ht nt (out.2.1 n x hn nn nx) ax bx vt rs ds mu ml
    (first x t r s u U nx tri ax vt rs mu)
    (second x t d s l V nx tri bx vt ds ml)

#print axioms bsq_sum
#print axioms bsq_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
