import BXdAll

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

/-- At least twice as many survivors as losses. The quantities here are
    tested against the count from the period scan. -/
def BXdDense (Q : X → X → Prop) (e o t m : X) : Prop :=
  ∃ d a, rc_count Q e o d ∧ IntrinsicSum Q m d t ∧ IntrinsicSum Q d d a ∧ Within Q e o a m

/-- Write t=m+d. Then d(r+1) is at most m*q when r+1 is at most 2q.
    One more copy of m pays for the early endpoints. -/
theorem bxd_room (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hr : rc_count Q e o r)
    (dense : BXdDense Q e o t m) (hq : rc_count Q e o q)
    (qg : IntrinsicSum Q q e g) (re : IntrinsicSum Q r e i) (qq : IntrinsicSum Q q q j)
    (room : Within Q e o i j) (mg : am_mul Q e o m g l)
    (tr : am_mul Q e o t r x) (mr : am_mul Q e o m r y)
    (xt : IntrinsicSum Q x t u) (yl : IntrinsicSum Q y l v) : Within Q e o u v := by
  obtain ⟨d,a,hd,md,dd,am⟩ := dense
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨c,_,dr⟩ := cd_mul w hd hr
  obtain ⟨b,_,mq⟩ := cd_mul w hm hq
  obtain ⟨z,_,di⟩ := cd_mul w hd (rc_succ hr re)
  obtain ⟨p,_,dj⟩ := cd_mul w hd (count_add w hq hq qq)
  obtain ⟨h,_,dq⟩ := cd_mul w hd hq
  have dij := be_mono w hd room di dj
  have hh := ag_distrib w qq dq dq dj
  obtain ⟨A,_,aq⟩ := cd_mul w (count_add w hd hd dd) hq
  have Ap := grp.single (ad_right w grp dd dq dq aq) hh
  have pb := be_mono w hq am
    (aq_comm w (am_move w aq am_refl am_refl Ap) (cd_axis w hq))
    (aq_comm w mq (cd_axis w hq))
  have cd := ag_distrib w re dr (am_one_right w (cd_axis w hd)) di
  have bm := ag_distrib w qg mq (am_one_right w (cd_axis w hm)) mg
  obtain ⟨E,ym⟩ := plus y m
  have Ez := bp_grid w (ad_right w grp md mr dr tr) md xt ym cd
  have Em := defect_assoc w ym (an_swap w bm) yl
  exact bds_harmonic_add w (bo_inside w) (within_trans w dij pb) Ez Em

/-- A successful test needs only one period at this endpoint. -/
def BXdHit (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (k n : X) : Prop :=
  ∃ t m v, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ ¬ SameRow Q t e ∧ Within Q e o t n ∧
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧ BXdDense Q e o t m ∧
    BOTotal Q e o (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) n v ∧ BEBox Q e o k e n v

def BXdSome (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ k, rc_count Q e o k → ¬ SameRow Q k o →
    ∃ b, rc_count Q e o b ∧ ∀ n, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n → BXdHit Q e o F k n

#print axioms BXdDense
#print axioms bxd_room
#print axioms BXdHit
#print axioms BXdSome
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
