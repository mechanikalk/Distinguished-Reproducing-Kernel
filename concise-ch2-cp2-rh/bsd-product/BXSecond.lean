import BXUnique
import BXRule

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


/-- At the reference selected by the exchange, compare the two
    readings of index four. Keep even the first step in view. -/
def BXSecond (Q : X → X → Prop) (e o c n j z : X) : Prop :=
  BXProduct Q e o c n o ∧ BXProduct Q e o c j o ∧
  (∃ u h, BQRepeat Q e o n z n u h) ∧
  (∀ a b, BQRepeat Q e o n z e a b → SameRow Q a o) ∧
  ∀ u h, BQRepeat Q e o n z n u h →
    IntrinsicSum Q n u o ∧ ¬ SameRow Q u o ∧ ¬ BXProduct Q e o c j u

theorem bx_second (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (en : IntrinsicSum Q e n q) (nn : am_mul Q e o n n j)
    (qz : IntrinsicSum Q q z o) (bad : BQCritical Q e o n c)
    (rule : BXRule Q e o c (BXProduct Q e o c)) :
    BXSecond Q e o c n j z := by
  have rn := cd_axis w prime.1
  have rz := az_diff_axis w (an_sum_axis w am_unit rn en) (am_null w) qz
  have grp := an_group w
  obtain ⟨r,nz⟩ := grp.reversible.toProbeSum.total n z
  have re := an_swap w (az_rotate w en nz qz)
  obtain ⟨a,b,first⟩ := norm_step_total w rz rn e e
  have ao := continuant_first w first nz re
  obtain ⟨u,h,next⟩ := norm_step_total w rz rn a b
  have nu := an_swap w (continuant w nz re first next (am_one_right w rn) am_zero_left)
  have one : BQRepeat Q e o n z e a b := fun _ start step =>
    step o e e e a b (start o am_refl) (grp.reversible.toProbeSum.zero (ra_origin w) e).1 first
  have second : BQRepeat Q e o n z n u h := fun S start step =>
    step e n a b u h (one S start step) two next
  have blank := (rule.2 n prime).1 bad
  have no := blank e e n o (bx_start am_refl am_refl) (am_one_right w rn) am_refl
  refine ⟨no,blank n o j o no nn am_refl,⟨u,h,second⟩,?_,?_⟩
  · intro v l walk
    exact am_trans (bx_repeat_unique w walk one am_refl am_refl am_refl).1 ao
  intro v l walk
  have uv := (bx_repeat_unique w second walk am_refl am_refl am_refl).1
  have nv := (ag_rows w am_refl uv am_refl).mp nu
  have live : ¬ SameRow Q v o := fun vo => prime.2.1 ((rc_add_zero w vo).mp nv)
  exact ⟨nv,live,fun prod => live (bx_blank w prod prime bad ⟨n,prime.1,nn⟩)⟩

#print axioms BXSecond
#print axioms bx_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
