import BranchSpanMinimum

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- The first full level large enough for a given count is
    determined up to row agreement. This includes zero and one,
    for which no split is necessary. -/
theorem branch_span_depth (w : rw_marked Q e o f M D P) :
    let depth := fun t l r => rc_count Q e o r ∧
      ∀ i b, rpow_at Q e o t i b → (¬ ro_less Q e o b l ↔ ¬ ro_less Q e o i r)
    ∀ t l d z, IntrinsicSum Q e e t → rc_count Q e o l → rpow_at Q e o t d z →
      ¬ ro_less Q e o z l →
      ∃ r, depth t l r ∧ ¬ ro_less Q e o d r ∧ ∀ q, depth t l q → SameRow Q r q := by
  intro depth
  intro t l d z two hl count big
  have ht := an_sum_axis w am_unit am_unit two
  let B := fun i => ∃ b, rpow_at Q e o t i b ∧ ¬ ro_less Q e o b l
  have test (i b : X) (power : rpow_at Q e o t i b) : B i ↔ ¬ ro_less Q e o b l := by
    refine ⟨?_,fun hi => ⟨b,power,hi⟩⟩
    rintro ⟨c,other,high⟩ low
    exact high (ro_lt_rows w low (rpow_congr w power other am_refl am_refl) am_refl)
  have dec (i : X) (hi : rc_count Q e o i) : B i ∨ ¬ B i := by
    obtain ⟨b,_,power,_⟩ := rpow_total w ht hi
    have hb := (branch_power_cancel w two power).1
    rcases ro_total w (rc_self w hb) (rc_self w hl) with same|low|high
    · exact .inl ⟨b,power,fun lt => ro_strict w lt same⟩
    · exact .inr (fun hit => (test i b power).mp hit low)
    exact .inl ⟨b,power,fun lt => ro_strict w (ro_trans w lt high) am_refl⟩
  have grow (i j : X) (_ : rc_count Q e o i) (hj : rc_count Q e o j)
      (le : ¬ ro_less Q e o j i) (hit : B i) : B j := by
    obtain ⟨b,power,big⟩ := hit
    obtain ⟨c,_,other,_⟩ := rpow_total w ht hj
    refine ⟨c,other,?_⟩
    intro low
    have hb := (branch_power_cancel w two power).1
    rcases ro_total w (rc_self w hb) (rc_self w hl) with same|lt|gt
    · exact le ((branch_depth_order w t j c i b two other power).mpr
        (ro_lt_rows w low am_refl (am_rev same)))
    · exact big lt
    exact le ((branch_depth_order w t j c i b two other power).mpr (ro_trans w low gt))
  obtain ⟨r,hr,dr,law,unique⟩ :=
    branch_span_least w B dec grow d (rpow_count count) ⟨z,count,big⟩
  refine ⟨r,⟨hr,fun i b p => (test i b p).symm.trans (law i (rpow_count p))⟩,dr,?_⟩
  intro q other
  refine unique q other.1 ?_
  intro i hi
  obtain ⟨b,_,power,_⟩ := rpow_total w ht hi
  exact (test i b power).trans (other.2 i b power)

#print axioms branch_span_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
