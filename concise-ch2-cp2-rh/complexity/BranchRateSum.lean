import BranchRateSharp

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

/-- Adding two adequate allowances produces room for the
    corresponding doubled count on both axes. -/
theorem branch_rate_sum (w : rw_marked Q e o f M D P) :
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    ∀ (B : X → X → X → Prop) n b d, rc_count Q e o b → IntrinsicSum Q b b d →
      room (B n) b b → room (combinedBudget B B n) d d := by
  intro room combinedBudget
  intro B n b d hb twice
  rintro ⟨k,h,hk,hh,allowed,large,wide⟩
  have bound (i j : X) (hi : rc_count Q e o i) (ij : IntrinsicSum Q i i j)
      (fitsB : ¬ ro_less Q e o i b) : ¬ ro_less Q e o j d := by
    obtain ⟨u,bu⟩ := (an_group w).reversible.toProbeSum.total b i
    rcases ro_total w (rc_self w hb) (rc_self w hi) with eq|lt|gt
    · have dj := (an_group w).single ((ag_rows w eq eq am_refl).mp twice) ij
      exact fun low => ro_strict w low (am_rev dj)
    · have first := (branch_shift w hi ij hb (an_swap w bu)).mp lt
      exact fun low => fitsB ((branch_shift w hb twice hi bu).mpr (ro_trans w first low))
    exact (fitsB gt).elim
  obtain ⟨x,kx⟩ := (an_group w).reversible.toProbeSum.total k k
  obtain ⟨y,hy⟩ := (an_group w).reversible.toProbeSum.total h h
  exact ⟨x,y,branch_add w hk hk kx,branch_add w hh hh hy,
    ⟨k,h,k,h,hk,hh,hk,hh,allowed,allowed,kx,hy⟩,bound k x hk kx large,bound h y hh hy wide⟩

#print axioms branch_rate_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
