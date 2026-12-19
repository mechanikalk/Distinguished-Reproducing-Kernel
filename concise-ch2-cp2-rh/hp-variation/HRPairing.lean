import HRBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a a' b m m' n s z z' : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {φ ψ ρ σ : α → X}

theorem hr_pair_total (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (φ ψ : α → X) : ∃ m, HRPair Q e o F φ ψ m := by
  refine index_total (u':=fun i => ap_value Q e o (φ i) (ψ i)) w idx ?_
  intro i _
  obtain ⟨m,pair,_⟩ := ap_total w (φ i) (ψ i)
  exact ⟨m,pair⟩

theorem hr_pair_same (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (val1 : HRPair Q e o F φ ψ m) (val2 : HRPair Q e o F φ ψ n) : SameRow Q m n :=
  index_single (u':=fun i => ap_value Q e o (φ i) (ψ i)) w idx
    (fun _ _ _ _ left right => ap_unique w left right) val1 val2

/-- With a blank source the two original summands give the test value. -/
theorem hr_strip (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (test : HRTest Q e o F z (fun _ => o) φ ρ ψ σ s) :
    ∃ a m b, HRPair Q e o F ρ σ a ∧ HRPair Q e o F φ ψ m ∧
      am_mul Q e o z m b ∧ IntrinsicSum Q a b s := by
  obtain ⟨a,m,b,n,t,pa,pm,zb,pn,ab,tn⟩ := test
  have no := hr_pair_same w idx pn (hr_zero_pair w idx ψ)
  exact ⟨a,m,b,pa,pm,zb,(ag_rows w am_refl am_refl ((rc_add_zero w no).mp tn)).mp ab⟩

/-- Reverse both pairings and conjugate the coefficient in the same sum. -/
theorem hr_reverse (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (rz' : Aligned Q e z') (star : am_star Q e o z z')
    (pa : HRPair Q e o F ρ σ a) (pa' : HRPair Q e o F σ ρ a')
    (pm : HRPair Q e o F φ ψ m) (pm' : HRPair Q e o F ψ φ m')
    (zb : am_mul Q e o z m' b) (add : IntrinsicSum Q a' b s) :
    ∃ u r, am_mul Q e o z' m u ∧ IntrinsicSum Q a u r ∧ am_star Q e o s r := by
  have aa := hp_reverse (φ:=σ) (ψ:=ρ) w idx pa' pa
  have mm := hp_reverse (φ:=ψ) (ψ:=φ) w idx pm' pm
  obtain ⟨u,zu,_⟩ := am_total w rz' m
  obtain ⟨r,au⟩ := (an_group w).reversible.toProbeSum.total a u
  exact ⟨u,r,zu,au,ap_star_add w aa (ac_star_product w star mm zb zu) add au⟩

#print axioms hr_pair_total
#print axioms hr_pair_same
#print axioms hr_strip
#print axioms hr_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
