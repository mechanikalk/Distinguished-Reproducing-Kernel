import AbcFoldRecord

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f E b U V p j A B : X}

/-- For a prime meeting E, removing the radical shifts its entire
    power divisibility test by one step, including the zero exponent. -/
theorem abc_fold_peel (w : rw_marked Q e o f M D P)
    (hE : rc_count Q e o E) (nE : ¬ SameRow Q E o) (rad : AbcRadical Q e o E b)
    (hU : rc_count Q e o U) (bU : am_mul Q e o b U E)
    (hp : CountPrime Q e o p) (pE : CountDvd Q e o p E)
    (pj : rpow_at Q e o p j A) (pP : am_mul Q e o p A B) :
    CountDvd Q e o A U ↔ CountDvd Q e o B E := by
  have nU : ¬ SameRow Q U o := fun uo => nE ((am_zero w bU).mpr (.inr uo))
  have hit := (((abc_radical_iff w hE nE).mp rad).2.2 p hp).1 pE
  obtain ⟨i,ti⟩ := tally_exists w (hit_weight w p) hU nU
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,ik⟩ := plus i e
  obtain ⟨l,jl⟩ := plus j e
  have tk := tally_product w hit ti bU (an_swap w ik)
  have left := multiplicity_power_test w hp ti pj
  have right := multiplicity_power_test w hp tk (rpow_succ pj jl pP)
  constructor
  · intro AU
    obtain ⟨g,hg,jg⟩ := left.mp AU
    exact right.mpr ⟨g,hg,an_swap w ((rc_add_step w jl (an_swap w jg)).mpr ik)⟩
  intro BE
  obtain ⟨g,hg,lg⟩ := right.mp BE
  obtain ⟨m,gj⟩ := plus g j
  have mk := (rc_add_step w jl gj).mp (an_swap w lg)
  exact left.mpr ⟨g,hg,(ag_rows w am_refl am_refl (rc_injective w mk ik am_refl)).mp
    (an_swap w gj)⟩

/-- Positive prime powers determine a positive count up to rows.
    At a zero multiplicity the required comparison already holds. -/
theorem abc_fold_power_unique (w : rw_marked Q e o f M D P)
    (hU : rc_count Q e o U) (nU : ¬ SameRow Q U o)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o)
    (test : ∀ p j A, CountPrime Q e o p → (¬ SameRow Q j o) → rpow_at Q e o p j A →
      (CountDvd Q e o A U ↔ CountDvd Q e o A V)) : SameRow Q U V := by
  have order {x y : X} (pass : ∀ p j A, CountPrime Q e o p → (¬ SameRow Q j o) →
      rpow_at Q e o p j A → CountDvd Q e o A x → CountDvd Q e o A y) :
      MultiplicityOrder Q e o x y := by
    intro p j k hp tj tk
    rcases hs_row_cases w j o with jo|nj
    · exact ⟨k,tally_output w (hit_weight w p) tk,an_swap w ((rc_add_zero w jo).mpr am_refl)⟩
    obtain ⟨A,pj,Ax⟩ := (multiplicity_greatest w hp tj).1
    exact (multiplicity_greatest w hp tk).2 j A pj (pass p j A hp nj pj Ax)
  exact cd_antisymm w
    ((multiplicity_order w hU nU hV nV).mpr (order fun p j A hp nj pj => (test p j A hp nj pj).mp))
    ((multiplicity_order w hV nV hU nU).mpr (order fun p j A hp nj pj => (test p j A hp nj pj).mpr))

#print axioms abc_fold_peel
#print axioms abc_fold_power_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
