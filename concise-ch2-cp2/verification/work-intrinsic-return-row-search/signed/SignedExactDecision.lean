import SignedExactSliceTest
import SignedExactTruth
import SignedExactMiddle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open Release RayCycle RowsTurn Temperature Ordered PolarCode Positive ScriptSign

/-- Every proposition can be tested on the very same starting plane.
    Even after constructing an admissible candidate, existence of a
    returned pair on its restriction decides the proposition. -/
theorem hs_exact_slice_choice (h : hs_exact_exchange Q e o) (Z : Prop) :
    let R := hs_exact_slice Q e (Z ∨ ¬ Z)
    let step (a v x y : {p // Aligned Q e p ∨ (Z ∨ ¬ Z)}) :=
      ∃ H J, pmv_pair R H J ∧ H x y ∧ J v a
    ∃ a b i v k, hs_exact_local R a b ∧ R k a ∧ step a v a i ∧ step a v i k ∧
      ((∃ K L, rax_solution R i K L) ↔ Z ∨ ¬ Z) ∧
      ((∃ j K L, rax_solution R j K L) ↔ Z ∨ ¬ Z) := by
  intro R step
  have nn : ¬ ¬ (Z ∨ ¬ Z) := fun no => no (.inr (fun z => no (.inl z)))
  obtain ⟨a,b,test,_,_⟩ := hs_exact_slice_local h nn
  obtain ⟨⟨i,v,k,ka,ai,ik⟩,all⟩ := hs_exact_local_selection test
  have mark := (all i ⟨v,k,ka,ai,ik⟩).1
  have choose (yes : Z ∨ ¬ Z) : ∃ K L, rax_solution R i K L := by
    have datum := (hs_exact_slice_iff h nn).mpr yes
    obtain ⟨j,K,L,sol,_⟩ := hs_exact_criterion.mp datum
    exact mark.mpr (hs_exact_local_iff.mp (hs_exact_local_restore test sol)).2
  have read {j K L} (sol : rax_solution R j K L) : Z ∨ ¬ Z :=
    (hs_exact_slice_iff h nn).mp
      (hs_exact_exchange_datum.mpr ⟨a,b,hs_exact_local_restore test sol⟩)
  refine ⟨a,b,i,v,k,test,ka,ai,ik,⟨?_,choose⟩,⟨?_,fun yes => ⟨i,choose yes⟩⟩⟩
  · rintro ⟨K,L,sol⟩
    exact read sol
  rintro ⟨j,K,L,sol⟩
  exact read sol

/-- Demanding a genuine datum for every relation passing the shorter
    test is equivalent to excluded middle. A single fixed source plane
    suffices to test every instance of that demand. -/
theorem hs_exact_local_rule :
    (∀ (Y : Type) (R : Y → Y → Prop) a b, hs_exact_local R a b →
      Concise.ContactInput.datum R) ↔ ∀ Z : Prop, Z ∨ ¬ Z := by
  constructor
  · intro recover Z
    obtain ⟨Y,R,h⟩ := sgl_exists
    obtain ⟨a,b,full⟩ := hs_exact_exchange_datum.mp h
    have nn : ¬ ¬ (Z ∨ ¬ Z) := fun no => no (.inr (fun z => no (.inl z)))
    obtain ⟨x,y,test,_,_⟩ := hs_exact_slice_local full nn
    exact (hs_exact_slice_iff full nn).mp (recover _ _ x y test)
  intro em Y R a b test
  have full := (em (hs_exact_exchange R a b)).resolve_right (hs_exact_local_possible test)
  exact hs_exact_exchange_datum.mpr ⟨a,b,full⟩

/-- Pointwise comparisons have already been decided. The universal
    step from those decisions to a positive outside witness has the
    same logical strength as representing every proposition on one
    face. Record that equivalence on the original pair. -/
theorem hs_exact_local_record (s : rax_solution Q e K L) :
    let recover := ∀ (Y : Type) (R : Y → Y → Prop) a b, hs_exact_local R a b →
      Concise.ContactInput.datum R
    let outside := ∀ (Y : Type) (R : Y → Y → Prop) a b, hs_exact_local R a b →
      ∃ x, ¬ Aligned R a x
    pure_record K (pure_record L (
      (recover ↔ outside) ∧ (recover ↔ ∀ Z : Prop, Z ∨ ¬ Z) ∧
      (outside ↔ ∀ Z : Prop, ∃ x, ReadsBit K Z x) ∧
      (outside ↔ ∀ Z : Prop, ∃ x, ReadsBit L Z x))) := by
  intro recover outside
  have eq : recover ↔ outside := by
    constructor
    · intro r Y R a b h
      have em := hs_exact_local_rule.mp r
      exact (hs_exact_local_iff.mp
        ((em (hs_exact_exchange R a b)).resolve_right (hs_exact_local_possible h))).2
    intro get Y R a b test
    exact hs_exact_exchange_datum.mpr ⟨a,b,hs_exact_local_iff.mpr ⟨test,get Y R a b test⟩⟩
  have faces : (∀ Z : Prop, ∃ x, ReadsBit K Z x) ↔ ∀ Z : Prop, ∃ x, ReadsBit L Z x := by
    have same := fun (Z : Prop) (x : X) =>
      rbit_agree (Z := Z) (x := x) (rax_solution_iff.mp s)
    constructor
    · intro all Z
      obtain ⟨x,hit⟩ := all Z
      exact ⟨x,(same Z x).mp hit⟩
    intro all Z
    obtain ⟨x,hit⟩ := all Z
    exact ⟨x,(same Z x).mpr hit⟩
  have bit := eq.symm.trans (hs_exact_local_rule.trans (hs_exact_truth_total s).symm)
  exact (au_both (rax_solution_iff.mp s)).mpr ⟨eq,hs_exact_local_rule,bit,bit.trans faces⟩

#print axioms hs_exact_slice_choice
#print axioms hs_exact_local_rule
#print axioms hs_exact_local_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
