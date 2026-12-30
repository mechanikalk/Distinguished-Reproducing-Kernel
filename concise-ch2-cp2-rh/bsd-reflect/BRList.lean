import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f h : X}
variable {I : X → Prop} {H : (X → X → Prop) → X → Prop}

/-- Divide every listed rational row by the same live rational scale.
    Reuse an earlier representative whenever the quotient rows agree. -/
theorem br_list (w : rw_marked Q e o f M D P)
    (hh : ZRational Q e o h) (nh : ¬ SameRow Q h o) (idx : IndexSum Q o I H)
    (rat : ∀ x, I x → ZRational Q e o x) :
    ∃ (S : X → Prop) (F : (X → X → Prop) → X → Prop), IndexSum Q o S F ∧
      (∀ t, S t → ZRational Q e o t) ∧ ∀ x, I x → ∃ t, S t ∧ am_mul Q e o h t x := by
  refine idx (fun J _ => (∀ x, J x → ZRational Q e o x) →
    ∃ (S : X → Prop) (F : (X → X → Prop) → X → Prop), IndexSum Q o S F ∧
      (∀ t, S t → ZRational Q e o t) ∧ ∀ x, J x → ∃ t, S t ∧ am_mul Q e o h t x)
    (fun _ => ⟨_,_,index_empty,fun _ bad => bad.elim,fun _ bad => bad.elim⟩) ?_ rat
  intro J G i ih _ all
  obtain ⟨S,F,prev,good,cover⟩ := ih (fun x hx => all x (.inl hx))
  obtain ⟨t,ht⟩ := by_div w (zr_axis w hh) nh i
  have find : (∃ s, S s ∧ SameRow Q t s) ∨ ¬ S t := by
    refine prev (fun A _ => (∃ s, A s ∧ SameRow Q t s) ∨ ¬ A t)
      (.inr (fun bad => bad)) ?_
    intro A B j old _
    rcases old with ⟨s,hs,ts⟩|out
    · exact .inl ⟨s,.inl hs,ts⟩
    rcases hs_row_cases w t j with same|diff
    · exact .inl ⟨j,.inr rfl,same⟩
    refine .inr ?_
    rintro (hit|eq)
    · exact out hit
    cases eq
    exact diff am_refl
  rcases find with ⟨s,hs,ts⟩|fresh
  · refine ⟨S,F,prev,good,?_⟩
    rintro x (old|rfl)
    · exact cover x old
    exact ⟨s,hs,am_move w ht am_refl ts am_refl⟩
  refine ⟨_,_,index_next prev fresh,?_,?_⟩
  · rintro u (old|rfl)
    · exact good u old
    exact bp_div w hh (all i (.inr rfl)) nh ht
  rintro x (old|rfl)
  · obtain ⟨u,hu,mul⟩ := cover x old
    exact ⟨u,.inl hu,mul⟩
  exact ⟨t,.inr rfl,ht⟩

#print axioms br_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
