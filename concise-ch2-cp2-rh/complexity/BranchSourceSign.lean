import BranchSourceWidth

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

/-- A single entry separating membership from absence
    after fixed returns must be positive on precisely the members.
    The blank source fixes the sign on the whole domain. -/
theorem branch_source_sign (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let settles := fun d R (J : (X → X → Prop) → X → X → Prop) i j =>
      ∀ U V, named U → named V → (J U i j ↔ J V i j) → (level d R U ↔ level d R V)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ h J, cycles h J → ∀ i j, settles d R J i j ↔
          ∀ U, named U → (J U i j ↔ level d R U) := by
  intro move stage level blank named tie cycles settles
  intro t n d two power R r h J route i j
  obtain ⟨hh,normalize⟩ := branch_repeat_normal w ee t two h J route
  obtain ⟨b,_,size,_⟩ := rpow_total w (an_sum_axis w am_unit am_unit two) hh
  obtain ⟨_,norm⟩ := normalize b size
  have maps := (branch_repeat_read w ee b _ J norm).1
  let Z := fun _ _ : X => ¬ Q e e
  have no : blank Z := fun _ _ p => p ee
  have away : ¬ level d R Z := by
    intro z
    obtain ⟨x,hit⟩ := (branch_identify w ee (branch_last Q e o d R Z z)).1
    exact no e x hit
  refine ⟨?_,fun law U V u v same => (law U u).symm.trans (same.trans (law V v))⟩
  intro separate
  have yes (U : X → X → Prop) (a : level d R U) : J U i j := by
    have u := branch_last Q e o d R U a
    have need : ¬ ¬ J U i j := fun missed => away
      ((separate U Z (.inl u) (.inr no)
        ⟨fun p => (missed p).elim,fun p => (norm.2.1 Z no i j p).elim⟩).mp a)
    have live := (maps U (.inl u)).resolve_right (fun bad => need (bad i j))
    obtain ⟨x,row,_⟩ := branch_row live i
    exact (row j).mpr ((branch_cases w ee x j).resolve_right (fun bad => need (fun p => bad ((row j).mp p))))
  obtain ⟨I,full,onto,_⟩ := branch_index_level w ee t n d two power R r
  obtain ⟨hd,nz,_⟩ := branch_count w two power
  have low := (roc_gap w (rc_null am_refl) hd).mpr
    ⟨d,hd,nz,((an_group w).reversible.toProbeSum.zero (ra_origin w) d).1⟩
  obtain ⟨A,g⟩ := full o (rc_null am_refl) low
  have a := (onto A).mpr ⟨o,g⟩
  intro U u
  exact ⟨fun p => (separate A U (.inl (branch_last Q e o _ _ _ a)) u
    ⟨fun _ => p,fun _ => yes A a⟩).mp a,yes U⟩

#print axioms branch_source_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
