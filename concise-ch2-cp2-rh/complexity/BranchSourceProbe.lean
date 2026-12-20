import BranchSourceAxis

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

/-- Allow arbitrary fixed live probes and left factors.
    Every output entry is impossible on all named tables, or it
    detects one entire level of sources. No positive example
    has to be supplied in advance. -/
theorem branch_source_probe (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ J, cycles n J → ∀ i j, (∀ U, named U → ¬ J U i j) ∨
        ∃ S, SameViews Q S ∧ ∀ U, named U → (J U i j ↔ level d S U) := by
  intro move stage level blank named tie cycles
  intro t n d two power J route i j
  obtain ⟨A,norm⟩ := (branch_repeat_normal w ee t two n J route).2 d power
  obtain ⟨z,iz,_,_⟩ := branch_row norm.1 i
  obtain ⟨_,_,none|⟨_,_,S,_,s,hit,_,pin,_⟩⟩ := branch_cell w ee z j
  · refine .inl ?_
    intro U u x
    have live := u.resolve_right (fun no => norm.2.1 U no i j x)
    obtain ⟨V,v,eq⟩ := norm.2.2 U live
    exact none.2 V v.1 ((views_through v.1 iz).mp ((eq i j).mp x))
  refine .inr ⟨S,s,?_⟩
  intro U u
  constructor
  · intro x
    have live := u.resolve_right (fun no => norm.2.1 U no i j x)
    obtain ⟨V,v,eq⟩ := norm.2.2 U live
    have same := (pin V v.1).mp ((views_through v.1 iz).mp ((eq i j).mp x))
    obtain ⟨_,a,ea,st⟩ := v
    exact ⟨s,a,fun b => (same e b).trans (ea b),st⟩
  intro v
  exact ((branch_repeat_read w ee d A J norm).2.2.2 S U v i j).mpr ((views_through s iz).mpr hit)

#print axioms branch_source_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
