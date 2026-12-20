import BranchSpanMembers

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

/-- A bound on the number of eligible positive answers is definite
    and does not depend on the entries outside that level. -/
theorem branch_span_count (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let boundedSet := fun m S (H : (X → X → Prop) → Prop) b =>
      ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k (fun A => level m S A ∧ H A)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    ∀ m S, rc_count Q e o m → indexed m (level m S) → ∀ b, rc_count Q e o b →
      clear m S (fun H => boundedSet m S H b) := by
  intro equal move stage level stable binary sameOn indexed boundedSet clear
  intro m S hm idx b hb
  constructor
  · intro H valid
    obtain ⟨l,hl,_,num⟩ := branch_span_subset w ee m S hm idx H valid
    rcases ro_total w (rc_self w hb) (rc_self w hl) with same|lt|gt
    · exact .inl ⟨l,hl,fun low => ro_strict w low same,num⟩
    · refine .inr ?_
      rintro ⟨k,hk,le,other⟩
      have notLess := branch_size_mono w l k hl hk _ _ num other (fun _ u => u)
      rcases ro_total w (rc_self w hk) (rc_self w hb) with eq|low|high
      · exact notLess (ro_lt_rows w lt (am_rev eq) am_refl)
      · exact notLess (ro_trans w low lt)
      exact le high
    exact .inl ⟨l,hl,fun low => ro_strict w (ro_trans w low gt) am_refl,num⟩
  have change (H J : (X → X → Prop) → Prop) (agree : sameOn m S H J)
      (small : boundedSet m S H b) : boundedSet m S J b := by
    obtain ⟨k,hk,le,I,full,onto,faith⟩ := small
    refine ⟨k,hk,le,I,full,?_,faith⟩
    intro A
    exact Iff.trans ⟨fun p => ⟨p.1,(agree A p.1).mpr p.2⟩,
      fun p => ⟨p.1,(agree A p.1).mp p.2⟩⟩ (onto A)
  intro H J _ _ eq
  exact ⟨change H J eq,change J H (fun A a => (eq A a).symm)⟩

#print axioms branch_span_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
