import BranchSparseWitness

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

/-- Agreement of all members of an indexed family is equivalent
    to having room for at most the initial index. Empty families
    and distinct names of the same table are included. -/
theorem branch_sparse_index (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ k H, rc_count Q e o k → indexed k H →
      ((∀ A B, H A → H B → equal A B) ↔ ¬ ro_less Q e o e k) := by
  intro equal indexed
  rintro k H hk ⟨I,full,onto,faith⟩
  have unit := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have ho : rc_count Q e o o := rc_null am_refl
  have he := rc_succ ho unit
  constructor
  · intro all lt
    obtain ⟨A,a⟩ := full o ho (ro_trans w (roc_next w unit) lt)
    obtain ⟨B,b⟩ := full e he lt
    exact ro_strict w (roc_next w unit) (((faith o A a).2.2 e B b).mpr
      (all A B ((onto A).mpr ⟨o,a⟩) ((onto B).mpr ⟨e,b⟩)))
  intro small A B a b
  have start (U : X → X → Prop) (i : X) (p : I i U) : SameRow Q i o := by
    obtain ⟨hi,lt,_⟩ := faith i U p
    rcases ro_total w (rc_self w hk) (rc_self w he) with eq|low|high
    · exact branch_first w hi (ro_lt_rows w lt am_refl eq)
    · exact branch_first w hi (ro_trans w lt low)
    exact (small high).elim
  obtain ⟨i,x⟩ := (onto A).mp a
  obtain ⟨j,y⟩ := (onto B).mp b
  exact ((faith i A x).2.2 j B y).mp (am_trans (start A i x) (am_rev (start B j y)))

#print axioms branch_sparse_index
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
