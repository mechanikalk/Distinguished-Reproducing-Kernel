import BranchWireClose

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

/-- Recode a represented table by matching its source index in a
    larger family. Agreement determines the row of the index on
    either side, so the recoding preserves and reflects agreement. -/
theorem branch_wire_recode (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    ∀ k b, rc_count Q e o k → rc_count Q e o b → ¬ ro_less Q e o b k →
      ∀ S T, indexed k S → indexed b T →
        ∃ get : (X → X → Prop) → X → X → Prop,
          (∀ A, represented S A → represented T (get A)) ∧
          ∀ A B, represented S A → represented S B →
            (equal (get A) (get B) ↔ equal A B) := by
  intro equal indexed represented k b hk hb bound S T
  rintro ⟨I,_,source,left⟩ ⟨J,full,target,right⟩
  let get := fun A x y => ∃ i U V, I i U ∧ equal A U ∧ J i V ∧ V x y
  have code : ∀ A, represented S A →
      ∃ i U V, I i U ∧ equal A U ∧ J i V ∧ equal (get A) V := by
    rintro A ⟨U,u,au⟩
    obtain ⟨i,iu⟩ := (source U).mp u
    obtain ⟨hi,ik,faith⟩ := left i U iu
    have ib : ro_less Q e o i b := by
      rcases ro_total w (rc_self w hk) (rc_self w hb) with same|lt|gt
      · exact ro_lt_rows w ik am_refl same
      · exact ro_trans w ik lt
      exact (bound gt).elim
    obtain ⟨V,iv⟩ := full i hi ib
    refine ⟨i,U,V,iu,au,iv,?_⟩
    intro x y
    refine ⟨?_,fun hit => ⟨i,U,V,iu,au,iv,hit⟩⟩
    rintro ⟨j,W,Z,jw,aw,jz,hit⟩
    have row := (faith j W jw).mpr (fun p q => (au p q).symm.trans (aw p q))
    exact (((right i V iv).2.2 j Z jz).mp row x y).mpr hit
  refine ⟨get,?_,?_⟩
  · intro A a
    obtain ⟨i,_,V,_,_,iv,eq⟩ := code A a
    exact ⟨V,(target V).mpr ⟨i,iv⟩,eq⟩
  intro A B a b
  obtain ⟨i,U,V,iu,au,iv,av⟩ := code A a
  obtain ⟨j,W,Z,jw,bw,jz,bz⟩ := code B b
  have sourceRow := (left i U iu).2.2 j W jw
  have targetRow := (right i V iv).2.2 j Z jz
  constructor
  · intro eq
    have row := targetRow.mpr (fun x y => (av x y).symm.trans ((eq x y).trans (bz x y)))
    exact fun x y => (au x y).trans ((sourceRow.mp row x y).trans (bw x y).symm)
  intro eq
  have row := sourceRow.mpr (fun x y => (au x y).symm.trans ((eq x y).trans (bw x y)))
  exact fun x y => (av x y).trans ((targetRow.mp row x y).trans (bz x y).symm)

#print axioms branch_wire_recode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
