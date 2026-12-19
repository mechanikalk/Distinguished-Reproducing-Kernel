import BranchSlotImage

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

/-- List the requested candidates at matching slot indices, reusing
    one eligible candidate for all remaining slots. The list respects
    agreement even for table names outside the slot level. -/
theorem branch_slot_list (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ b m S, rc_count Q e o b → indexed b (level b Q) → (∃ A, level m S A) →
      ∀ T : (X → X → Prop) → Prop, (∀ B, T B → level m S B) →
      ∀ k, rc_count Q e o k → ¬ ro_less Q e o b k → indexed k T →
      ∃ H, coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
        ∀ B, T B → ∃ A, level b Q A ∧ equal B (H A) := by
  intro equal move stage level coherent indexed
  rintro b m S hb ⟨I,slots,source,left⟩ ⟨C,c⟩ T inside k hk bound ⟨J,items,target,right⟩
  let H := fun A x y => ∃ i U, I i U ∧ equal A U ∧
    ((∃ B, J i B ∧ B x y) ∨ (¬ ro_less Q e o i k ∧ C x y))
  have link : ∀ i A B, I i A → J i B → equal B (H A) := by
    intro i A B ia ib x y
    refine ⟨fun hit => ⟨i,A,ia,fun _ _ => Iff.rfl,.inl ⟨B,ib,hit⟩⟩,?_⟩
    rintro ⟨j,U,ju,au,entry⟩
    have row := ((left i A ia).2.2 j U ju).mpr au
    rcases entry with ⟨V,jv,hit⟩|⟨no,_⟩
    · exact (((right i B ib).2.2 j V jv).mp row x y).mpr hit
    exact (no (ro_lt_rows w (right i B ib).2.1 row am_refl)).elim
  refine ⟨H,?_,?_,?_⟩
  · intro A B eq x y
    constructor
    · rintro ⟨i,U,iu,au,entry⟩
      exact ⟨i,U,iu,fun p q => (eq p q).symm.trans (au p q),entry⟩
    rintro ⟨i,U,iu,bu,entry⟩
    exact ⟨i,U,iu,fun p q => (eq p q).trans (bu p q),entry⟩
  · intro A a
    obtain ⟨i,ia⟩ := (source A).mp a
    obtain ⟨hi,_,faith⟩ := left i A ia
    have test : ro_less Q e o i k ∨ ¬ ro_less Q e o i k := by
      rcases ro_total w (rc_self w hi) (rc_self w hk) with same|lt|gt
      · exact .inr (fun h => ro_strict w h same)
      · exact .inl lt
      exact .inr (fun h => ro_strict w (ro_trans w h gt) am_refl)
    rcases test with lt|no
    · obtain ⟨B,ib⟩ := items i hi lt
      exact branch_change Q e o m S B (H A) (inside B ((target B).mpr ⟨i,ib⟩)) (link i A B ia ib)
    refine branch_change Q e o m S C (H A) c ?_
    intro x y
    refine ⟨fun hit => ⟨i,A,ia,fun _ _ => Iff.rfl,.inr ⟨no,hit⟩⟩,?_⟩
    rintro ⟨j,U,ju,au,entry⟩
    rcases entry with ⟨B,jb,_⟩|⟨_,hit⟩
    · have row := (faith j U ju).mpr au
      exact (no (ro_lt_rows w (right j B jb).2.1 (am_rev row) am_refl)).elim
    exact hit
  intro B t
  obtain ⟨i,ib⟩ := (target B).mp t
  obtain ⟨hi,ik,_⟩ := right i B ib
  have edge : ro_less Q e o i b := by
    rcases ro_total w (rc_self w hk) (rc_self w hb) with same|lt|gt
    · exact ro_lt_rows w ik am_refl same
    · exact ro_trans w ik lt
    exact (bound gt).elim
  obtain ⟨A,ia⟩ := slots i hi edge
  exact ⟨A,(source A).mpr ⟨i,ia⟩,link i A B ia ib⟩

#print axioms branch_slot_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
