import BranchSlotConstant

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

/-- The image of an indexed level under a coherent map is covered
    by a definite family of eligible candidates of at most the same
    size. Repeated values contribute only one index. -/
theorem branch_slot_image (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ b m S, rc_count Q e o b → ∀ H, coherent H →
      (∀ A, level b Q A → level m S (H A)) → indexed b (level b Q) →
      ∃ T, binary m S T ∧ (∀ B, T B → level m S B) ∧ (∀ A, level b Q A → T (H A)) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o b k ∧ indexed k T := by
  intro equal move stage level stable binary coherent indexed
  rintro b m S hb H keep live ⟨I,full,onto,faith⟩
  let span := fun h => ∃ T, binary m S T ∧ (∀ B, T B → level m S B) ∧
    (∀ i A, I i A → ro_less Q e o i h → T (H A)) ∧
    ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k T
  have all : span b := by
    obtain ⟨_,top,prev⟩ := branch_bounds w b hb
    refine rc_induct hb (fun h => ¬ ro_less Q e o b h → span h) ?_ ?_ top.2
    · intro h ho _
      let off := fun _ : X → X → Prop => ¬ Q e e
      have zero : binary m S off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun p => p ee)⟩
      have low := (branch_bounds w h (rc_null ho)).1
      refine ⟨off,zero,fun _ p => (p ee).elim,?_,o,low.1,low.2,
        fun _ U => off U,?_,?_,?_⟩
      · intro i A a lt
        exact ((branch_bounds w i (faith i A a).1).1.2 (ro_lt_rows w lt am_refl ho)).elim
      · intro i hi lt
        exact ((branch_bounds w i hi).1.2 lt).elim
      · intro U
        refine ⟨fun p => ⟨o,p⟩,?_⟩
        rintro ⟨_,p⟩
        exact p
      exact fun _ _ p => (p ee).elim
    intro i j hi ih step lim
    obtain ⟨bi,lt⟩ := prev i j hi step ⟨rc_succ hi step,lim⟩
    obtain ⟨A,a⟩ := full i hi lt
    have ha := live A ((onto A).mpr ⟨i,a⟩)
    obtain ⟨T,test,inside,old,k,hk,le,idx⟩ := ih bi.2
    obtain ⟨ok,size⟩ := branch_extend_support w ee m S (H A) ha i j hi step T test k hk le idx
    refine ⟨fun B => T B ∨ equal (H A) B,ok,?_,?_,size⟩
    · rintro B (t|eq)
      · exact inside B t
      exact branch_change Q e o m S _ B ha eq
    intro l B v less
    rcases branch_cut_successor w hi step (faith l B v).1 less with low|li
    · exact .inl (old l B v low)
    exact .inr (keep A B (((faith i A a).2.2 l B v).mp (am_rev li)))
  obtain ⟨T,test,inside,cover,size⟩ := all
  refine ⟨T,test,inside,?_,size⟩
  intro A a
  obtain ⟨i,u⟩ := (onto A).mp a
  exact cover i A u (faith i A u).2.1

#print axioms branch_slot_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
