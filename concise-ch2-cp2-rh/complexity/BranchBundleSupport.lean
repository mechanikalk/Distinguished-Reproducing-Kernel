import BranchScanReturn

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

/-- Agreement on the parents behind the initial tables suffices
    for agreement of a whole bundle. Each table brings in at most
    one parent, including all names of its table. -/
theorem branch_bundle_support (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
          rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
          P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d R h D, bundle (initial d R) h D → rc_count Q e o h ∧
      ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
        (∀ F G, binary d R F → binary d R G →
          (∀ U, level d R U → H U → (F U ↔ G U)) → D F G) ∧
        ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H := by
  intro equal move stage level stable binary fixedAt initial bundle indexed d R h D path
  let held := fun h (D : ((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) =>
    rc_count Q e o h ∧ ∃ H, binary d R H ∧ (∀ U, H U → level d R U) ∧
      (∀ F G, binary d R F → binary d R G →
        (∀ U, level d R U → H U → (F U ↔ G U)) → D F G) ∧
      ∃ k, rc_count Q e o k ∧ ¬ ro_less Q e o h k ∧ indexed k H
  refine path held ?_ ?_
  · intro i io
    have hi : rc_count Q e o i := rc_null io
    have bound := (branch_bounds w i hi).1
    let off := fun _ : X → X → Prop => ¬ Q e e
    have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun p => p ee)⟩
    refine ⟨hi,off,zero,fun _ p => (p ee).elim,fun _ _ _ _ _ => ee,
      o,bound.1,bound.2,fun _ U => off U,?_,?_,?_⟩
    · intro j hj lt
      exact ((branch_bounds w j hj).1.2 lt).elim
    · intro U
      refine ⟨fun p => ⟨o,p⟩,?_⟩
      rintro ⟨_,p⟩
      exact p
    exact fun _ _ p => (p ee).elim
  intro i j B Y hi step first prev
  obtain ⟨A,a,one⟩ := first
  obtain ⟨_,H,test,inside,keep,k,hk,bound,size⟩ := prev
  obtain ⟨ok,count⟩ := branch_extend_support w ee d R A a i j hi step H test k hk bound size
  refine ⟨rc_succ hi step,fun U => H U ∨ equal A U,ok,?_,?_,count⟩
  · rintro U (u|eq)
    · exact inside U u
    exact branch_change Q e o d R A U a eq
  intro F G f g same
  exact ⟨keep F G f g (fun U u p => same U u (.inl p)),
    one F G f g (same A a (.inr (fun _ _ => Iff.rfl)))⟩

#print axioms branch_bundle_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
