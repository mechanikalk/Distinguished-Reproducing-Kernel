import BranchInquiryAgreement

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

/-- Follow the empty input and collect the controlling
    parents. The charged set is independent of the later input.
    On each marked input the result agrees with the singleton. -/
theorem branch_inquiry_support (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
      ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let silentSupport := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        h (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
        ¬ ro_less Q e o h k ∧ indexed k H ∧
        (∀ F, C F → (∀ A, H A → ¬ F A) → equal (V off) (V F)) ∧
        ∀ A, level d R A → ∀ F, C F → F A → equal (V (point A)) (V F)
    ∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
      (∀ F, C F → sparse d R F) → readsParents d R C J →
      ∀ h V, inquiries C J h V → silentSupport d R C h V := by
  intro equal move stage level stable binary indexed off point sparse
  intro basic readsParents inquiries silentSupport
  intro d R C J base inputs thin tests h V path
  have singleton (A : X → X → Prop) (a : level d R A) (F : (X → X → Prop) → Prop)
      (f : C F) (x : F A) : equal (V (point A)) (V F) :=
    branch_inquiry_agreement Q e o d R C J tests h V path _ F (base.2 A a) f
      (fun U u => ⟨fun p => ((inputs F f).1 A U p).mp x,fun y => thin F f A U a u x y⟩)
  let held := fun h (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
    ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧
      ¬ ro_less Q e o h k ∧ indexed k H ∧
      ∀ F, C F → (∀ A, H A → ¬ F A) → equal (W off) (W F)
  suffices keep : held h V by
    obtain ⟨H,k,test,inside,hk,bound,idx,quiet⟩ := keep
    exact ⟨H,k,test,inside,hk,bound,idx,quiet,singleton⟩
  refine path held ?_ ?_
  · intro i T hi
    have zero := (branch_bounds w i hi).1
    refine ⟨off,o,inputs off base.1,fun _ p => (p ee).elim,zero.1,zero.2,?_,
      fun _ _ _ _ _ => Iff.rfl⟩
    refine ⟨fun _ A => off A,?_,?_,fun _ _ p => (p ee).elim⟩
    · exact fun j hj lt => ((branch_bounds w j hj).1.2 lt).elim
    intro A
    refine ⟨fun p => ⟨o,p⟩,?_⟩
    rintro ⟨_,p⟩
    exact p
  intro i j B Y Z W hi step asked yes no route
  obtain ⟨bit,A,a,read⟩ := tests.1 B asked
  have descend (U : ((X → X → Prop) → Prop) → X → X → Prop) (prev : held i U)
      (take : ∀ F, C F → (B off ↔ B F) → equal (W F) (U F)) : held j W := by
    obtain ⟨H,k,test,inside,hk,bound,idx,quiet⟩ := prev
    obtain ⟨ok,m,hm,room,size⟩ := branch_extend_support w ee d R A a i j hi step H test k hk bound idx
    refine ⟨fun U => H U ∨ equal A U,m,ok,?_,hm,room,size,?_⟩
    · rintro U (p|eq)
      · exact inside U p
      exact branch_change Q e o d R A U a eq
    intro F f silent
    have miss := silent A (.inr (fun _ _ => Iff.rfl))
    have same := read off F base.1 f ⟨fun p => (p ee).elim,fun p => (miss p).elim⟩
    have mid := quiet F f (fun U p => silent U (.inl p))
    exact fun x y => (take off base.1 Iff.rfl x y).trans ((mid x y).trans (take F f same x y).symm)
  rcases bit off base.1 with y|n
  · exact descend Y yes (fun F f same => (route F f).1 (same.mp y))
  exact descend Z no (fun F f same => (route F f).2 (fun p => n (same.mpr p)))

#print axioms branch_inquiry_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
