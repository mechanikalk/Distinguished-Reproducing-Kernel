import BranchPoolSplit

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

/-- Follow the path taken on no marks. When a test
    ignores every multiple marking, retain a strict count for
    the other questions on this path. -/
theorem branch_pool_support (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let splits := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (B off ∨ ¬ B off) ∧
      ((∃ A, level d R A ∧ ∀ F, binary d R F → ¬ F A → (B off ↔ B F)) ∨
        ∀ F, binary d R F → ¬ sparse d R F → (B off ↔ B F))
    let guards := fun d R (C : ((X → X → Prop) → Prop) → Prop) h
        (V : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ H k, binary d R H ∧ (∀ A, H A → level d R A) ∧ rc_count Q e o k ∧ indexed k H ∧
        ((¬ ro_less Q e o h k ∧ ∀ F, C F → (∀ A, H A → ¬ F A) → equal (V off) (V F)) ∨
          (ro_less Q e o k h ∧ ∀ F, C F → (∀ A, H A → ¬ F A) →
            ¬ sparse d R F → equal (V off) (V F)))
    ∀ d R C J, C off → (∀ F, C F → binary d R F) → (∀ B, J B → splits d R B) →
      ∀ h V, inquiries C J h V → guards d R C h V := by
  intro equal move stage level stable binary indexed off sparse inquiries
  intro splits guards
  intro d R C J base inputs tests h V path
  refine path (guards d R C) ?_ ?_
  · intro i T hi
    have zero := (branch_bounds w i hi).1
    refine ⟨off,o,inputs off base,fun _ p => (p ee).elim,zero.1,?_,
      .inl ⟨zero.2,fun _ _ _ _ _ => Iff.rfl⟩⟩
    refine ⟨fun _ A => off A,?_,?_,fun _ _ p => (p ee).elim⟩
    · exact fun j hj lt => ((branch_bounds w j hj).1.2 lt).elim
    intro A
    refine ⟨fun p => ⟨o,p⟩,?_⟩
    rintro ⟨_,p⟩
    exact p
  intro i j B Y Z W hi step asked yes no route
  obtain ⟨bit,shape⟩ := tests B asked
  have rise (m : X) (hm : rc_count Q e o m) (bound : ¬ ro_less Q e o i m) :
      ro_less Q e o m j := by
    rcases ro_total w (rc_self w hm) (rc_self w hi) with eq|low|high
    · exact ro_lt_rows w (roc_next w step) (am_rev eq) am_refl
    · exact ro_trans w low (roc_next w step)
    exact (bound high).elim
  have descend (U : ((X → X → Prop) → Prop) → X → X → Prop) (prev : guards d R C i U)
      (take : ∀ F, C F → (B off ↔ B F) → equal (W F) (U F)) : guards d R C j W := by
    obtain ⟨H,k,test,inside,hk,idx,prior⟩ := prev
    have carry (F : (X → X → Prop) → Prop) (f : C F) (same : B off ↔ B F)
        (mid : equal (U off) (U F)) : equal (W off) (W F) :=
      fun x y => (take off base Iff.rfl x y).trans ((mid x y).trans (take F f same x y).symm)
    rcases shape with ⟨A,a,read⟩|blind
    · have within (T : X → X → Prop) (p : H T ∨ equal A T) : level d R T := by
        rcases p with old|eq
        · exact inside T old
        exact branch_change Q e o d R A T a eq
      rcases prior with ⟨bound,quiet⟩|⟨low,quiet⟩
      · obtain ⟨ok,m,hm,room,size⟩ :=
          branch_extend_support w ee d R A a i j hi step H test k hk bound idx
        refine ⟨fun T => H T ∨ equal A T,m,ok,within,hm,size,.inl ⟨room,?_⟩⟩
        intro F f silent
        exact carry F f (read F (inputs F f) (silent A (.inr (fun _ _ => Iff.rfl))))
          (quiet F f (fun T p => silent T (.inl p)))
      rcases rc_cases hi with zero|⟨p,hp,next⟩
      · exact ((branch_bounds w k hk).1.2 (ro_lt_rows w low am_refl zero)).elim
      have bound : ¬ ro_less Q e o p k := by
        intro high
        rcases branch_cut_successor w hp next hk low with lt|eq
        · exact ro_reverse w lt high
        exact ro_strict w high (am_rev eq)
      obtain ⟨ok,m,hm,room,size⟩ :=
        branch_extend_support w ee d R A a p i hp next H test k hk bound idx
      refine ⟨fun T => H T ∨ equal A T,m,ok,within,hm,size,.inr ⟨rise m hm room,?_⟩⟩
      intro F f silent many
      exact carry F f (read F (inputs F f) (silent A (.inr (fun _ _ => Iff.rfl))))
        (quiet F f (fun T p => silent T (.inl p)) many)
    refine ⟨H,k,test,inside,hk,idx,.inr ?_⟩
    rcases prior with ⟨bound,quiet⟩|⟨low,quiet⟩
    · exact ⟨rise k hk bound,fun F f silent many =>
        carry F f (blind F (inputs F f) many) (quiet F f silent)⟩
    exact ⟨ro_trans w low (roc_next w step),fun F f silent many =>
      carry F f (blind F (inputs F f) many) (quiet F f silent many)⟩
  rcases bit with y|n
  · exact descend Y yes (fun F f same => (route F f).1 (same.mp y))
  exact descend Z no (fun F f same => (route F f).2 (fun p => n (same.mpr p)))

#print axioms branch_pool_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
