import BranchFiberReturn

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

/-- Pull a run back along an input map that preserves the reached
    inputs and makes each earlier reading available. Entries of fresh
    tables use the corresponding pulled readings. Both counts stay fixed. -/
theorem branch_slot_pull (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    let routes := fun (C B : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, C F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    let flexible := fun k h C L W =>
      ∀ P : X → X → (((X → X → Prop) → Prop) → Prop) → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a D S T, rc_count Q e o i → rc_count Q e o a → P i a D S (fun _ => T)) →
        (∀ i a D S V U, fresh D S V → P i a D (enlarge D S V) U → P i a D S U) →
        (∀ i j a D (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → mix D Y Z V → P i a D (enlarge D S V) U → P j a D S U) →
        (∀ i j a b (D : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → probe D M B →
          P i a (fun F => D F ∧ B F) S Y → P i a (fun F => D F ∧ ¬ B F) S Z →
          routes D B Y Z V → P j b D S V) → P k h C L W
    ∀ (g : ((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)) k h C L Y,
      flexible k h C L Y →
      ∀ (D : ((X → X → Prop) → Prop) → Prop)
          (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)),
        (∀ F, D F → C (g F)) →
        (∀ M, L M → S (fun F => M (g F))) →
        flexible k h D S (fun F => Y (g F)) := by
  intro equal blank named enlarge mix probe routes fresh flexible g k h C L Y path
  have more (A D : ((X → X → Prop) → Prop) → Prop)
      (T S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop))
      (V : ((X → X → Prop) → Prop) → X → X → Prop)
      (reach : ∀ F, D F → A (g F)) (keep : ∀ M, T M → S (fun F => M (g F))) :
      ∀ M, enlarge A T V M → enlarge D S (fun F => V (g F)) (fun F => M (g F)) := by
    intro M m
    rcases m with old|via
    · exact .inl (keep M old)
    exact .inr (fun F G f q => via (g F) (g G) (reach F f) (reach G q))
  intro D S reach keep P stop add join ask
  refine path (fun i a A T U =>
    ∀ (E : ((X → X → Prop) → Prop) → Prop)
        (N : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)),
      (∀ F, E F → A (g F)) →
      (∀ M, T M → N (fun F => M (g F))) →
      P i a E N (fun F => U (g F))) ?_ ?_ ?_ ?_ D S reach keep
  · intro i a A T U hi ha E N _ _
    exact stop i a E N U hi ha
  · intro i a A T V U live ih E N valid lift
    refine add i a E N (fun F => V (g F)) (fun F => U (g F)) ?_
      (ih E (enlarge E N (fun F => V (g F))) valid (more A E T N V valid lift))
    refine ⟨fun F f => live.1 (g F) (valid F f),?_⟩
    intro F f x y
    obtain ⟨M,m,entry⟩ := live.2 (g F) (valid F f) x y
    exact ⟨fun G => M (g G),lift M m,fun G q => entry (g G) (valid G q)⟩
  · intro i j a A T U Z V W hi step u z law ih E N valid lift
    exact join i j a E N (fun F => U (g F)) (fun F => Z (g F))
      (fun F => V (g F)) (fun F => W (g F)) hi step (lift U u) (lift Z z)
      (fun F G f q => law (g F) (g G) (valid F f) (valid G q))
      (ih E (enlarge E N (fun F => V (g F))) valid (more A E T N V valid lift))
  intro i j a b A T M B U Z V hi step ha up m bit left right law E N valid lift
  exact ask i j a b E N (fun F => M (g F)) (fun F => B (g F))
    (fun F => U (g F)) (fun F => Z (g F)) (fun F => V (g F)) hi step ha up (lift M m)
    ⟨fun F f => bit.1 (g F) (valid F f),
      fun F G f q => bit.2 (g F) (g G) (valid F f) (valid G q)⟩
    (left (fun F => E F ∧ B (g F)) N (fun F f => ⟨valid F f.1,f.2⟩) lift)
    (right (fun F => E F ∧ ¬ B (g F)) N (fun F f => ⟨valid F f.1,f.2⟩) lift)
    (fun F f => law (g F) (valid F f))

#print axioms branch_slot_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
