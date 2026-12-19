import BranchWireAgreement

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

/-- Recover a result from fixed questions to the same table. For
    each possible answer use the earlier questions on representatives
    compatible with that answer. Incompatible inputs require no choice. -/
theorem branch_wire_run (Q : X → X → Prop) (e o : X) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let runs := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → reads d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
    let readings := fun d R M h D =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j C B, rc_count Q e o i → IntrinsicSum Q i e j → reads d R M B →
          P i C → P j (fun F G => C F G ∧ (B F ↔ B G))) → P h D
    let resolvesOn := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → D F G → equal (W F) (W G)
    let agrees := fun d R (Y W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → equal (Y F) (W F)
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    let readsOut := fun d R M h W =>
      ∃ V, agrees d R V W ∧ asks d R h V ∧
        ∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), S M → runs d R h h S V
    ∀ d R M h D, readings d R M h D → ∀ W, resolvesOn d R D W → readsOut d R M h W := by
  intro equal move stage level stable binary derives put combines reads runs readings resolvesOn
  intro agrees asks readsOut
  intro d R M h D tests
  have both : readings d R M h D ∧ ∀ W, resolvesOn d R D W → readsOut d R M h W := by
    refine tests (fun i E => readings d R M i E ∧
      ∀ W, resolvesOn d R E W → readsOut d R M i W) ?_ ?_
    · intro i io
      refine ⟨fun _ base _ => base i io,?_⟩
      intro W law
      let zero := fun _ : X → X → Prop => ¬ Q e e
      have ok : binary d R zero := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun no => no ee)⟩
      exact ⟨fun _ => W zero,fun F f => law zero F ok f ee,
        fun _ leaf _ => leaf i _ io,fun S _ _ leaf _ _ => leaf i i S _ io io⟩
    intro i j E B hi step bit prior
    refine ⟨fun P base add => add i j E B hi step bit (prior.1 P base add),?_⟩
    intro W law
    have cmp := branch_wire_agreement Q e o ee d R M i E prior.1
    have part (p : Prop) : ∃ V, asks d R i V ∧
        (∀ S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop), S M → runs d R i i S V) ∧
        ∀ F, binary d R F → (B F ↔ p) → equal (W F) (V F) := by
      let Y := fun F x y => ∃ G, binary d R G ∧ E F G ∧ (B G ↔ p) ∧ W G x y
      have stableY : resolvesOn d R E Y := by
        intro F G f g eq x y
        constructor
        · rintro ⟨H,u,v,r,t⟩
          exact ⟨H,u,(cmp.2 F G f g eq H u).mp v,r,t⟩
        rintro ⟨H,u,v,r,t⟩
        exact ⟨H,u,(cmp.2 F G f g eq H u).mpr v,r,t⟩
      obtain ⟨V,same,ask,run⟩ := prior.2 Y stableY
      refine ⟨V,ask,run,?_⟩
      intro F f matchP x y
      refine Iff.trans ?_ (same F f x y).symm
      constructor
      · exact fun hit => ⟨F,f,cmp.1 F f,matchP,hit⟩
      rintro ⟨G,g,eq,q,hit⟩
      exact (law F G f g ⟨eq,matchP.trans q.symm⟩ x y).mpr hit
    obtain ⟨U,askU,runU,u⟩ := part (Q e e)
    obtain ⟨V,askV,runV,v⟩ := part (¬ Q e e)
    have route (F : (X → X → Prop) → Prop) (f : binary d R F) :
        (B F → equal (W F) (U F)) ∧ (¬ B F → equal (W F) (V F)) :=
      ⟨fun y => u F f ⟨fun _ => ee,fun _ => y⟩,
        fun n => v F f ⟨fun z => (n z).elim,fun z => (z ee).elim⟩⟩
    refine ⟨W,fun _ _ _ _ => Iff.rfl,?_,?_⟩
    · exact fun P leaf ask => ask i j B U V W hi step bit.1
        (askU P leaf ask) (askV P leaf ask) route
    intro S m P leaf join ask
    exact ask i j i j S M B U V W hi step hi step m bit
      (runU S m P leaf join ask) (runV S m P leaf join ask) route
  exact both.2

#print axioms branch_wire_run
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
