import BranchVerificationReturn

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

/-- Forget the combinations to recover the question tree. At a fixed input,
    keep the bundle for the branch taken and add the reading that selected
    it. Each earlier combination can be undone with one further reading. -/
theorem branch_run_bundle (Q : X → X → Prop) (e o : X) (ee : Q e e) :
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
    let bounded := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, rc_count Q e o i → rc_count Q e o a → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → reads d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
    let bundle := fun (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) k H =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) Y,
          rc_count Q e o i → IntrinsicSum Q i e j → L Y → P i D →
          P j (fun F G => D F G ∧ equal (Y F) (Y G))) → P k H
    let asks := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ j T, SameRow Q j o → P j (fun _ => T)) →
        (∀ i j (B : ((X → X → Prop) → Prop) → Prop) Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          (∀ F, binary d R F → B F ∨ ¬ B F) → P i Y → P i Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j V) → P h W
    ∀ d R k h L W, bounded d R k h L W → rc_count Q e o k ∧ asks d R h W ∧
      ∀ K, L K → ∀ F, binary d R F → ∃ H, bundle L k H ∧
        ∀ G, binary d R G → H F G → equal (W F) (W G) := by
  intro equal move stage level stable binary derives put combines reads bounded bundle asks
  intro d R k h L W run
  refine run (fun i a S V => rc_count Q e o i ∧ asks d R a V ∧
    ∀ K, S K → ∀ F, binary d R F → ∃ H, bundle S i H ∧
      ∀ G, binary d R G → H F G → equal (V F) (V G)) ?_ ?_ ?_
  · intro i a S T hi ha
    have padded : asks d R a (fun _ => T) := by
      refine rc_induct ha (fun b => asks d R b (fun _ => T)) ?_ ?_
      · exact fun b bo _ leaf _ => leaf b T bo
      intro b c hb prev step P leaf ask
      have shorter := prev P leaf ask
      exact ask b c (fun _ => Q e e) _ _ (fun _ => T) hb step
        (fun _ _ => .inl ee) shorter shorter (fun _ _ =>
          ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩)
    refine ⟨hi,padded,?_⟩
    intro K ready F _
    have space : ∃ H, bundle S i H := by
      refine rc_induct hi (fun j => ∃ H, bundle S j H) ?_ ?_
      · exact fun j jo => ⟨_,fun _ empty _ => empty j jo⟩
      intro j l hj prev step
      obtain ⟨D,pack⟩ := prev
      exact ⟨_,fun P empty add => add j l D K hj step ready (pack P empty add)⟩
    obtain ⟨H,pack⟩ := space
    exact ⟨H,pack,fun _ _ _ _ _ => Iff.rfl⟩
  · intro i j a S Y Z V U hi step y z law ih
    refine ⟨rc_succ hi step,ih.2.1,?_⟩
    intro K ready F f
    obtain ⟨H,pack,read⟩ := ih.2.2 K (.inl ready) F f
    obtain ⟨J,old,back⟩ := branch_reuse_bundle Q e o d R i S Y Z V y law H pack
    exact ⟨fun A G => J A G ∧ equal (Z A) (Z G),
      fun P empty add => add i j J Z hi step z (old P empty add),
      fun G g p => read G g (back F G f g p.1 p.2)⟩
  intro i j a b S M B Y Z V hi step ha next m read left right law
  refine ⟨rc_succ hi step,fun P leaf ask => ask a b B Y Z V ha next read.1
    (left.2.1 P leaf ask) (right.2.1 P leaf ask) law,?_⟩
  intro K ready F f
  have chosen : ∃ H, bundle S i H ∧ ∀ G, binary d R G → H F G →
      (B F ↔ B G) → equal (V F) (V G) := by
    rcases read.1 F f with yes|no
    · obtain ⟨H,pack,back⟩ := left.2.2 K ready F f
      refine ⟨H,pack,?_⟩
      intro G g h same u v
      exact ((law F f).1 yes u v).trans ((back G g h u v).trans
        ((law G g).1 (same.mp yes) u v).symm)
    obtain ⟨H,pack,back⟩ := right.2.2 K ready F f
    refine ⟨H,pack,?_⟩
    intro G g h same u v
    exact ((law F f).2 no u v).trans ((back G g h u v).trans
      ((law G g).2 (fun bg => no (same.mpr bg)) u v).symm)
  obtain ⟨H,pack,back⟩ := chosen
  exact ⟨fun A G => H A G ∧ equal (M A) (M G),
    fun P empty add => add i j H M hi step m (pack P empty add),
    fun G g p => back G g p.1 (read.2 F G f g p.2)⟩

#print axioms branch_run_bundle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
