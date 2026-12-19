import BranchFreshDepth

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

/-- At each reached set one may add any supplied table whose
    individual entries are fixed by available readings. Such an addition
    consumes neither allowance in this comparison. -/
theorem branch_fresh_reduce (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let localOn := fun d R (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → C (g F)) ∧
      ∀ M, S M → initial d R (fun F => M (g F))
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
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let reduces := fun d R k C S (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ g, localOn d R C S g → direct d R k (fun F => W (g F))
    ∀ d R k h C L W, flexible k h C L W → reduces d R k C L W := by
  intro equal move stage level stable binary fixedAt initial localOn blank named enlarge mix probe
  intro routes fresh flexible direct reduces
  intro d R k h C L W path
  have both : flexible k h C L W ∧ reduces d R k C L W := by
    refine path (fun i a D S V => flexible i a D S V ∧ reduces d R i D S V) ?_ ?_ ?_ ?_
    · intro i a D S T hi ha
      exact ⟨fun _ leaf _ _ _ => leaf i a D S T hi ha,fun _ _ _ leaf _ => leaf i T hi⟩
    · intro i a D S V U add prior
      refine ⟨fun P leaf extra join ask => extra i a D S V U add (prior.1 P leaf extra join ask),?_⟩
      intro g active
      exact prior.2 g (branch_fresh_pull w ee d R D S g active V add)
    · intro i j a D S Y Z V U hi step y z law prior
      have run : flexible j a D S U := fun P leaf extra join ask =>
        join i j a D S Y Z V U hi step y z law (prior.1 P leaf extra join ask)
      refine ⟨run,?_⟩
      intro g active
      obtain ⟨A,u,split⟩ := branch_local_combine w ee d R D S g active Y Z V y z law
      refine branch_direct_step Q e o ee d R i j hi step A u _ ?_
      intro p bit
      obtain ⟨rest,kept⟩ := split p bit
      refine ⟨_,prior.2 _ rest,?_⟩
      intro F f hit
      exact branch_fresh_agreement Q e o j a D S U run _ _ (active.1 F f) (rest.1 F f)
        (kept F f hit)
    intro i j a b D S M B Y Z V hi step ha next m test left right law
    have run : flexible j b D S V := fun P leaf extra join ask =>
      ask i j a b D S M B Y Z V hi step ha next m test
        (left.1 P leaf extra join ask) (right.1 P leaf extra join ask) law
    refine ⟨run,?_⟩
    intro g active
    obtain ⟨A,u,split⟩ := branch_local_question w ee d R D S g active M B m test
    refine branch_direct_step Q e o ee d R i j hi step A u _ ?_
    intro p bit
    obtain ⟨kept,side⟩ := split p bit
    have agree := branch_fresh_agreement Q e o j b D S V run
    rcases side with yes|no
    · refine ⟨_,left.2 _ yes,?_⟩
      intro F f hit
      obtain ⟨there,take⟩ := yes.1 F f
      have eq := agree _ _ (active.1 F f) there (kept F f hit)
      exact fun x y => (eq x y).trans ((law _ there).1 take x y)
    refine ⟨_,right.2 _ no,?_⟩
    intro F f hit
    obtain ⟨there,take⟩ := no.1 F f
    have eq := agree _ _ (active.1 F f) there (kept F f hit)
    exact fun x y => (eq x y).trans ((law _ there).2 take x y)
  exact both.2

#print axioms branch_fresh_reduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
