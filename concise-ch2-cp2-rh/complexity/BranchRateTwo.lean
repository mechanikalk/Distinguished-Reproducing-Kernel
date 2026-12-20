import BranchRateImage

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

/-- If the two answers at a single parent each suffice for a fixed
    eligible candidate, one question at that parent returns a witness.
    Its supplied table is the reference or a blank according to the bit. -/
theorem branch_rate_two (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let supplied := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → named (W F)
    let offers := fun d R W => ∃ V, supplied d R V ∧ cells d R V ∧ derives d R V W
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
    let pathAt := fun d R k h Y => flexible k h (binary d R) (offers d R) Y
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let solvesAt := fun d R m S k h V =>
      ∃ W, pathAt d R k h W ∧ serves d R m S V W
    ∀ d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A U B,
      legal d R m S V → level d R A → level m S U → level m S B →
      (∀ F, binary d R F → F A → V F U) →
      (∀ F, binary d R F → ¬ F A → V F B) →
      solvesAt d R m S e e V := by
  intro equal move stage level stable binary derives cells blank named supplied offers enlarge mix
  intro probe routes fresh flexible pathAt sameOn admissibleAnswers legal finds serves solvesAt
  intro d R m S V A U B ok a u b yes no
  let M := fun (F : (X → X → Prop) → Prop) i j => F A ∧ Q i j
  let W := fun (F : (X → X → Prop) → Prop) i j => (F A ∧ U i j) ∨ (¬ F A ∧ B i j)
  have ready : offers d R M := by
    refine ⟨M,?_,?_,fun _ _ _ _ eq => eq⟩
    · intro F f
      rcases f.2 A a with p|n
      · exact .inl (views_congr (views_self Q) (fun _ _ =>
          ⟨fun q => ⟨p,q⟩,fun z => z.2⟩))
      exact .inr (fun _ _ z => n z.1)
    intro F _ i j
    exact ⟨A,a,fun G _ same =>
      ⟨fun z => ⟨same.mp z.1,z.2⟩,fun z => ⟨same.mpr z.1,z.2⟩⟩⟩
  have bit : probe (binary d R) M (fun F => F A) := by
    refine ⟨fun F f => f.2 A a,?_⟩
    intro F G _ _ eq
    exact ⟨fun y => ((eq e e).mp ⟨y,ee⟩).1,fun y => ((eq e e).mpr ⟨y,ee⟩).1⟩
  have gate (F : (X → X → Prop) → Prop) := branch_gate X (F A) (F A) U B U B
  refine ⟨W,?_,?_⟩
  · intro P stop _ _ ask
    have zero : rc_count Q e o o := rc_null am_refl
    have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
    exact ask o e o e (binary d R) (offers d R) M (fun F => F A) (fun _ => U) (fun _ => B)
      W zero step zero step ready bit (stop o o _ _ U zero zero) (stop o o _ _ B zero zero)
      (fun F _ => ⟨(gate F).1,(gate F).2.1⟩)
  intro F f
  have give (T : X → X → Prop) (t : level m S T) (hit : V F T) (eq : equal (W F) T) :
      level m S (W F) ∧ (finds m S (V F) → V F (W F)) := by
    have same : equal T (W F) := fun i j => (eq i j).symm
    exact ⟨branch_change Q e o m S T (W F) t same,fun _ => ((ok.1 F f).1 T _ t same).mp hit⟩
  rcases f.2 A a with p|n
  · exact give U u (yes F f p) ((gate F).1 p)
  exact give B b (no F f n) ((gate F).2.1 n)

#print axioms branch_rate_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
