import BranchInterleavedReturn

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

/-- Every question depending on one available table can be returned
    at the paired unit entry of a table available at the same step.
    This counts combinations and questions. It assigns no bound to
    the work of reading a function of one table. -/
theorem branch_run_route (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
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
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let answers := fun d R W B =>
      reads d R W B ∧ ∀ F, binary d R F →
        SameViews Q (W F) ∧ (cross (paired (W F)) e e ↔ B F)
    let routed := fun d R k h L W =>
      ∀ P : X → X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i a S T, SameRow Q i o → SameRow Q a o → P i a S (fun _ => T)) →
        (∀ i j a (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i a (put d R S V) U → P j a S U) →
        (∀ i j a b (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) M B Y Z V,
          rc_count Q e o i → IntrinsicSum Q i e j →
          rc_count Q e o a → IntrinsicSum Q a e b →
          S M → answers d R M B → P i a S Y → P i a S Z →
          (∀ F, binary d R F → (B F → equal (V F) (Y F)) ∧ (¬ B F → equal (V F) (Z F))) →
          P j b S V) → P k h L W
    ∀ d R k h W,
      (runs d R k h (initial d R) W ↔ routed d R k h (initial d R) W) := by
  intro equal move stage level stable binary derives put combines reads runs fixedAt initial
  intro opposite cross paired answers routed
  intro d R k h W
  let closedUnder := fun S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) =>
    ∀ M V, S M → derives d R M V → S V
  have initialClosed : closedUnder (initial d R) := by
    rintro M V ⟨A,a,one⟩ eq
    exact ⟨A,a,fun F G f g same => eq F G f g (one F G f g same)⟩
  have extend (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V : (((X → X → Prop) → Prop) → X → X → Prop))
      (closed : closedUnder S) : closedUnder (put d R S V) := by
    rintro M U (earlier|last) eq
    · exact .inl (closed M U earlier eq)
    exact .inr (fun F G f g same => eq F G f g (last F G f g same))
  constructor
  · intro path
    obtain ⟨D,_,bit⟩ := branch_unit_bit w ee back face sq miss
    refine path (fun i a S V => closedUnder S → routed d R i a S V) ?_ ?_ ?_ initialClosed
    · exact fun i a S T io ao _ _ leaf _ _ => leaf i a S T io ao
    · intro i j a S Y Z V U hi step y z law run closed P leaf join ask
      exact join i j a S Y Z V U hi step y z law (run (extend S V closed) P leaf join ask)
    intro i j a b S M B Y Z V hi step ha next m read left right law closed P leaf join ask
    let N := fun F i j => (B F ∧ Q i j) ∨ (¬ B F ∧ D i j)
    have eq (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :
        equal (N F) (N G) ↔ (B F ↔ B G) := (bit _ (read.1 F f)).2.2 _ (read.1 G g)
    have here := closed M N m (fun F G f g same => (eq F G f g).mpr (read.2 F G f g same))
    have via := (branch_paired_unit w ee back face sq miss d R B read.1).2
    refine ask i j a b S N B Y Z V hi step ha next here ⟨⟨read.1,fun F G f g => (eq F G f g).mp⟩,?_⟩
      (left closed P leaf join ask) (right closed P leaf join ask) law
    intro F f
    have tag := bit _ (read.1 F f)
    exact ⟨tag.1,(via _ tag.1).2.2.trans tag.2.1⟩
  intro path P leaf join ask
  exact path P leaf join (fun i j a b S M B Y Z V hi step ha next m answer =>
    ask i j a b S M B Y Z V hi step ha next m answer.1)

#print axioms branch_run_route
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
