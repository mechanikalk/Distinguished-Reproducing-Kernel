import BranchRunAppend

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

/-- A leaf uses a single live table controlled by its parent.
    Reading the paired table at the unit after crossing back
    chooses the tag for the report. -/
theorem branch_run_leaf (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let tags := fun (name : (X → X → Prop) → Prop → X → X → Prop) =>
      (∀ A, SameViews Q A → ∀ p : Prop, (p ∨ ¬ p) → root A (name A p)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → ∀ p q : Prop, (p ∨ ¬ p) → (q ∨ ¬ q) →
        (equal (name A p) (name B q) ↔ equal A B ∧ (p ↔ q))
    let report := fun (name : (X → X → Prop) → Prop → X → X → Prop)
        (Y : ((X → X → Prop) → Prop) → X → X → Prop) F => name (Y F) (F (Y F))
    ∀ name, tags name → ∀ d R A, level d R A →
      ∀ S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ W, initial d R W → S W) → ∀ i j, SameRow Q i o → IntrinsicSum Q i e j →
          runs d R e j S (report name (fun _ => A)) := by
  intro equal move stage level stable binary derives put combines reads runs fixedAt initial
  intro root tags report name tag d R A a S start i j zero step
  obtain ⟨D,_,bit⟩ := branch_unit_bit w ee back face sq miss
  let N := fun (F : (X → X → Prop) → Prop) x y => (F A ∧ Q x y) ∨ (¬ F A ∧ D x y)
  have ready : S N := by
    refine start N ⟨A,a,?_⟩
    intro F G f g same
    exact ((bit (F A) (f.2 A a)).2.2 (G A) (g.2 A a)).mpr same
  let opposite := fun x y => ∃ a b c g,
    ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
    ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
    IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
  let cross := fun (U : X → X → Prop) x y => ∃ z, opposite x z ∧ U z y
  let B := fun F => cross (ReadThrough Q (N F) (cross (N F))) e e
  have pair := (branch_paired_unit w ee back face sq miss d R (fun F => F A)
    (fun _ f => f.2 A a)).2
  have test (F : (X → X → Prop) → Prop) (f : binary d R F) : B F ↔ F A := by
    have data := bit (F A) (f.2 A a)
    exact (pair (N F) data.1).2.2.trans data.2.1
  have read : reads d R N B := by
    constructor
    · intro F f
      rcases f.2 A a with yes|no
      · exact .inl ((test F f).mpr yes)
      exact .inr (fun h => no ((test F f).mp h))
    intro F G f g eq
    have same := ((bit (F A) (f.2 A a)).2.2 (G A) (g.2 A a)).mp eq
    exact (test F f).trans (same.trans (test G g).symm)
  intro P leaf _ ask
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  refine ask o e i j S N B (fun _ => name A (Q e e)) (fun _ => name A (¬ Q e e))
    (report name (fun _ => A)) (rc_null am_refl) oe (rc_null zero) step ready read
    (leaf o i S _ am_refl zero) (leaf o i S _ am_refl zero) ?_
  intro F f
  have live := branch_last Q e o d R A a
  have cmp := tag.2 A A live live (F A)
  have self : equal A A := fun _ _ => Iff.rfl
  constructor
  · intro yes
    exact (cmp (Q e e) (f.2 A a) (.inl ee)).mpr
      ⟨self,fun _ => ee,fun _ => (test F f).mp yes⟩
  intro no
  exact (cmp (¬ Q e e) (f.2 A a) (.inr (fun h => h ee))).mpr
    ⟨self,fun h => (no ((test F f).mpr h)).elim,fun h => (h ee).elim⟩

#print axioms branch_run_leaf
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
