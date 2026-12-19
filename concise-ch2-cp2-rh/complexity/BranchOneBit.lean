import BranchReversible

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

/-- A selector fixes a parent by its response to the empty input.
    Together with the answer at that parent, the product determines
    every answer, even when the product alone cannot detect emptiness. -/
theorem branch_one_bit (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    ∀ d R W, balanced d R W → selects d R W → ∃ A, level d R A ∧
      ∀ F G, binary d R F → binary d R G →
        (sameOn d R F G ↔ equal (W F) (W G) ∧ (F A ↔ G A)) := by
  intro equal move stage level stable binary finds sameOn shuffle balanced selects
  let off := fun _ : X → X → Prop => ¬ Q e e
  intro d R W law pick
  obtain ⟨get,selectW⟩ := pick
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  let A := get (W off)
  have a : level d R A := (selectW off zero (W off) (fun _ _ => Iff.rfl)).1
  have congr := (branch_nested_inputs w ee d R W law).1
  have sub (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G)
      (eq : equal (W F) (W G)) (atA : F A → G A)
      (V : X → X → Prop) (v : level d R V) (p : F V) : G V := by
    let H := fun U => F U ∧ ¬ G U
    let J := fun U => G U ∧ ¬ F U
    have h : binary d R H := branch_test_difference Q e o d R F G f g
    have j : binary d R J := branch_test_difference Q e o d R G F g f
    have swap : shuffle d R F J G H := by
      intro U u
      rcases f.2 U u with x|x
      · rcases g.2 U u with y|y
        · exact .inl ⟨⟨fun _ => y,fun _ => x⟩,
            ⟨fun z => (z.2 x).elim,fun z => (z.2 y).elim⟩⟩
        exact .inr ⟨⟨fun z => ⟨z,y⟩,fun z => z.1⟩,
          ⟨fun z => z.1,fun z => (y z).elim⟩⟩
      exact .inr ⟨⟨fun z => (x z).elim,fun z => z.1⟩,
        ⟨fun z => z.1,fun z => ⟨z,x⟩⟩⟩
    have step := law.2 F J G H f j g h swap
    have link := branch_product_congr (Q:=Q) eq (show equal (W H) (W H) from fun _ _ => Iff.rfl)
    have cmp := branch_cancel_table w ee (law.1 _ f) (law.1 _ j) (law.1 _ h)
      (fun x y => (step x y).trans (link x y).symm)
    refine (g.2 V v).resolve_right ?_
    intro no
    have yes : finds d R H := ⟨V,v,p,no⟩
    have q := (selectW H h (W H) (fun _ _ => Iff.rfl)).2 yes
    have none : ¬ finds d R J := fun hit => ((selectW J j (W H) cmp).2 hit).2 q.1
    have empty := congr J off j zero (fun U u =>
      ⟨fun z => (none ⟨U,u,z⟩).elim,fun z => (z ee).elim⟩)
    have out : equal (W H) (W off) := fun x y => (cmp x y).symm.trans (empty x y)
    have answer : H A := (selectW H h (W off) out).2 yes
    exact answer.2 (atA answer.1)
  refine ⟨A,a,?_⟩
  intro F G f g
  refine ⟨fun same => ⟨congr F G f g same,same A a⟩,?_⟩
  rintro ⟨eq,atA⟩ U u
  exact ⟨sub F G f g eq atA.mp U u,sub G F g f (fun x y => (eq x y).symm) atA.mpr U u⟩

#print axioms branch_one_bit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
