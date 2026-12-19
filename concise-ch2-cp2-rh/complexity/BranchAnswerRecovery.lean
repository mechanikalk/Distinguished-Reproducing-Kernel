import BranchChainOutputs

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

/-- Difference depends only on two definite answers at the same parent. -/
theorem branch_test_difference (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    ∀ d R F G, binary d R F → binary d R G → binary d R (fun U => F U ∧ ¬ G U) := by
  intro equal move stage level stable binary d R F G f g
  constructor
  · intro U V uv
    have p := f.1 U V uv
    have q := g.1 U V uv
    exact ⟨fun h => ⟨p.mp h.1,fun v => h.2 (q.mpr v)⟩,
      fun h => ⟨p.mpr h.1,fun u => h.2 (q.mp u)⟩⟩
  intro U u
  rcases f.2 U u with p|no
  · rcases g.2 U u with q|q
    · exact .inr (fun h => h.2 q)
    exact .inl ⟨p,q⟩
  exact .inr (fun h => no h.1)

/-- Equal products on two inputs imply equal products on their two
    disjoint differences. If existence and a witness can be recovered
    from the same returned table, both differences must be empty. -/
theorem branch_disjoint_inputs (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    ∀ d R W, balanced d R W → detects d R W → selects d R W → reflects d R W := by
  intro equal move stage level stable binary finds sameOn off shuffle balanced detects selects reflects
  intro d R W law test pick
  obtain ⟨get,selectW⟩ := pick
  have sub (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G)
      (eq : equal (W F) (W G)) (A : X → X → Prop) (a : level d R A) (p : F A) : G A := by
    let H := fun U => F U ∧ ¬ G U
    let J := fun U => G U ∧ ¬ F U
    have h : binary d R H := branch_test_difference Q e o d R F G f g
    have j : binary d R J := branch_test_difference Q e o d R G F g f
    have swap : shuffle d R F J G H := by
      intro U u
      rcases f.2 U u with x|x
      · rcases g.2 U u with y|y
        · exact .inl ⟨⟨fun _ => y,fun _ => x⟩,
            ⟨fun v => (v.2 x).elim,fun v => (v.2 y).elim⟩⟩
        exact .inr ⟨⟨fun z => ⟨z,y⟩,fun z => z.1⟩,
          ⟨fun z => z.1,fun z => (y z).elim⟩⟩
      exact .inr ⟨⟨fun z => (x z).elim,fun z => z.1⟩,
        ⟨fun z => z.1,fun z => ⟨z,x⟩⟩⟩
    have step := law.2 F J G H f j g h swap
    have link := branch_product_congr (Q:=Q) eq (show equal (W H) (W H) from fun _ _ => Iff.rfl)
    have cmp := branch_cancel_table w ee (law.1 _ f) (law.1 _ j) (law.1 _ h)
      (fun x y => (step x y).trans (link x y).symm)
    refine (g.2 A a).resolve_right ?_
    intro no
    have yes : finds d R H := ⟨A,a,p,no⟩
    have need : ¬ equal (W off) (W J) := fun none =>
      (test H h).mp (fun x y => (none x y).trans (cmp x y)) yes
    have q := (selectW H h _ (fun _ _ => Iff.rfl)).2 yes
    exact need ((test J j).mpr (fun hit => ((selectW J j _ cmp).2 hit).2 q.1))
  intro F G f g
  exact ⟨fun eq U u => ⟨sub F G f g eq U u,sub G F g f (fun x y => (eq x y).symm) U u⟩,
    (branch_nested_inputs w ee d R W law).1 F G f g⟩

/-- On the image of a separating map the recovered question is
    definite and equals the original one on the eligible parents.
    Apply the previously constructed selector to that question. -/
theorem branch_output_witness (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let detects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → (equal (W off) (W F) ↔ ¬ finds d R F)
    let selects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∃ get : (X → X → Prop) → X → X → Prop,
        ∀ F, binary d R F → ∀ T, equal (W F) T →
          level d R (get T) ∧ (finds d R F → F (get T))
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ W, balanced d R W →
        (detects d R W ∧ selects d R W ↔ reflects d R W) := by
  intro equal move stage level stable binary finds sameOn off shuffle balanced detects selects reflects
  intro t n d two power R r W law
  refine ⟨fun h => branch_disjoint_inputs w ee d R W law h.1 h.2,?_⟩
  intro faithful
  have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
  constructor
  · intro F f
    refine (faithful off F zero f).trans ⟨?_,?_⟩
    · rintro same ⟨U,u,p⟩
      exact (same U u).mpr p ee
    exact fun no U u => ⟨fun z => (z ee).elim,fun p => (no ⟨U,u,p⟩).elim⟩
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  let recover := fun T U => ∃ F, binary d R F ∧ equal (W F) T ∧ F U
  refine ⟨fun T => pick R (recover T),?_⟩
  intro F f T eq
  have same (U : X → X → Prop) (u : level d R U) : recover T U ↔ F U := by
    refine ⟨?_,fun h => ⟨F,f,eq,h⟩⟩
    rintro ⟨G,g,eG,p⟩
    exact ((faithful G F g f).mp (fun x y => (eG x y).trans (eq x y).symm) U u).mp p
  have good : binary d R (recover T) := by
    constructor
    · intro U V uv
      constructor
      · rintro ⟨G,g,z,p⟩
        exact ⟨G,g,z,(g.1 U V uv).mp p⟩
      rintro ⟨G,g,z,p⟩
      exact ⟨G,g,z,(g.1 U V uv).mpr p⟩
    intro U u
    rcases f.2 U u with p|no
    · exact .inl ((same U u).mpr p)
    exact .inr (fun h => no ((same U u).mp h))
  obtain ⟨a,test,_⟩ := rule R _ r good
  refine ⟨a,?_⟩
  rintro ⟨U,u,p⟩
  exact (same _ a).mp (test.mpr ⟨U,u,(same U u).mpr p⟩)

#print axioms branch_test_difference
#print axioms branch_disjoint_inputs
#print axioms branch_output_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
