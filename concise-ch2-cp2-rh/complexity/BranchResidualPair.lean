import BranchResidualCompose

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

/-- Squaring and pairing a visible reading leave the same choices
    for any supplementary reading. One binary reading suffices to
    recover the original value alongside its square. -/
theorem branch_residual_pair (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let squareOf := fun (Y : ((X → X → Prop) → Prop) → X → X → Prop) F =>
      ReadThrough Q (Y F) (Y F)
    ∀ t b c, IntrinsicSum Q e e t → rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ d R Y, fits d R c Y → visible d R Y →
        fits d R b (squareOf Y) ∧ visible d R (squareOf Y) ∧
        after d R c Q (pinned Y) (squareOf Y) t ∧
        ∀ m S V a, (after d R m S V (across Y) a ↔ after d R m S V (squareOf Y) a) ∧
          (after d R m S V (squareOf Y) a → after d R m S V Y a) := by
  intro equal move stage level stable binary sameOn finds fits visible together after
  intro opposite cross paired across pinned squareOf
  intro t b c two hb twice d R Y fit seen
  have project (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    (branch_project w b c hb twice Q (Y F)).mp (fit F f)
  have same (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G) :
      equal (across Y F) (across Y G) ↔ equal (squareOf Y F) (squareOf Y G) :=
    ((branch_paired_reading w ee back face sq miss _ (project F f).1).2.2.2
      _ (project G g).1).2.1
  have pass (m : X) (S : X → X → Prop)
      (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) (a : X)
      (A B : ((X → X → Prop) → Prop) → X → X → Prop)
      (read : ∀ F G, binary d R F → binary d R G → equal (B F) (B G) → equal (A F) (A G)) :
      after d R m S V A a → after d R m S V B a := by
    rintro ⟨Z,z,vis,both⟩
    refine ⟨Z,z,vis,?_⟩
    intro F f
    obtain ⟨U,u,all⟩ := both F f
    exact ⟨U,u,fun G g eq => all G g (read F G f g eq)⟩
  refine ⟨fun F f => (project F f).2,?_,?_,?_⟩
  · intro F G f g eq
    have agree := seen F G f g eq
    exact branch_product_congr (Q:=Q) agree agree
  · obtain ⟨Z,z,vis,cmp,_⟩ :=
      branch_span_repair w ee back face sq miss turn t b c two hb twice d R Y fit seen
    refine ⟨Z,z,vis,?_⟩
    intro F f
    refine ⟨Y F,fit F f,?_⟩
    intro G g sqEq bitEq _
    have eq := (cmp F G f g).mpr ⟨(same F G f g).mpr sqEq,bitEq⟩
    exact fun i j => (eq i j).symm
  intro m S V a
  exact ⟨⟨pass m S V a (across Y) (squareOf Y) (fun F G f g => (same F G f g).mpr),
      pass m S V a (squareOf Y) (across Y) (fun F G f g => (same F G f g).mp)⟩,
    pass m S V a (squareOf Y) Y (fun _ _ _ _ eq => branch_product_congr (Q:=Q) eq eq)⟩

#print axioms branch_residual_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
