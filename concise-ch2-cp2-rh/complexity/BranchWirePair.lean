import BranchWireHistory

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

/-- A record over the unit can be read through pairing at the
    doubled level. Conversely, squaring any record at that level
    retains every distinction visible through its paired reading. -/
theorem branch_wire_pair (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let recordsAt := fun d R b W => ∃ Y, fits d R b Y ∧ derives d R Y W
    let crossesAt := fun d R b W => ∃ Z, fits d R b Z ∧ derives d R (across Z) W
    ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ d R W, recordsAt d R b W ↔ crossesAt d R c W := by
  intro equal move stage level stable binary fits derives opposite cross paired across
  intro recordsAt crossesAt b c hb bb d R W
  constructor
  · rintro ⟨Y,bound,read⟩
    obtain ⟨Z,fit,_,same⟩ := branch_protect_record w ee back face sq miss turn b c hb bb d R Y bound
    exact ⟨Z,fit,fun F G f g eq => read F G f g ((same F G f g).mp eq)⟩
  rintro ⟨Z,bound,read⟩
  have project (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    (branch_project w b c hb bb Q (Z F)).mp (bound F f)
  refine ⟨fun F => ReadThrough Q (Z F) (Z F),fun F f => (project F f).2,?_⟩
  intro F G f g eq
  have law := branch_paired_reading w ee back face sq miss (Z F) (project F f).1
  exact read F G f g (((law.2.2.2 (Z G) (project G g).1).2.1).mpr eq)

#print axioms branch_wire_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
