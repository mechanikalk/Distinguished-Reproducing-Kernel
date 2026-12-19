import BranchWireCapacity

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

/-- For every visible record the same orientation works. Its child
    depends only on the parent answers and the paired reading gives
    back the original record after reversal. -/
theorem branch_wire_secure (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
    let secured := fun d R c W => ∃ Z, fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W
    ∀ lift, orients lift → ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ d R W, (expresses d R b W ↔ secured d R c W) ∧
        (expresses d R b W → ∃ Y Z, fits d R b Y ∧ visible d R Y ∧
          fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W ∧
          ∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧ equal (cross (across Z F)) (Y F)) := by
  intro equal move stage level stable binary sameOn fits derives root orients opposite cross
  intro paired across visible expresses secured
  intro lift up b c hb bb d R W
  have make : expresses d R b W → ∃ Y Z, fits d R b Y ∧ visible d R Y ∧
      fits d R c Z ∧ visible d R Z ∧ derives d R (across Z) W ∧
      ∀ F, binary d R F → equal (Z F) (lift (Y F)) ∧ equal (cross (across Z F)) (Y F) := by
    rintro ⟨Y,bound,seen,read⟩
    obtain ⟨fit,child,both⟩ := branch_local_lift w ee back face sq miss lift up b c hb bb d R Y bound
    refine ⟨Y,fun F => lift (Y F),bound,seen,fit,?_,?_,?_⟩
    · intro F G f g eq
      exact (up.2 _ _ (branch_last Q e o b Q _ (bound F f))
        (branch_last Q e o b Q _ (bound G g))).mpr (seen F G f g eq)
    · exact fun F G f g eq => read F G f g ((both F G f g).mp eq)
    exact fun F f => ⟨fun _ _ => Iff.rfl,(child F f).2⟩
  refine ⟨⟨?_,?_⟩,make⟩
  · intro ok
    obtain ⟨_,Z,_,_,fit,seen,read,_⟩ := make ok
    exact ⟨Z,fit,seen,read⟩
  rintro ⟨Z,fit,seen,read⟩
  have project (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    (branch_project w b c hb bb Q (Z F)).mp (fit F f)
  refine ⟨fun F => ReadThrough Q (Z F) (Z F),fun F f => (project F f).2,?_,?_⟩
  · exact fun F G f g same => branch_product_congr (Q:=Q)
      (seen F G f g same) (seen F G f g same)
  intro F G f g eq
  have law := branch_paired_reading w ee back face sq miss (Z F) (project F f).1
  exact read F G f g (((law.2.2.2 (Z G) (project G g).1).2.1).mpr eq)

#print axioms branch_wire_secure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
