import BranchWirePair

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

/-- An arbitrary record of a visible result might distinguish names
    of the same input. Select one of its values on each full answer
    pattern, preserving both the level and the ability to read the result. -/
theorem branch_wire_stable (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let outputs := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) T =>
      ∃ F, binary d R F ∧ equal (W F) T
    let archive := fun d R b (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      fits d R b Y ∧ reflects d R Y ∧ ∀ T, outputs d R Y T ↔ level b Q T
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let recordsAt := fun d R b W => ∃ Y, fits d R b Y ∧ derives d R Y W
    let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
    ∀ t d b, IntrinsicSum Q e e t → rpow_at Q e o t d b →
      ∀ R M, archive d R b M → ∀ a W,
        (visible d R W ∧ recordsAt d R a W ↔ expresses d R a W) := by
  intro equal move stage level stable binary sameOn fits derives reflects outputs archive visible
  intro recordsAt expresses
  intro t d b two count R M book a W
  constructor
  · rintro ⟨stableW,Y,bound,read⟩
    let images := fun A T => ∃ G, binary d R G ∧ equal (M G) A ∧ equal (Y G) T
    have total (A : X → X → Prop) (u : level b Q A) : ∃ T, images A T := by
      obtain ⟨G,g,eq⟩ := (book.2.2 A).mpr u
      exact ⟨Y G,G,g,eq,fun _ _ => Iff.rfl⟩
    have carry (A B T : X → X → Prop) (_ : level b Q A) (_ : level b Q B)
        (eq : equal A B) (atA : images A T) : images B T := by
      obtain ⟨G,g,p,q⟩ := atA
      exact ⟨G,g,fun i j => (p i j).trans (eq i j),q⟩
    obtain ⟨get,hit,matchG⟩ := branch_wire_select w b (branch_power_cancel w two count).1 _
      (branch_index_level w ee t d b two count Q (views_self Q))
      (fun A U u v => (branch_table_test w ee b Q A u).2 U v) images total carry
    let V := fun F => get (M F)
    have atV (F : (X → X → Prop) → Prop) (f : binary d R F) :
        ∃ G, binary d R G ∧ equal (Y G) (V F) ∧ equal (W G) (W F) := by
      obtain ⟨T,⟨G,g,p,q⟩,same⟩ := hit _ (book.1 F f)
      exact ⟨G,g,fun i j => (q i j).trans (same i j).symm,
        stableW G F g f ((book.2.1 G F g f).mp p)⟩
    refine ⟨V,?_,?_,?_⟩
    · intro F f
      obtain ⟨G,g,eq,_⟩ := atV F f
      exact branch_change Q e o a Q _ _ (bound G g) eq
    · intro F G f g same
      exact matchG _ _ (book.1 F f) (book.1 G g) ((book.2.1 F G f g).mpr same)
    intro F G f g eq
    obtain ⟨J,j,jy,jw⟩ := atV F f
    obtain ⟨K,k,ky,kw⟩ := atV G g
    have same := read J K j k (fun x y =>
      (jy x y).trans ((eq x y).trans (ky x y).symm))
    exact fun x y => (jw x y).symm.trans ((same x y).trans (kw x y))
  rintro ⟨Y,bound,seen,read⟩
  exact ⟨fun F G f g same => read F G f g (seen F G f g same),Y,bound,read⟩

#print axioms branch_wire_stable
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
