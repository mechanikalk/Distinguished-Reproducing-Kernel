import BranchFullOpposite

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

/-- Choose one oriented child of each record. Reversing the paired
    reading of the child gives back the record itself on every input.
    No additional answer from the input is needed. -/
theorem branch_protect_record (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let protects := fun d R b (W Z : ((X → X → Prop) → Prop) → X → X → Prop) =>
      fits d R b Z ∧ (∀ F, binary d R F → root (W F) (Z F) ∧ equal (cross (across Z F)) (W F)) ∧
        ∀ F G, binary d R F → binary d R G →
          (equal (across Z F) (across Z G) ↔ equal (W F) (W G))
    ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ d R W, fits d R b W → ∃ Z, protects d R c W Z := by
  intro equal move stage level stable binary fits root opposite cross paired across protects
  intro b c hb bb d R W bound
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  let Z := fun F => lift (W F)
  have child (F : (X → X → Prop) → Prop) (f : binary d R F) : root (W F) (Z F) :=
    up _ (branch_last Q e o b Q _ (bound F f))
  have read := branch_paired_reading w ee back face sq miss
  refine ⟨Z,fun F f => (branch_root_level w b c hb bb Q _ _ (child F f)).mpr (bound F f),?_,?_⟩
  · intro F f
    have u := child F f
    exact ⟨u,fun i j => ((read _ u.1).2.2.1 i j).trans (u.2 i j)⟩
  intro F G f g
  have u := child F f
  have v := child G g
  refine ((read _ u.1).2.2.2 _ v.1).2.1.trans ?_
  exact ⟨fun eq i j => (u.2 i j).symm.trans ((eq i j).trans (v.2 i j)),
    fun eq i j => (u.2 i j).trans ((eq i j).trans (v.2 i j).symm)⟩

#print axioms branch_protect_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
