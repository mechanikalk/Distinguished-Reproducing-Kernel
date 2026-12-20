import BranchSparseForm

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

/-- Distinguishing the empty marking alone already forces
    the condition for transporting every mark. Only the cell on
    the reached inputs is tested in the necessary direction. -/
theorem branch_sparse_decision (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let orients := fun (lift : ((X → X → Prop) → X → X → Prop)) =>
      (∀ A, SameViews Q A → root A (lift A)) ∧
      ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B)
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let answersAny := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → appears d R F (unpack (W F))
    let saysYes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, C F → C G → equal (unpack (W F)) (unpack (W G)) → (finds d R F ↔ finds d R G)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C, basic d R C → (∀ F, C F → binary d R F) →
        ((∃ W, takes d R C W ∧ saysYes d R C W) ↔ ∀ F, C F → sparse d R F) ∧
        ((∃ W, takes d R C W ∧ answersAny d R C W) ↔ ∀ F, C F → sparse d R F) ∧
        ((∀ F, C F → sparse d R F) →
          ∀ lift, orients lift → takes d R C (stream d R lift) ∧
            answersAny d R C (stream d R lift) ∧ saysYes d R C (stream d R lift)) := by
  intro equal move stage level stable binary finds opposite cross paired
  intro blank named root orients off point stream sparse basic localCells
  intro unpack contact appears takes answersAny saysYes
  intro t n d two power R r C base inputs
  have detect (W : ((X → X → Prop) → Prop) → X → X → Prop)
      (all : answersAny d R C W) : saysYes d R C W := by
    intro F G f g eq
    constructor
    · rintro ⟨A,a,x⟩
      obtain ⟨i,j,h,z⟩ := ((all F f).2 A a).mp x
      exact ⟨A,a,((all G g).2 A a).mpr ⟨i,j,h,(eq i j).mp z⟩⟩
    rintro ⟨A,a,x⟩
    obtain ⟨i,j,h,z⟩ := ((all G g).2 A a).mp x
    exact ⟨A,a,((all F f).2 A a).mpr ⟨i,j,h,(eq i j).mpr z⟩⟩
  have need (W : ((X → X → Prop) → Prop) → X → X → Prop) (h : takes d R C W)
      (test : saysYes d R C W) : ∀ F, C F → sparse d R F := by
    refine branch_sparse_block w ee d R C W base inputs h.2 h.1 ?_
    intro A a eq
    have flip := branch_cross_congr Q e o f
    have through := flip _ _ (branch_product_congr (Q:=Q) eq (flip _ _ eq))
    obtain ⟨_,_,no⟩ := (test _ _ base.1 (base.2 A a) through).mpr ⟨A,a,fun _ _ => Iff.rfl⟩
    exact no ee
  have give (unique : ∀ F, C F → sparse d R F) (lift : (X → X → Prop) → X → X → Prop)
      (up : orients lift) :
      takes d R C (stream d R lift) ∧ answersAny d R C (stream d R lift) ∧
        saysYes d R C (stream d R lift) := by
    have form := branch_sparse_form w ee back face sq miss turn t n d two power R r lift up
    have all : answersAny d R C (stream d R lift) :=
      fun F h => ((form F (inputs F h)).2.1 (unique F h)).2
    refine ⟨⟨?_,fun F h => (form F (inputs F h)).1.mpr (unique F h)⟩,all,detect _ all⟩
    intro F h i j
    obtain ⟨A,a,read⟩ :=
      (branch_sparse_cells w ee back face sq miss t n d two power R r lift up).1 i j
    exact ⟨A,a,fun G g => read F G (inputs F h) (inputs G g)⟩
  obtain ⟨lift,up⟩ := branch_orientation w ee face turn
  refine ⟨⟨?_,fun one => ⟨_,(give one lift up).1,(give one lift up).2.2⟩⟩,
    ⟨?_,fun one => ⟨_,(give one lift up).1,(give one lift up).2.1⟩⟩,give⟩
  · rintro ⟨W,h,k⟩
    exact need W h k
  rintro ⟨W,h,k⟩
  exact need W h (detect W k)

#print axioms branch_sparse_decision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
