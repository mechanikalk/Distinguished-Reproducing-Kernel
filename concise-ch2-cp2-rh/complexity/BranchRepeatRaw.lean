import BranchRepeatReverse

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

/-- On sparse inputs the original marked parents already supply a table.
    Every oriented stream returns this same table after unpacking. -/
theorem branch_repeat_raw (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let unpack := fun (T : X → X → Prop) => cross (paired T)
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C : ((X → X → Prop) → Prop) → Prop,
        (∀ F, C F → binary d R F) → (∀ F, C F → sparse d R F) →
          takes d R C (raw d R) ∧ ∀ lift, orients lift → ∀ F, C F →
            equal (unpack (stream d R lift F)) (raw d R F) := by
  intro equal move stage level stable binary opposite cross paired
  intro blank named root orients stream sparse unpack raw localCells takes
  intro t n d two power R r C inputs one
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hd := (branch_count w two power).1
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
    intro F f i j
    have hit := (branch_query w ee back face sq miss Q (views_self Q) i j).2.1 i
      (fun _ => Iff.rfl)
    have law (G : (X → X → Prop) → Prop) (g : C G) :
        raw d R G i j ↔ level d R (target Q i j) ∧ G (target Q i j) := by
      constructor
      · rintro ⟨A,a,x,h⟩
        have eq := (hit.2 A (branch_last Q e o d R A a)).mp h
        exact ⟨branch_change Q e o d R A _ a (fun u v => (eq u v).symm),
          ((inputs G g).1 _ A eq).mpr x⟩
      rintro ⟨a,x⟩
      exact ⟨_,a,x,hit.1⟩
    rcases (branch_query_test w ee back face sq miss d hd R Q r (views_self Q) i j).1 with yes|no
    · refine ⟨_,yes,?_⟩
      intro G g same
      refine (law F f).trans (Iff.trans ?_ (law G g).symm)
      exact ⟨fun x => ⟨yes,same.mp x.2⟩,fun x => ⟨yes,same.mpr x.2⟩⟩
    refine ⟨pick R F,(rule R F r (inputs F f)).1,?_⟩
    intro G g _
    exact ⟨fun x => (no ((law F f).mp x).1).elim,fun x => (no ((law G g).mp x).1).elim⟩
  · intro F f
    have native := branch_sparse_native w ee back face sq miss turn t n d two power R r F (inputs F f)
    exact (native.2.1.mp (one F f)).1
  intro lift up F f
  have form := branch_sparse_form w ee back face sq miss turn t n d two power R r lift up F (inputs F f)
  exact (form.2.1 (one F f)).1

#print axioms branch_repeat_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
