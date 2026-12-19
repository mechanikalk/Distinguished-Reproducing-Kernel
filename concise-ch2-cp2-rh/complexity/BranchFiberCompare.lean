import BranchFiberRestrict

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

/-- On a doubled level the opposite lies on the same level. This
    supplies both comparison tests and the test after pairing. -/
theorem branch_fiber_compare (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let tested := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) ∨ ¬ equal (Y F) (Y G)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    let oppositeTest := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (cross (Y F)) (Y G) ∨ ¬ equal (cross (Y F)) (Y G)
    ∀ b c, rc_count Q e o b → IntrinsicSum Q b b c →
      ∀ d R T Y, visible d R Y → (∀ F, binary d R F → level c T (Y F)) →
        (∀ F, binary d R F → SameViews Q (Y F)) ∧
        tested d R Y ∧ oppositeTest d R Y ∧ visible d R (across Y) ∧ tested d R (across Y) := by
  intro equal move stage level stable binary sameOn visible tested opposite cross paired across
  intro oppositeTest
  intro b c hb bb d R T Y seen bound
  have live (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    branch_last Q e o c T _ (bound F f)
  have pair := branch_paired_reading w ee back face sq miss
  have other (F : (X → X → Prop) → Prop) (f : binary d R F) : level c T (cross (Y F)) := by
    have valid := (branch_crossing w ee back face sq miss _ (live F f)).1
    have eq := (pair _ (live F f)).2.2.2 _ valid
    have sqEq := eq.2.1.mp (eq.2.2.mpr (.inr (fun _ _ => Iff.rfl)))
    have proj := branch_project w b c hb bb T
    exact (proj _).mpr ⟨valid,branch_change Q e o b T _ _ ((proj _).mp (bound F f)).2 sqEq⟩
  have test : tested d R Y :=
    fun F G f g => (branch_table_test w ee c T _ (bound F f)).2 _ (bound G g)
  have opp : oppositeTest d R Y :=
    fun F G f g => (branch_table_test w ee c T _ (other F f)).2 _ (bound G g)
  refine ⟨live,test,opp,?_,?_⟩
  · intro F G f g same
    exact ((pair _ (live F f)).2.2.2 _ (live G g)).2.2.mpr (.inl (seen F G f g same))
  intro F G f g
  have law := ((pair _ (live F f)).2.2.2 _ (live G g)).2.2
  rcases test F G f g with yes|no
  · exact .inl (law.mpr (.inl yes))
  rcases opp F G f g with ok|bad
  · exact .inl (law.mpr (.inr ok))
  refine .inr ?_
  intro eq
  rcases law.mp eq with a|b
  · exact no a
  exact bad b

#print axioms branch_fiber_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
