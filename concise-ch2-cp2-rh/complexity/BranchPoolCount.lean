import BranchPoolNormal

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

/-- The existence of a mark and the presence of
    two distinct marks both have definite answers. A second
    search omits the first result up to agreement. -/
theorem branch_pool_count (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ F, binary d R F →
        (finds d R F ∨ ¬ finds d R F) ∧ (sparse d R F ∨ ¬ sparse d R F) := by
  intro equal move stage level stable binary finds sparse
  intro t n d two power R r F f
  obtain ⟨pick,rule⟩ := branch_uniform_choice w ee back face sq miss turn t n d two power
  obtain ⟨a,first,_⟩ := rule R F r f
  constructor
  · rcases f.2 _ a with x|no
    · exact .inl (first.mp x)
    exact .inr (fun h => no (first.mpr h))
  have g := (branch_sparse_skip w ee d R _ a).1 F f
  obtain ⟨b,second,_⟩ := rule R _ r g
  rcases g.2 _ b with x|no
  · exact .inr (fun one => x.2 (one _ _ a b (first.mpr ⟨_,b,x.1⟩) x.1))
  have pin (U : X → X → Prop) (u : level d R U) (p : F U) : equal (pick R F) U :=
    ((branch_table_test w ee d R _ a).2 U u).resolve_right
      (fun apart => no (second.mpr ⟨U,u,p,apart⟩))
  exact .inl (fun U V u v p q i j => (pin U u p i j).symm.trans (pin V v q i j))

#print axioms branch_pool_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
