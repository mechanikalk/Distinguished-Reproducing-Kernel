import BranchFootProduct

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

/-- A shared raw contact of the copied presentations forces agreement
    on every mark, including all names of the same parent. -/
theorem branch_foot_shared (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let siblings := fun (F : (X → X → Prop) → Prop) U => F (ReadThrough Q U U)
    let bothChildren := fun m R F => raw m R (siblings F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ m, IntrinsicSum Q d d m → ∀ x y F G,
        oneSource d R F → oneSource d R G → bothChildren m R F x y →
        bothChildren m R G x y → sameOn d R F G := by
  intro equal move stage level stable binary sameOn blank named contact
  intro appears oneSource raw siblings bothChildren
  intro t n d two power R r m dbl x y F G f g p q
  have first := branch_twin_input w ee back face sq miss turn t n d two power R r m dbl F f
  have second := branch_twin_input w ee back face sq miss turn t n d two power R r m dbl G g
  have same := ((branch_relay_cell w ee face sq miss turn (raw d R F) x y ⟨_,first,p⟩).2
    (raw d R G)).mp ⟨_,second,q⟩
  intro A a
  obtain ⟨j,hit⟩ := (branch_identify w ee (branch_last Q e o d R A a)).1
  have law (H : (X → X → Prop) → Prop) (h : oneSource d R H) :
      H A ↔ raw d R H e j := by
    refine ⟨fun u => ⟨A,a,u,hit⟩,?_⟩
    rintro ⟨U,v,u,z⟩
    have eq := ((branch_identify w ee (branch_last Q e o d R A a)).2 e j hit U
      (branch_last Q e o d R U v)).mp z
    exact (h.1.1 A U eq).mpr u
  exact (law F f).trans ((same e j).trans (law G g).symm)

#print axioms branch_foot_shared
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
