import BranchNested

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

/-- Use one recovered orientation for all tables at a given depth.
    The resulting lift respects and reflects table agreement. No
    terminal of the specified input is required to define the lift. -/
theorem branch_section (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    ∀ t k h, IntrinsicSum Q e e t → rpow_at Q e o t k h →
      ∃ lift : (X → X → Prop) → X → X → Prop,
        (∀ A, SameViews Q A → level h A (lift A)) ∧
        ∀ A B, SameViews Q A → SameViews Q B → (equal (lift A) (lift B) ↔ equal A B) := by
  intro equal move stage level t k h two kh
  rcases rc_cases (rpow_count kh) with ko|⟨i,hi,ik⟩
  · have he := (rpow_zero_iff w (an_sum_axis w am_unit am_unit two) ko).mp kh
    exact ⟨fun A => A,fun A a => (branch_leaf_row w ee h he A a A).mpr
      (fun _ _ => Iff.rfl),fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨j,m,ij,jm,F,_,runAll,compare⟩ := branch_route w ee face turn t two i hi
  have mh := rpow_congr w jm kh am_refl ((an_group w).single ij ik)
  obtain ⟨I,rt⟩ := turn
  let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
  let compute := fun i x a =>
    (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
      IntrinsicSum Q x r y ∧
      ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
       (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
         ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y)))
  let run := fun i R u v =>
    ∃ x a z, row R x ∧ compute i x a ∧ am_mul Q e o a u z ∧ Q z v
  let build := fun I R u v => ∃ i, row I i ∧ run i R u v
  let lift := fun A => F (build I A)
  have total (A : X → X → Prop) (a : SameViews Q A) : level h A (lift A) := by
    obtain ⟨x,ex,_⟩ := branch_scale w a
    exact (branch_level_move w m h mh A _).mp ⟨a,x,ex,(runAll I rt A a).2 x ex⟩
  refine ⟨lift,total,?_⟩
  intro A B a b
  exact ⟨(branch_leaf w ee).2 h A B _ _ (total A a) (total B b),
    fun ab => (compare I I rt rt A B a b ab).mpr (.inl (fun _ _ => Iff.rfl))⟩

#print axioms branch_section
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
