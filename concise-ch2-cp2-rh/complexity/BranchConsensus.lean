import BranchInterface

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

/-- The entrywise intersection over both turns is computed by putting
    the origin in the orientation slot. A single shared contact already
    forces the two constructed tables to agree everywhere. -/
theorem branch_consensus (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let good := fun U => fixed U → hit U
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
    let next := run o
    (∃ I, root (Links K) I) →
    (∀ I, root (Links K) I → root (Links K) (fun i j => I j i) ∧
      (∃ i, I e i ∧ ¬ I i e) ∧
      ∀ U, root (Links K) U → (∀ i j, I i j ↔ U i j) ∨ (∀ i j, I j i ↔ U i j)) →
    ∀ R, SameViews Q R →
      (∀ u v, next R u v ↔ ∀ I, root (Links K) I → build I R u v) ∧
      (good R ↔ ∃ i, next R e i) ∧
      (¬ good R → ∀ u v, ¬ next R u v) := by
  intro root fixed hit good row compute run build next turn both R r
  obtain ⟨I,hI⟩ := turn
  obtain ⟨hJ,⟨j,ej,no⟩,_⟩ := both I hI
  have p := (branch_build w ee face I hI R r).1.1
  have q := (branch_build w ee face _ hJ R r).1.1
  have direct := branch_direct w ee I hI.1 R r
  refine ⟨?_,?_,fun g u v cell => g ((direct u v).mp cell).1⟩
  · intro u v
    constructor
    · intro cell U hU
      exact ((branch_direct w ee U hU.1 R r u v).mp cell).2
    intro all
    have x := all I hI
    have same := ((branch_identify w ee p).2 u v x _ q).mp (all _ hJ)
    have c := (branch_agree w ee face I _ hI hJ R R r r (fun _ _ => Iff.rfl)).mp same
    exact (direct u v).mpr ⟨c.resolve_left (fun eq => no ((eq e j).mp ej)),x⟩
  constructor
  · intro g
    obtain ⟨i,ei⟩ := (branch_identify w ee p).1
    exact ⟨i,(direct e i).mpr ⟨g,ei⟩⟩
  rintro ⟨i,ei⟩
  exact ((direct e i).mp ei).1

#print axioms branch_consensus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
