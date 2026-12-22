import OPGridSquare

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {H : X → X → Prop}

/-- On each label i below b, a is its load. Record the sum
    of the loads and the sum of the numbers of ordered pairs
    of different visits to each label. -/
def OPGridBins (Q : X → X → Prop) (e o : X) (H : X → X → Prop) (b n s : X) : Prop :=
  ∀ R : X → X → X → Prop,
    (∀ i j k, SameRow Q i o → SameRow Q j o → SameRow Q k o → R i j k) →
    (∀ i j k l m u a t v, R i j k → IntrinsicSum Q i e l →
      H i a → rc_count Q e o a → rc_count Q e o t →
      am_mul Q e o a a v → IntrinsicSum Q a t v →
      IntrinsicSum Q j a m → IntrinsicSum Q k t u → R l m u) → R b n s

theorem op_grid_push (old : OPGridBins Q e o H i j k) (il : IntrinsicSum Q i e l)
    (hit : H i a) (ha : rc_count Q e o a) (ht : rc_count Q e o t)
    (aa : am_mul Q e o a a v) (at' : IntrinsicSum Q a t v)
    (ja : IntrinsicSum Q j a m) (kt : IntrinsicSum Q k t u) : OPGridBins Q e o H l m u :=
  fun R start step => step i j k l m u a t v (old R start step) il hit ha ht aa at' ja kt

theorem op_grid_counts (w : rw_marked Q e o f M D P) (read : OPGridBins Q e o H b n s) :
    rc_count Q e o b ∧ rc_count Q e o n ∧ rc_count Q e o s := by
  refine read (fun i j k => rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o k) ?_ ?_
  · exact fun _ _ _ io jo ko => ⟨rc_null io,rc_null jo,rc_null ko⟩
  intro i j k l m u a t v old il _ ha ht _ _ ja kt
  exact ⟨rc_succ old.1 il,count_add w old.2.1 ha ja,count_add w old.2.2 ht kt⟩

/-- Adjoin a visit to label r, comparing labels by rows. -/
def OPGridInc (Q : X → X → Prop) (e : X) (H : X → X → Prop) (r i b : X) : Prop :=
  ∃ a, H i a ∧ ((SameRow Q i r ∧ IntrinsicSum Q a e b) ∨
    ((¬ SameRow Q i r) ∧ SameRow Q a b))

#print axioms OPGridBins
#print axioms op_grid_push
#print axioms op_grid_counts
#print axioms OPGridInc
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
