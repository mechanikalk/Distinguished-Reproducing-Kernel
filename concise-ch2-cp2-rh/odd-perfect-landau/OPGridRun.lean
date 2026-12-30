import OPGridDist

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

/-- Each new point at position i contributes its distance from
    each future j to the product held at j. -/
def OPGridNext (Q : X → X → Prop) (e o : X) (W : X → X → X → Prop)
    (G : X → X → Prop) (i j v : X) : Prop :=
  ∃ a b, G j a ∧ W i j b ∧ am_mul Q e o a b v

/-- Multiply the squared distances in both orders. No label or
    prime enters the product. G keeps the remaining comparisons. -/
def OPGridRun (Q : X → X → Prop) (e o : X) (W : X → X → X → Prop)
    (l : X) (G : X → X → Prop) (v : X) : Prop :=
  ∀ R : X → (X → X → Prop) → X → Prop,
    (∀ i, SameRow Q i o → R i (fun _ a => SameRow Q a e) e) →
    (∀ i H s j a b t, R i H s → IntrinsicSum Q i e j → H i a →
      am_mul Q e o a a b → am_mul Q e o s b t → R j (OPGridNext Q e o W H i) t) →
    R l G v

theorem op_grid_append {W : X → X → X → Prop} {G : X → X → Prop}
    (run : OPGridRun Q e o W i G s) (ij : IntrinsicSum Q i e j)
    (hit : G i a) (aa : am_mul Q e o a a b) (sb : am_mul Q e o s b t) :
    OPGridRun Q e o W j (OPGridNext Q e o W G i) t :=
  fun R start step => step i G s j a b t (run R start step) ij hit aa sb

/-- The square of the new number of points grows by twice
    the old number of points and one. -/
theorem op_grid_step_size (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ij : IntrinsicSum Q i e j)
    (ia : am_mul Q e o i i a) (jb : am_mul Q e o j j b)
    (it : IntrinsicSum Q i i t) (at' : IntrinsicSum Q a t u) :
    IntrinsicSum Q u e b := by
  obtain ⟨x,_,ix⟩ := cd_mul w hi (rc_succ hi ij)
  have ax := ag_distrib w ij ia (am_one_right w (cd_axis w hi)) ix
  have xj := ad_right w (an_group w) ij ix am_one_left jb
  obtain ⟨y,xy⟩ := (an_group w).reversible.toProbeSum.total x i
  have yu := (an_group w).single (az_rotate w ax it xy) at'
  exact (ag_rows w yu am_refl am_refl).mp (bezout_translate w ij xy xj)

#print axioms OPGridNext
#print axioms OPGridRun
#print axioms op_grid_append
#print axioms op_grid_step_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
