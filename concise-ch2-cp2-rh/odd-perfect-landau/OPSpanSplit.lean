import OPSpanFive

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

/-- Read the same prime power at lengths J and 2J.
    The longer sum is the shorter sum times p^J+1. -/
theorem op_span_split {J L : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a c b) (ke : IntrinsicSum Q k e L)
    (jj : IntrinsicSum Q J J L) (je : IntrinsicSum Q j e J)
    (pj : rpow_at Q e o p j y) (half : DivisorRead Q e o y i v)
    (py : am_mul Q e o p y x) (xe : IntrinsicSum Q x e z) :
    am_mul Q e o v z b := by
  obtain ⟨g,jg⟩ := (an_group w).reversible.toProbeSum.total j J
  have gk := rc_injective w (bezout_translate w je (an_swap w jg) jj) ke am_refl
  exact op_double_special_product w hp pj half pow first je
    ((ag_rows w am_refl am_refl gk).mp jg) py xe

#print axioms op_span_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
