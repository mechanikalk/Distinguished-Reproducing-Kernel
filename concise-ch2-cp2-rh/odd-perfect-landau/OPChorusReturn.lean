import OPChorusCommon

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

/-- A single comparison of the two hits tests all T witnesses
    belonging to the first mark at once. -/
theorem op_chorus_return {A C T L V : X} (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b)
    (left : OPChorusEntry Q e o d b T A C j L z V v p q)
    (right : OPChorusEntry Q e o d b T A C j L z V v r i)
    (cop : CountCoprime Q e o q i)
    (hit : OPChorusHit Q e o d j L z p t) (next : OPChorusHit Q e o d j L z r s) :
    ∃ S Y, OPRowProduct Q e o S T Y ∧
      ∀ a, S a → CountPrime Q e o a ∧ Smaller Q e o v a ∧
        ∃ x c n, rc_count Q e o x ∧ Smaller Q e o b x ∧ CountDvd Q e o d x ∧
          Smaller Q e o x a ∧ am_mul Q e o x x c ∧ IntrinsicSum Q c e n ∧ am_mul Q e o a q n ∧
          (CountPrime Q e o n ↔ CountDvd Q e o t s) := by
  have test := op_chorus_compare w left right cop hit next
  obtain ⟨_,_,_,_,S,Y,_,prod,each,_⟩ := left
  refine ⟨S,Y,prod,?_⟩
  intro a sa
  obtain ⟨⟨ha,hq,x,c,n,hx,bx,dx,xa,xx,ce,aq⟩,va⟩ := each a sa
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w bx
    ⟨b,hb,(ag_rows w (am_rev xo) am_refl am_refl).mp
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).1⟩
  exact ⟨ha,va,x,c,n,hx,bx,dx,xa,xx,ce,aq,
    (op_large w hx nx xx ce ha xa hq aq).2.2.2.trans test.symm⟩

#print axioms op_chorus_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
