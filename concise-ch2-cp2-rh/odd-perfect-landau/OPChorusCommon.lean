import OPChorusMotion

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

/-- Two different selected marks with a simultaneous hit supply
    two distinct prime norms above the requested lower row. -/
theorem op_chorus_common {A C T L V : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hz : rc_count Q e o z) (hj : rc_count Q e o j)
    (left : OPChorusEntry Q e o d b T A C j L z V v p q)
    (right : OPChorusEntry Q e o d b T A C j L z V v r i)
    (cop : CountCoprime Q e o q i) (diff : ¬ SameRow Q p r)
    (hit : OPChorusHit Q e o d j L z p t) (next : OPChorusHit Q e o d j L z r t) :
    ∃ x y a c, rc_count Q e o x ∧ rc_count Q e o y ∧ (¬ SameRow Q x y) ∧
      Smaller Q e o b x ∧ Smaller Q e o b y ∧ CountDvd Q e o d x ∧ CountDvd Q e o d y ∧
      Smaller Q e o x p ∧ Smaller Q e o y r ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e p ∧ CountPrime Q e o p ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧ CountPrime Q e o r := by
  have ti := (op_chorus_hit w right).2 t next
  obtain ⟨pq,_,_,hq,_,_,_,_,_,_,_,_,_,first⟩ := left
  obtain ⟨ri,_,_,hi,_,_,_,_,_,_,_,_,_,second⟩ := right
  obtain ⟨ht,tl,s,F,W,a,zt,sd,scan,pp,aw⟩ := hit
  obtain ⟨c,_,rr⟩ := cd_mul w ri.1.1 ri.1.1
  have cw := ((second c rr).2 t s F W ht tl zt sd scan).mpr ti
  exact op_chorus_norms w two pq ri cop hq hi hz hj pp rr (first a pp).2 (second c rr).2 diff
    ⟨t,s,F,W,ht,tl,zt,sd,scan,aw,cw⟩

#print axioms op_chorus_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
