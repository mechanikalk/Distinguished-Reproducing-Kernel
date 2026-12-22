import OPSpaceFar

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

/-- Record the input itself in a specified interval (A,C]. -/
def OPSpaceAt (Q : X → X → Prop) (e o d b A C p q : X) : Prop :=
  ∃ x c n, rc_count Q e o x ∧ Smaller Q e o b x ∧ Smaller Q e o A x ∧ Within Q e o x C ∧
    CountDvd Q e o d x ∧ Smaller Q e o x p ∧ am_mul Q e o x x c ∧
      IntrinsicSum Q c e n ∧ am_mul Q e o p q n

theorem op_space_interval {A B C F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o)
    (df : CountDvd Q e o d F) (fk : am_mul Q e o F k u) (uv : Within Q e o u v)
    (hb : rc_count Q e o b) (bb : am_mul Q e o b b a) (be : IntrinsicSum Q a e B)
    (le : Within Q e o B v) (hq : rc_count Q e o q)
    (hit : OPNestHit Q e o F k v p q) (block : OPManyBlock Q e o F k v m p l)
    (ym : IntrinsicSum Q y m z) (ml : am_mul Q e o m l z)
    (fy : am_mul Q e o F y A) (fz : am_mul Q e o F z C) :
    OPSpaceAt Q e o d b A C p q := by
  obtain ⟨i,x,c,n,near,fi,xx,ce,pq,band⟩ := op_nest_index w two hf nf df fk uv hit block hq ym ml
  have hx := count_mul w hf band.1 fi
  have bx := op_space_above w hb hx bb be le hit.1 hit.2.1 hq xx ce pq
  have xp := op_limit_strict w hx hit.1.1 (within_trans w (op_within_mul w hf band.2.2 fi fk) uv)
    hit.2.1
  exact ⟨x,c,n,hx,bx,op_growth_three_scale w hf nf near.2.1 fy fi,
    op_within_mul w hf near.2.2.1 fi fz,cd_trans w df ⟨i,band.1,fi⟩,xp,xx,ce,pq⟩

#print axioms OPSpaceAt
#print axioms op_space_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
