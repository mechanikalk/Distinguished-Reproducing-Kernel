import AbcDirectFilter
import AbcDirectChain
import AbcDirectJoin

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

variable {H U V T : X}

/-- A single degree is to supply the whole requested divisor. -/
def AbcDirectHit (Q : X → X → Prop) (e o a b c H T : X) : Prop :=
  ∃ d x y z m s q U, CountPrime Q e o d ∧ (¬ CountDvd Q e o d b) ∧ Within Q e o d H ∧
    AbcDirectData Q e o a b c d x y z m s q U ∧ CountDvd Q e o T U

/-- The least common multiple test on the gap multipliers. -/
def AbcDirectUnion (Q : X → X → Prop) (e o a b c H T : X) : Prop :=
  rc_count Q e o T ∧ ∀ j, rc_count Q e o j →
    (CountDvd Q e o T j ↔ ∀ i, rc_count Q e o i → AbcDirectHit Q e o a b c H i →
      CountDvd Q e o i j)

theorem abc_direct_union_unique (w : rw_marked Q e o f M D P)
    (a' : AbcDirectUnion Q e o a b c H U) (b' : AbcDirectUnion Q e o a b c H V) :
    SameRow Q U V := by
  exact cd_antisymm w ((a'.2 V b'.1).mpr ((b'.2 V b'.1).mp (cd_self w b'.1)))
    ((b'.2 U a'.1).mpr ((a'.2 U a'.1).mp (cd_self w a'.1)))

theorem abc_direct_hit_up (w : rw_marked Q e o f M D P)
    (ij : IntrinsicSum Q i e j) (hit : AbcDirectHit Q e o a b c i T) :
    AbcDirectHit Q e o a b c j T := by
  obtain ⟨d,x,y,z,m,s,q,U,hd,db,di,data,tU⟩ := hit
  exact ⟨d,x,y,z,m,s,q,U,hd,db,within_trans w di ⟨e,count_one w,ij⟩,data,tU⟩

theorem abc_direct_hit_step (w : rw_marked Q e o f M D P)
    (base : AbcPoint Q e o a b c n r)
    (ij : IntrinsicSum Q i e j) (hj : CountPrime Q e o j) (jb : ¬ CountDvd Q e o j b)
    (last : AbcDirectData Q e o a b c j x y z m s q U) :
    AbcDirectHit Q e o a b c j T ↔ AbcDirectHit Q e o a b c i T ∨ CountDvd Q e o T U := by
  constructor
  · rintro ⟨d,X',Y,Z,M',S,Q',V,hd,db,dj,data,tV⟩
    rcases odd_upper w ij dj with di|same
    · exact .inl ⟨d,X',Y,Z,M',S,Q',V,hd,db,di,data,tV⟩
    exact .inr (cd_move w tV am_refl (abc_direct_same w base data last same))
  rintro (hit|tU)
  · exact abc_direct_hit_up w ij hit
  exact ⟨j,x,y,z,m,s,q,U,hj,jb,abc_within_self w j,last,tU⟩

theorem abc_direct_hit_skip (w : rw_marked Q e o f M D P)
    (ij : IntrinsicSum Q i e j)
    (skip : ¬ (CountPrime Q e o j ∧ ¬ CountDvd Q e o j b)) :
    AbcDirectHit Q e o a b c j T ↔ AbcDirectHit Q e o a b c i T := by
  refine ⟨?_,abc_direct_hit_up w ij⟩
  rintro ⟨d,x,y,z,m,s,q,U,hd,db,dj,data,tU⟩
  have di := (odd_upper w ij dj).resolve_right (fun eq =>
    skip ⟨abc_direct_prime_move w hd eq,fun jb => db (cd_move w jb (am_rev eq) am_refl)⟩)
  exact ⟨d,x,y,z,m,s,q,U,hd,db,di,data,tU⟩

#print axioms AbcDirectHit
#print axioms AbcDirectUnion
#print axioms abc_direct_union_unique
#print axioms abc_direct_hit_up
#print axioms abc_direct_hit_step
#print axioms abc_direct_hit_skip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
