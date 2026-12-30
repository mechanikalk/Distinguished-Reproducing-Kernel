import OPChorusTogetherNorms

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

/-- On the common scan, the product at step d+zt contains p². -/
def OPChorusHit (Q : X → X → Prop) (e o d j L z p t : X) : Prop :=
  rc_count Q e o t ∧ Within Q e o t L ∧
    ∃ s G W a, am_mul Q e o z t s ∧ IntrinsicSum Q s d G ∧ OPBatch Q e o G o j W ∧
      am_mul Q e o p p a ∧ CountDvd Q e o a W

/-- Existence and uniqueness concern the same square on the same scan. -/
theorem op_chorus_hit {T A C L V : X} (w : rw_marked Q e o f M D P)
    (left : OPChorusEntry Q e o d b T A C j L z V v p q) :
    OPChorusHit Q e o d j L z p q ∧
      ∀ t, OPChorusHit Q e o d j L z p t → SameRow Q t q := by
  obtain ⟨read,_,_,band,_,_,_,_,_,_,_,⟨s,G,W,zq,sd,scan,_⟩,_,all⟩ := left
  obtain ⟨a,_,pp⟩ := cd_mul w read.1.1 read.1.1
  refine ⟨⟨band.1,band.2.2,s,G,W,a,zq,sd,scan,pp,
    ((all a pp).2 q s G W band.1 band.2.2 zq sd scan).mpr am_refl⟩,?_⟩
  rintro t ⟨ht,tl,u,F,Y,c,zt,ud,other,square,hit⟩
  exact ((all c square).2 t u F Y ht tl zt ud other).mp hit

/-- Divisibility of actual hit indices decides which of two
    coprime cofactors is the unit. No ordering of the hits is assumed. -/
theorem op_chorus_compare {T A C L V : X} (w : rw_marked Q e o f M D P)
    (left : OPChorusEntry Q e o d b T A C j L z V v p q)
    (right : OPChorusEntry Q e o d b T A C j L z V v r h)
    (cop : CountCoprime Q e o q h)
    (hit : OPChorusHit Q e o d j L z p t) (next : OPChorusHit Q e o d j L z r s) :
    CountDvd Q e o t s ↔ SameRow Q q e := by
  have tq := (op_chorus_hit w left).2 t hit
  have sh := (op_chorus_hit w right).2 s next
  constructor
  · exact fun ts => cop q left.1.2.1 (cd_self w left.1.2.1) (cd_move w ts tq sh)
  intro qe
  exact cd_move w (show CountDvd Q e o e s from ⟨s,next.1,am_one_left⟩)
    (am_rev (am_trans tq qe)) am_refl

#print axioms OPChorusHit
#print axioms op_chorus_hit
#print axioms op_chorus_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
