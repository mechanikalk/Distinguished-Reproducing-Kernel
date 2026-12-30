import OPShiftLift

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


/-- An even input admitting a prime divisor of its norm above the input. -/
def OPShiftNode (Q : X → X → Prop) (e o d y : X) : Prop :=
  rc_count Q e o y ∧ CountDvd Q e o d y ∧
    ∃ c r p, am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
      CountPrime Q e o p ∧ Smaller Q e o y p ∧ CountDvd Q e o p r

/-- The later input is marked. The earlier input is the first
    even input sharing a prime with it. The size of that prime
    and the primality of the norms are left open. -/
def OPShiftEdge (Q : X → X → Prop) (e o d y x : X) : Prop :=
  rc_count Q e o y ∧ CountDvd Q e o d y ∧ Smaller Q e o y x ∧ OPShiftNode Q e o d x ∧
    ∃ c r a b p, am_mul Q e o y y c ∧ IntrinsicSum Q c e r ∧
      am_mul Q e o x x a ∧ IntrinsicSum Q a e b ∧ CountPrime Q e o p ∧
      CountDvd Q e o p r ∧ CountDvd Q e o p b ∧
      ∀ t u v, rc_count Q e o t → CountDvd Q e o d t → Smaller Q e o t y →
        am_mul Q e o t t u → IntrinsicSum Q u e v → CountCoprime Q e o b v

/-- The first input is itself marked. Its whole norm occurs at
    the later input precisely when the earlier norm is prime. -/
theorem op_shift_edge (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (edge : OPShiftEdge Q e o d y x) :
    OPShiftNode Q e o d y ∧
    ∀ c r a b, am_mul Q e o y y c → IntrinsicSum Q c e r →
      am_mul Q e o x x a → IntrinsicSum Q a e b →
      (CountDvd Q e o r b ↔ CountPrime Q e o r) := by
  obtain ⟨hy,dy,_,mark,C,R,A,B,p,yy,ce,xx,ae,hp,pr,pb,first⟩ := edge
  have hb := rc_succ (count_mul w mark.1 mark.1 xx) ae
  obtain ⟨ny,yp,gcd,_⟩ := op_first_gcd w two hb hy dy yy ce hp pb pr first
  refine ⟨⟨hy,dy,C,R,p,yy,ce,hp,yp,pr⟩,?_⟩
  intro c r a b yc cr xa ab
  have same := (an_group w).single ((ag_rows w (am_congr w yy yc am_refl am_refl)
    am_refl am_refl).mp ce) cr
  have eq := (an_group w).single ((ag_rows w (am_congr w xx xa am_refl am_refl)
    am_refl am_refl).mp ae) ab
  obtain ⟨q,hq,pq⟩ := pr
  have test := (op_large w hy ny yc cr hp yp hq (am_move w pq am_refl am_refl same)).2.2.2
  have div := op_first_full w hp gcd hq pq
  exact ⟨fun rb => test.mpr (div.mp (cd_move w rb (am_rev same) (am_rev eq))),
    fun prime => cd_move w (div.mpr (test.mp prime)) same eq⟩

#print axioms OPShiftNode
#print axioms OPShiftEdge
#print axioms op_shift_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
