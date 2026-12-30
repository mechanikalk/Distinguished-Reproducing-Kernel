import OPSpacingExists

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


/-- Read any pair of the marked inputs. Its half-gap and upper
    norm recover the cofactor at every mark in the group. -/
theorem op_spacing_read {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b)
    (hq : rc_count Q e o q) (all : ∀ p, S p → OPNestRead Q e o d b p q)
    (pair : OPSpacingPair Q e o d b S h r s) :
    CountGCD Q e o r s q ∧ (CountCoprime Q e o r s ↔ SameRow Q q e) ∧
      (CountPrime Q e o s ↔ SameRow Q q e) := by
  obtain ⟨hh,nh,x,n,y,z,a,u,left,right,xh,yh,sq,ae,hu⟩ := pair
  obtain ⟨A,p,xx,first,hp,xp,pq⟩ := op_spacing_at w two all left
  obtain ⟨C,l,zz,ce,hl,zl,lq⟩ := op_spacing_at w two all right
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w left.2.1
    ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  have nz : ¬ SameRow Q z o := fun zo => read_no_back w right.2.1
    ⟨b,hb,an_swap w ((rc_add_zero w zo).mpr am_refl)⟩
  have qx := (op_large w left.1 nx xx first hp xp hq pq).1
  have gcd := op_spacing_gcd w two left.1 nx left.2.2.1 xx first hh nh xh yh sq ae hu
    zz ce hq qx ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩ hl lq
  refine ⟨gcd,⟨fun cop => cop q hq gcd.2.1 gcd.2.2.1,?_⟩,
    (op_large w right.1 nz zz ce hl zl hq lq).2.2.2⟩
  intro qe i hi ir is'
  obtain ⟨j,hj,ij⟩ := cd_move w (count_greatest w gcd hi ir is') am_refl qe
  exact (factor_one w hi hj ij).1

#print axioms op_spacing_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
