import OPForkPrime

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The divisibility test at x²+1 is unchanged by replacing
    x with another representative of its residue. -/
theorem op_fork_lift_norm (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (xz : CongruentCount Q e o m x z)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e u)
    (mb : CountDvd Q e o m b) : CountDvd Q e o m u :=
  residue_dvd_transport w hm (residue_add_right w hm nm
    (residue_mul w hm nm xz xz xx zz) (count_one w) ae ce) mb

/-- Two roots at coprime moduli give one root below the product.
    Every root with the same two residues agrees with it by rows. -/
theorem op_fork_lift (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (hn : rc_count Q e o n)
    (nm : ¬ SameRow Q m o) (nn : ¬ SameRow Q n o)
    (mn : am_mul Q e o m n p) (cop : CountCoprime Q e o m n)
    (left : OPForkRoot Q e o m x) (right : OPForkRoot Q e o n y) :
    ∃ z, OPForkRoot Q e o p z ∧ CongruentCount Q e o m z x ∧ CongruentCount Q e o n z y ∧
      ∀ u, OPForkRoot Q e o p u → CongruentCount Q e o m u x →
        CongruentCount Q e o n u y → SameRow Q u z := by
  obtain ⟨z,hz,zp,zx,zy,unique⟩ := count_crt w hm hn nm nn mn cop left.1 right.1
  obtain ⟨a,b,xx,ae,mb⟩ := left.2.2
  obtain ⟨i,j,yy,ie,nj⟩ := right.2.2
  obtain ⟨c,_,zz⟩ := cd_mul w hz hz
  obtain ⟨v,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  have mv := op_fork_lift_norm w hm nm (residue_symm zx) xx ae zz ce mb
  have nv := op_fork_lift_norm w hn nn (residue_symm zy) yy ie zz ce nj
  exact ⟨z,⟨hz,zp,c,v,zz,ce,crt_product_dvd w hm hn mn cop mv nv⟩,zx,zy,
    fun u root => (unique u).2 root.2.1⟩

/-- Project a root to any positive divisor by taking the
    remainder there and transporting the same divisibility test. -/
theorem op_fork_project (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (mp : CountDvd Q e o m p) (root : OPForkRoot Q e o p z) :
    ∃ x, OPForkRoot Q e o m x ∧ CongruentCount Q e o m z x := by
  obtain ⟨q,x,hq,hx,xm,r,mq,rx⟩ := residue_exists w root.1 hm nm
  have zx := residue_symm (residue_add_multiple w hx hm nm hq mq (an_swap w rx))
  obtain ⟨a,b,zz,ae,pb⟩ := root.2.2
  obtain ⟨c,_,xx⟩ := cd_mul w hx hx
  obtain ⟨v,ce⟩ := (an_group w).reversible.toProbeSum.total c e
  exact ⟨x,⟨hx,xm,c,v,xx,ce,op_fork_lift_norm w hm nm zx zz ae xx ce (cd_trans w mp pb)⟩,zx⟩

#print axioms op_fork_lift_norm
#print axioms op_fork_lift
#print axioms op_fork_project
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
