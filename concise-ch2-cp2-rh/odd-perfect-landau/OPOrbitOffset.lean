import OPOrbitMatch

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

/-- Store the difference of the two remainders after adding z,
    so that all the compared values are recovered counts. -/
def OPOrbitOffset (Q : X → X → Prop) (e o r z t u i v : X) : Prop :=
  rc_count Q e o v ∧ ∃ x y, OPOrbitRow Q e o r z t i x ∧
    OPOrbitRow Q e o r z u i y ∧ OPBalanceGrid Q z x y v

theorem op_offset_exists (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (ht : rc_count Q e o t) (hu : rc_count Q e o u) (hi : rc_count Q e o i) :
    ∃ v, OPOrbitOffset Q e o r z t u i v := by
  obtain ⟨x,tx⟩ := op_orbit_row w hr hz ht hi
  obtain ⟨y,uy⟩ := op_orbit_row w hr hz hu hi
  obtain ⟨d,hd,_,yd⟩ := uy.2.1
  obtain ⟨v,xd⟩ := (an_group w).reversible.toProbeSum.total x d
  obtain ⟨a,vy⟩ := (an_group w).reversible.toProbeSum.total v y
  exact ⟨v,count_add w tx.1 hd xd,x,y,tx,uy,a,vy,az_rotate w xd (an_swap w yd) vy⟩

theorem op_offset_bound (w : rw_marked Q e o f M D P)
    (zz : IntrinsicSum Q z z h) (off : OPOrbitOffset Q e o r z t u i v) :
    rc_count Q e o v ∧ Within Q e o v h := by
  obtain ⟨hv,x,y,tx,uy,a,vy,xz⟩ := off
  obtain ⟨d,hd,_,xd⟩ := tx.2.1
  exact ⟨hv,within_trans w ⟨y,uy.1,vy⟩
    ((op_shift w (an_swap w xz) zz).mpr ⟨d,hd,xd⟩)⟩

theorem op_offset_single (w : rw_marked Q e o f M D P)
    (hz : CountPrime Q e o z) (ij : SameRow Q i j)
    (left : OPOrbitOffset Q e o r z t u i v) (right : OPOrbitOffset Q e o r z t u j s) :
    SameRow Q v s := by
  obtain ⟨_,x,y,tx,uy,first⟩ := left
  obtain ⟨_,a,b,ta,ub,c,sb,az⟩ := right
  have xa := op_orbit_single w hz tx ta ij
  have yb := op_orbit_single w hz uy ub ij
  exact op_balance_grid_single w first ⟨c,(ag_rows w am_refl yb am_refl).mpr sb,
    (ag_rows w xa am_refl am_refl).mpr az⟩

#print axioms OPOrbitOffset
#print axioms op_offset_exists
#print axioms op_offset_bound
#print axioms op_offset_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
