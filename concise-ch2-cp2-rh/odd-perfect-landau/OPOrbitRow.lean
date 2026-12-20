import OPRepeatedReturn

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

/-- The least residue of t times the i-th power of r. -/
def OPOrbitRow (Q : X → X → Prop) (e o r z t i x : X) : Prop :=
  rc_count Q e o x ∧ Smaller Q e o x z ∧
    ∃ a b, rpow_at Q e o r i a ∧ am_mul Q e o t a b ∧ CongruentCount Q e o z x b

theorem op_orbit_row (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (hz : CountPrime Q e o z)
    (ht : rc_count Q e o t) (hi : rc_count Q e o i) :
    ∃ x, OPOrbitRow Q e o r z t i x := by
  obtain ⟨a,_,ri,_⟩ := rpow_total w (cd_axis w hr) hi
  obtain ⟨b,hb,ta⟩ := cd_mul w ht (op_period_power_count w hr ri)
  obtain ⟨k,x,hk,hx,xz,d,zk,dx⟩ := residue_exists w hb hz.1 hz.2.1
  exact ⟨x,hx,xz,a,b,ri,ta,residue_add_multiple w hx hz.1 hz.2.1 hk zk (an_swap w dx)⟩

theorem op_orbit_move (w : rw_marked Q e o f M D P)
    (row : OPOrbitRow Q e o r z t i x) (ij : SameRow Q i j) :
    OPOrbitRow Q e o r z t j x := by
  obtain ⟨hx,xz,a,b,ri,ta,xb⟩ := row
  exact ⟨hx,xz,a,b,rpow_move w ri am_refl ij am_refl,ta,xb⟩

theorem op_orbit_single (w : rw_marked Q e o f M D P)
    (hz : CountPrime Q e o z) (left : OPOrbitRow Q e o r z t i x)
    (right : OPOrbitRow Q e o r z t j y) (ij : SameRow Q i j) : SameRow Q x y := by
  obtain ⟨hx,xz,a,b,ri,ta,xb⟩ := left
  obtain ⟨hy,yz,c,d,rj,tc,yd⟩ := right
  have bd := am_congr w ta tc am_refl (rpow_congr w ri rj am_refl ij)
  have same := residue_of_row w hz.1 hz.2.1 (residue_counts w hz.1 xb).2 bd
  exact residue_small_eq w hz.1 hx hy xz yz
    (residue_trans w hz.1 xb (residue_trans w hz.1 same (residue_symm yd)))

#print axioms OPOrbitRow
#print axioms op_orbit_row
#print axioms op_orbit_move
#print axioms op_orbit_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
