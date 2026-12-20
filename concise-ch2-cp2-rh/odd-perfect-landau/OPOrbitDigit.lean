import OPOrbitPeriod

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

/-- Divide the scaled remainder into l intervals. The digit is
    strictly below l because the unscaled remainder is below z. -/
theorem op_orbit_digit (w : rw_marked Q e o f M D P)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (hz : CountPrime Q e o z) (hx : rc_count Q e o x) (xz : Smaller Q e o x z) :
    ∃ i, rc_count Q e o i ∧ Smaller Q e o i l ∧ OPQuarter Q e o l z x i := by
  obtain ⟨a,ha,lx⟩ := cd_mul w hl hx
  obtain ⟨b,_,lz⟩ := cd_mul w hl hz.1
  obtain ⟨i,y,hi,hy,yz,c,zi,cy⟩ := residue_exists w ha hz.1 hz.2.1
  have il := (op_bound w hl hi).resolve_left (fun li =>
    read_no_back w (op_growth_three_scale w hl nl xz lx lz)
      (within_trans w (op_within_mul w hz.1 li (aq_comm w lz (cd_axis w hz.1)) zi)
        ⟨y,hy,cy⟩))
  exact ⟨i,hi,il,a,c,y,lx,zi,hy,yz,cy⟩

/-- A digit reads the same interval after a change of name. -/
theorem op_quarter_move (w : rw_marked Q e o f M D P)
    (xi : OPQuarter Q e o l z x i) (xy : SameRow Q x y) (ij : SameRow Q i j) :
    OPQuarter Q e o l z y j := by
  obtain ⟨t,b,a,lx,zi,ha,az,ba⟩ := xi
  exact ⟨t,b,a,am_move w lx am_refl xy am_refl,am_move w zi am_refl ij am_refl,ha,az,ba⟩

#print axioms op_orbit_digit
#print axioms op_quarter_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
