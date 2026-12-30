import AbcColumnContrast

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a c u y z C Z : X}

/-- Doubling the height twice stays within the chosen upper bound. -/
def AbcFirstRoom (Q : X → X → Prop) (e o c z : X) : Prop :=
  ∃ u v, IntrinsicSum Q c c u ∧ IntrinsicSum Q u u v ∧ Within Q e o v z

theorem abc_first_room_le (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (room : AbcFirstRoom Q e o c z) : Within Q e o c z := by
  obtain ⟨p,q,cc,pp,qz⟩ := room
  exact within_trans w ⟨c,hc,cc⟩ (within_trans w ⟨p,count_add w hc hc cc,pp⟩ qz)

/-- For c above the unit, twice c is at most its square. Multiplying
    the two comparisons gives the bound for the cube. -/
theorem abc_first_cubic (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (ec : Smaller Q e o e c)
    (cc : am_mul Q e o c c y) (cy : am_mul Q e o c y z) : AbcFirstRoom Q e o c z := by
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hd := rc_succ (count_one w) two
  have dc := abc_occurrence_succ w ec two
  obtain ⟨p,hp,prod⟩ := cd_mul w hd hc
  obtain ⟨q,_,dp⟩ := cd_mul w hd hp
  have py := abc_mul_mono w hd hc dc (abc_within_self w c) prod cc
  exact ⟨p,q,(ri_double w two).mp prod,(ri_double w two).mp dp,
    abc_mul_mono w hd (count_mul w hc hc cc) dc py dp cy⟩

/-- The double of a+c is at most z. Distributing in each factor
    identifies the square of this double with four copies of C. -/
theorem abc_first_room (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c) (ac : Within Q e o a c)
    (hz : rc_count Q e o z) (room : AbcFirstRoom Q e o c z)
    (plus : IntrinsicSum Q a c u) (uu : am_mul Q e o u u C)
    (zz : am_mul Q e o z z Z) : AbcFirstRoom Q e o C Z := by
  obtain ⟨p,q,cc,pp,qz⟩ := room
  have up := abc_slope_add w ac (abc_within_self w c) plus cc
  obtain ⟨d,sum⟩ := (an_group w).reversible.toProbeSum.total u u
  have dz := within_trans w (abc_slope_add w up up sum pp) qz
  have hu := count_add w ha hc plus
  have hd := count_add w hu hu sum
  obtain ⟨i,_,ud⟩ := cd_mul w hu hd
  obtain ⟨j,_,dd⟩ := cd_mul w hd hd
  exact ⟨i,j,ag_distrib w sum uu uu ud,ad_right w (an_group w) sum ud ud dd,
    abc_mul_mono w hd hz dz dz dd zz⟩

#print axioms AbcFirstRoom
#print axioms abc_first_room_le
#print axioms abc_first_cubic
#print axioms abc_first_room
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
