import AbcSlopeDigits

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a g h i k l t u v z A I J T : X}

/-- Equal leading positions give A^l ≤ z I^l. Multiplying by J^l
    gives (AJ)^l ≤ z (IJ)^l < z^l, excluding z ≤ AJ. -/
theorem abc_slope_power_cross (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (ez : Smaller Q e o e z)
    (hA : rc_count Q e o A) (hI : rc_count Q e o I) (hJ : rc_count Q e o J)
    (kl : IntrinsicSum Q k e l) (Al : rpow_at Q e o A l a) (Il : rpow_at Q e o I l i)
    (first : AbcDigits Q e o z a g) (second : AbcDigits Q e o z i h)
    (same : SameRow Q g h) (IJ : am_mul Q e o I J T) (Tl : rpow_at Q e o T l u)
    (zk : rpow_at Q e o z k v) (ex : Smaller Q e o u v)
    (AJ : am_mul Q e o A J t) : Within Q e o t z := by
  have ha := abc_power_count w hA Al
  have hi := abc_power_count w hI Il
  obtain ⟨b,_,zi⟩ := cd_mul w hz hi
  have ab := abc_slope_digits w hz ez ha hi first second same zi
  obtain ⟨j,_,Jl,_⟩ := rpow_total w (cd_axis w hJ) (rpow_count Il)
  have hj := abc_power_count w hJ Jl
  have ij := (rpow_product w IJ Il Jl).mp Tl
  have hu := count_mul w hi hj ij
  have hv := abc_power_count w hz zk
  obtain ⟨x,_,aj⟩ := cd_mul w ha hj
  obtain ⟨y,_,zu⟩ := cd_mul w hz hu
  obtain ⟨s,_,zv⟩ := cd_mul w hz hv
  have xy := abc_mul_mono w ha hj ab (abc_within_self w j) aj (am_compose w zi ij zu)
  have ys := (abc_dilate w hu hv hz (abc_digits_base_live w ez) zu zv).mp ex
  have ht := count_mul w hA hJ AJ
  have lt : Smaller Q e o t z := by
    refine (abc_order w hz ht).resolve_left ?_
    intro zt
    have sx := abc_power_mono w hz ht zt (rpow_succ zk kl zv)
      ((rpow_product w AJ Al Jl).mpr aj)
    exact read_no_back w ys (within_trans w sx xy)
  obtain ⟨d,hd,_,td⟩ := lt
  exact ⟨d,hd,td⟩

#print axioms abc_slope_power_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
