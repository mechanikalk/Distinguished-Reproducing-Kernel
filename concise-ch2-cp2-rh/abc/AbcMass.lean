import AbcCensusLaws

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

variable {Y : X}

/-- Use one count for each positive multiple of the kth radical power
    strictly below the kth height power. The index j is part of the
    listing. The height itself is determined by a and b. -/
def AbcMass (Q : X → X → Prop) (e o k Y a b j : X) : Prop :=
  rc_count Q e o j ∧ (¬ SameRow Q j o) ∧ ∃ c n r x y z, AbcPoint Q e o a b c n r ∧
    Within Q e o c Y ∧ rpow_at Q e o c k x ∧ rpow_at Q e o r k y ∧
    am_mul Q e o j y z ∧ Smaller Q e o z x

/-- A label j can occur only over a sum with radical below its height.
    This applies before any bound on j. -/
theorem abc_mass_support (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (hj : rc_count Q e o j) (nj : ¬ SameRow Q j o)
    (ck : rpow_at Q e o c k x) (rk : rpow_at Q e o r k y)
    (jy : am_mul Q e o j y z) (zx : Smaller Q e o z x) :
    Smaller Q e o r c ∧ Smaller Q e o j x := by
  obtain ⟨hc,_,_,_,hr,nr,_⟩ := abc_positive w point
  have hy := abc_power_count w hr rk
  have nz := aq_live w jy nj (abc_power_live w hr nr rk)
  have jz := divisor_within w hj nz ⟨y,hy,jy⟩
  have yz := divisor_within w hy nz ⟨j,hj,aq_comm w jy (cd_axis w hy)⟩
  exact ⟨(abc_order w hc hr).resolve_left (fun cr =>
    read_no_back w zx (within_trans w (abc_power_mono w hc hr cr ck rk) yz)),
    (abc_order w (abc_power_count w hc ck) hj).resolve_left (fun xj =>
      read_no_back w zx (within_trans w xj jz))⟩

/-- Keep only labels whose hth power is at most the vth power
    of the cutoff. -/
def AbcLight (Q : X → X → Prop) (e o h v k Y a b j : X) : Prop :=
  AbcMass Q e o k Y a b j ∧
    ∃ x y, rpow_at Q e o j h x ∧ rpow_at Q e o Y v y ∧ Within Q e o x y

#print axioms AbcMass
#print axioms abc_mass_support
#print axioms AbcLight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
