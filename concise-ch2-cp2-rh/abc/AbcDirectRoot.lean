import AbcFoldLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c V A d s z W T L M' j X' B Y : X}

/-- At j+1 = Ld the comparison gives (V^L)^d ≤ (A^L c)^d.
    A strict inequality in the opposite direction between the bases
    would persist at the positive degree d. -/
theorem abc_direct_root (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hV : rc_count Q e o V) (nV : ¬ SameRow Q V o)
    (ha : rc_count Q e o A) (na : ¬ SameRow Q A o)
    (nd : ¬ SameRow Q d o) (hs : rc_count Q e o s)
    (cz : rpow_at Q e o c d z) (sV : am_mul Q e o s V W)
    (Az : am_mul Q e o A z T) (cmp : Within Q e o W T)
    (Ld : am_mul Q e o L d M') (jJ : IntrinsicSum Q j e M')
    (est : AbcEstimate Q e o z s j e)
    (Vl : rpow_at Q e o V L X') (al : rpow_at Q e o A L B)
    (Bc : am_mul Q e o B c Y) : Within Q e o X' Y := by
  have hz := abc_power_count w hc cz
  have nz := abc_power_live w hc nc cz
  have hX := abc_power_count w hV Vl
  have nX := abc_power_live w hV nV Vl
  have hB := abc_power_count w ha al
  have nB := abc_power_live w ha na al
  obtain ⟨u,Xd,_⟩ := abc_power w hX nX (rpow_count cz)
  obtain ⟨v,Bd,hv,_⟩ := abc_power w hB nB (rpow_count cz)
  obtain ⟨t,_,vz⟩ := cd_mul w hv hz
  have Yd := (rpow_product w Bc Bd cz).mpr vz
  have ut := abc_fold_exchange w hz nz hs ha hV sV Az cmp jJ
    (abc_power_iterate w Vl Xd Ld) (abc_power_iterate w al Bd Ld) vz est
  have hY := count_mul w hB hc Bc
  have nY := aq_live w Bc nB nc
  exact (abc_order w hX hY).resolve_right fun YX =>
    read_no_back w (abc_power_strict w hY nY hX nX YX nd Yd Xd) ut

#print axioms abc_direct_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
