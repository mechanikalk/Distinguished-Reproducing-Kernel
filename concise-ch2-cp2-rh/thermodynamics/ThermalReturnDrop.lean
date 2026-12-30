import ThermalRadialOrder
import ThermalDifference

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}
variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- A separation of at least one unit gives m + p ≤ n < n + q
    for the two reciprocal pairs. The denominator grows strictly,
    so the positive excess read against the same g drops strictly. -/
theorem thermal_return_drop (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (em : RadialLe Q e o e m) (mp : am_mul Q e o m p e)
    (ma : IntrinsicSum Q m p a) (ra : IntrinsicSum Q r a F)
    (sf : am_mul Q e o s F z) (zc : IntrinsicSum Q z c l) (lx : am_mul Q e o l x g)
    (en : RadialLe Q e o e n) (nq : am_mul Q e o n q e)
    (nb : IntrinsicSum Q n q b) (rb : IntrinsicSum Q r b A)
    (sk : am_mul Q e o s A v) (vc : IntrinsicSum Q v c k) (ky : am_mul Q e o k y g)
    (mh : IntrinsicSum Q m e h) (hn : RadialLe Q e o h n)
    (py : ro_positive Q e o y) (pl : ro_positive Q e o l) :
    ro_less Q e o l k ∧ ro_less Q e o y x := by
  have pm : ro_positive Q e o m := by
    obtain ⟨_,pi,ei⟩ := em
    exact ro_rise w pi (ro_unit w) (an_swap w ei)
  obtain ⟨_,pj,ej⟩ := en
  have pn := ro_rise w pj (ro_unit w) (an_swap w ej)
  have pe := thermal_le_scale w (inverse_positive w pm mp).1 em
    (am_one_right w (ad_axis w (am_reverse w mp))) (am_reverse w mp)
  have ah := thermal_le_add w (thermal_le_same w am_refl) pe ma mh
  have ab := thermal_le_lt w (thermal_le_trans w ah hn) ⟨q,inverse_positive w pn nq,nb⟩
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have zv := (ro_dilate w ps sf sk).mp ((thermal_translate w ra rb).mp ab)
  have lk := (thermal_translate w (an_swap w zc) (an_swap w vc)).mp zv
  obtain ⟨_,ly,_⟩ := am_total w (ad_axis w lx) y
  have ry := am_star_axis w (ro_self w py.1)
  have less := (ro_dilate w py (aq_comm w ly ry) (aq_comm w ky ry)).mp lk
  exact ⟨lk,(ro_dilate w pl ly lx).mpr less⟩

#print axioms thermal_return_drop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
