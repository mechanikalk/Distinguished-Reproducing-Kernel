import BNPolar
import BNGap
import BNFlip

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

/-- The two measured ordinates give m(U+V) = u(r+s)+2mb.
    Remove the common su to find the remaining distance product. -/
theorem bn_residual (w : rw_marked Q e o f M D P)
    (mm : am_mul Q e o m m u) (mb : am_mul Q e o m b v)
    (vv : IntrinsicSum Q v v j) (mr : am_mul Q e o m r E)
    (ms : am_mul Q e o m s F) (eb : IntrinsicSum Q E b U) (fb : IntrinsicSum Q F b V)
    (uv : IntrinsicSum Q U V l) (ml : am_mul Q e o m l B)
    (ur : am_mul Q e o u r R) (us : am_mul Q e o u s H)
    (rj : IntrinsicSum Q R j N) (ah : IntrinsicSum Q A H a) (bk : IntrinsicSum Q B k a) :
    IntrinsicSum Q N k A := by
  have grp := an_group w
  have am := ad_axis w mm
  obtain ⟨_,me,_⟩ := am_total w am E
  obtain ⟨_,mf,_⟩ := am_total w am F
  have me' := am_move w me am_refl am_refl (am_congr w (am_compose w mm mr me) ur am_refl am_refl)
  have mf' := am_move w mf am_refl am_refl (am_congr w (am_compose w mm ms mf) us am_refl am_refl)
  obtain ⟨_,mu,_⟩ := am_total w am U
  obtain ⟨_,mv,_⟩ := am_total w am V
  obtain ⟨_,rh⟩ := grp.reversible.toProbeSum.total R H
  have hj := bp_grid w (ag_distrib w eb me' mb mu) (ag_distrib w fb mf' mb mv)
    (ag_distrib w uv mu mv ml) rh vv
  have nh := bp_swap w rh hj rj
  obtain ⟨_,nk⟩ := grp.reversible.toProbeSum.total N k
  have eq := grp.cancel (an_swap w (bp_swap w nh bk nk)) (an_swap w ah) am_refl
  exact (ag_rows w am_refl am_refl eq).mp nk

/-- If the intercept and first distance vanish, the other two
    distances multiply to the form at the anchor. -/
theorem bn_zero (w : rw_marked Q e o f M D P)
    (ro : SameRow Q r o) (bo : SameRow Q b o)
    (mb : am_mul Q e o m b v) (vv : IntrinsicSum Q v v j)
    (ur : am_mul Q e o u r R) (rj : IntrinsicSum Q R j N) (nk : IntrinsicSum Q N k A) :
    SameRow Q k A := by
  have vo := (am_zero w mb).mpr (.inr bo)
  have jo := am_trans (am_rev ((rc_add_zero w vo).mp vv)) vo
  have no := am_trans (am_rev ((rc_add_zero w jo).mp rj)) ((am_zero w ur).mpr (.inr ro))
  exact (rc_add_zero w no).mp (an_swap w nk)

#print axioms bn_residual
#print axioms bn_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
