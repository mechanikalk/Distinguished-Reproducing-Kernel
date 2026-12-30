import OPOrbitInject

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


/-- The two exponents fit in the interval from J through J + mW
    with the upper endpoint excluded, using W as the digit bound. -/
theorem op_orbit_label {J W : X} (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (hM : rc_count Q e o m) (hW : rc_count Q e o W)
    (mw : am_mul Q e o m W z) (sum : IntrinsicSum Q J z b)
    (hj : rc_count Q e o j) (jm : Smaller Q e o j m)
    (hx : rc_count Q e o x) (xw : Smaller Q e o x W) :
    ∃ v y L, am_mul Q e o j W v ∧ IntrinsicSum Q v x y ∧ IntrinsicSum Q J y L ∧
      rc_count Q e o L ∧ Smaller Q e o L b ∧ Within Q e o J L := by
  obtain ⟨y,hy,yz,_,_,_,v,wj,vx⟩ :=
    op_word_append w hW (aq_comm w mw (cd_axis w hW)) hj jm hx xw
  obtain ⟨L,jy⟩ := (an_group w).reversible.toProbeSum.total J y
  have hL := count_add w hJ hy jy
  have hb := count_add w hJ (count_mul w hM hW mw) sum
  have lb := (op_bound w hb hL).resolve_left (fun bl =>
    read_no_back w yz ((op_shift w sum jy).mp bl))
  exact ⟨v,y,L,aq_comm w wj (cd_axis w hj),vx,jy,hL,lb,y,hy,jy⟩

/-- Cancelling the common offset gives equal dividends. The two
    remainders below W and the corresponding quotients agree by rows. -/
theorem op_orbit_unlabel {J W L R : X} (w : rw_marked Q e o f M D P)
    (hW : rc_count Q e o W)
    (hj : rc_count Q e o j) (hx : rc_count Q e o x) (xw : Smaller Q e o x W)
    (jw : am_mul Q e o j W v) (vx : IntrinsicSum Q v x y) (jy : IntrinsicSum Q J y L)
    (hk : rc_count Q e o k) (hu : rc_count Q e o u) (uw : Smaller Q e o u W)
    (kw : am_mul Q e o k W p) (pu : IntrinsicSum Q p u z) (jz : IntrinsicSum Q J z R)
    (same : SameRow Q L R) : SameRow Q j k ∧ SameRow Q x u := by
  have yz := (an_group w).cancel jy jz same
  have left : CountDivision Q e o W z j x :=
    ⟨hj,hx,xw,v,aq_comm w jw (cd_axis w hW),(ag_rows w am_refl am_refl yz).mp vx⟩
  have right : CountDivision Q e o W z k u := ⟨hk,hu,uw,p,aq_comm w kw (cd_axis w hW),pu⟩
  exact residue_unique w hW left right

#print axioms op_orbit_label
#print axioms op_orbit_unlabel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
