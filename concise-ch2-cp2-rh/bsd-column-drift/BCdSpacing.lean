import BSpSlope
import BATriangle
import BEOrder
import BHCBase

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

/-- Every spaced contribution of the unit row is a count. -/
theorem bcd_spacing_count (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (first : BKAt Q e o (BAOnes Q e) n d x) : rc_count Q e o x := by
  obtain ⟨s,_,nn⟩ := cd_mul w hn hn
  exact (ba_triangle w hd nd hn nn first).1

/-- At a fixed endpoint the scaled total can only decrease as the
    spacing increases. Each extra unit costs the gap in bsp_slope. -/
theorem bcd_spacing_drop (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (le : Within Q e o d m)
    (first : BKAt Q e o (BAOnes Q e) n d x)
    (last : BKAt Q e o (BAOnes Q e) n m y)
    (dx : am_mul Q e o d x u) (my : am_mul Q e o m y v) : Within Q e o v u := by
  have data := bk_at_data w (ba_ones w) hn
  obtain ⟨k,hk,dk⟩ := le
  refine rc_induct hk (fun i => ∀ m y v, IntrinsicSum Q d i m →
    BKAt Q e o (BAOnes Q e) n m y → am_mul Q e o m y v → Within Q e o v u)
    ?_ ?_ m y v dk last my
  · intro i io m y v di read mv
    have dm := (rc_add_zero w io).mp di
    have xy := data.2.2 d m x y hd nd dm first read
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev (am_congr w dx mv dm xy))⟩
  intro i j hi ih ij m y v dj read mv
  obtain ⟨a,di⟩ := (an_group w).reversible.toProbeSum.total d i
  have ha := count_add w hd hi di
  have na : ¬ SameRow Q a o := fun ao =>
    nd (ro_proper w (roc_nonnegative w hd) (roc_nonnegative w hi)
      ((ag_rows w am_refl am_refl ao).mp di)).1
  obtain ⟨b,ab⟩ := data.1 a ha na
  obtain ⟨c,ac,_⟩ := am_total w (cd_axis w ha) b
  obtain ⟨r,hr,_,vr⟩ := bsp_slope w ha na ((rc_add_step w ij di).mp dj) hn ab read ac mv
  exact within_trans w ⟨r,hr,vr⟩ (ih a b c di ab ac)

/-- The successor in a prime column contributes at most one copy
    of the old total even when counted p times. -/
theorem bcd_spacing (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hp : CountPrime Q e o p) (dm : am_mul Q e o p d m)
    (first : BKAt Q e o (BAOnes Q e) n d x)
    (last : BKAt Q e o (BAOnes Q e) n m y)
    (pz : am_mul Q e o p y z) : Within Q e o z x := by
  have hm := count_mul w hp.1 hd dm
  have nm := aq_live w dm hp.2.1 nd
  have dp := aq_comm w dm (cd_axis w hd)
  have le := divisor_within w hd nm ⟨p,hp.1,dp⟩
  have hx := bcd_spacing_count w hn hd nd first
  have hy := bcd_spacing_count w hn hm nm last
  obtain ⟨u,_,dx⟩ := cd_mul w hd hx
  obtain ⟨v,_,my⟩ := cd_mul w hm hy
  exact be_order w hd nd (count_mul w hp.1 hy pz) hx (bhc_assoc w dp pz my) dx
    (bcd_spacing_drop w hn hd nd le first last dx my)

#print axioms bcd_spacing_count
#print axioms bcd_spacing_drop
#print axioms bcd_spacing
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
