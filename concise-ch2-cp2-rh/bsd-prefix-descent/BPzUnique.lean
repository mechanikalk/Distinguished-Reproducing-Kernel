import BPzPrefix
import BPzMass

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
variable {G : X → X → Prop}

/-- Compare only prefixes actually read. Opposite signs can represent
    the same signed row only when both magnitudes vanish. -/
theorem bpz_size_same (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (ij : SameRow Q i j)
    (left : BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o) i a)
    (right : BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o) j b) :
    SameRow Q a b := by
  obtain ⟨ha,x,ix,sx⟩ := left
  obtain ⟨hb,y,jy,sy⟩ := right
  have xy := bcn_mean_equal w data ij ix jy
  rcases sx with xa|ax
  · rcases sy with yb|by'
    · exact am_trans (am_rev xa) (am_trans xy yb)
    obtain ⟨bo,ao⟩ := ro_proper w (roc_nonnegative w hb) (roc_nonnegative w ha)
      ((ag_rows w am_refl (am_trans (am_rev xy) xa) am_refl).mp by')
    exact am_trans ao (am_rev bo)
  rcases sy with yb|by'
  · obtain ⟨ao,bo⟩ := ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb)
      ((ag_rows w am_refl (am_trans xy yb) am_refl).mp ax)
    exact am_trans ao (am_rev bo)
  exact an_unique w (an_swap w ((ag_rows w am_refl xy am_refl).mp ax)) (an_swap w by')

theorem bpz_absolute (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (left : BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o i x)
    (right : BOScan Q e o (BSmSize Q e o (BOScan Q e o (BSpSlice Q e o G l) o)) o i y) :
    SameRow Q x y := by
  refine bo_prefix w am_refl ?_ left right am_refl
  exact fun _ _ _ _ _ _ _ ij => bpz_size_same w data ij

/-- Both successive spacings are read from the same unit row at n.
    Their products with the spacings therefore fix the drop. -/
theorem bpz_gap_same (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (ij : SameRow Q i j)
    (left : BSpGap Q e o n i r) (right : BSpGap Q e o n j s) : SameRow Q r s := by
  obtain ⟨a,x,y,u,v,ia,ix,ay,iu,av,vr⟩ := left
  obtain ⟨b,p,q,c,d,jb,jp,bq,jc,bd,ds⟩ := right
  have grp := an_group w
  have read := (bk_at_data w (ba_ones w) hn).2.2
  have ab := grp.single ((ag_rows w ij am_refl am_refl).mp ia) jb
  have uc := am_congr w iu jc ij (read i j x p hi ni ij ix jp)
  have vd := am_congr w av bd ab (read a b y q (rc_succ hi ia) (roc_live w hi ia) ab ay bq)
  exact grp.cancel ((ag_rows w vd am_refl am_refl).mp vr) ds uc

theorem bpz_weight (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n)
    (left : BPzWeight Q e o G n l i x) (right : BPzWeight Q e o G n l i y) :
    SameRow Q x y := by
  refine bo_prefix w am_refl ?_ left right am_refl
  rintro d j u v hd nd _ dj ⟨r,a,dr,da,ra⟩ ⟨s,b,js,jb,sb⟩
  exact am_congr w ra sb (bpz_gap_same w hn hd nd dj dr js) (bpz_size_same w data dj da jb)

#print axioms bpz_size_same
#print axioms bpz_absolute
#print axioms bpz_gap_same
#print axioms bpz_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
