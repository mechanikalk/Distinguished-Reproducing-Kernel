import BWySquareScan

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

/-- Charge every position past twice the depth through n. Together
    they cost at most half of i l, yet at each such prime the square
    of that prime times its own charge covers the whole of i² l. -/
theorem bwy_square (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (nn : am_mul Q e o n n m) (cover : BACovers Q e o m l)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (two : IntrinsicSum Q e e q) (qi : am_mul Q e o q i k) :
    ∃ F x, BOData Q e o F ∧
      (∀ d u, rc_count Q e o d → ¬ SameRow Q d o → F d u → rc_count Q e o u) ∧
      BOScan Q e o F o n x ∧
      (∀ a b, am_mul Q e o q x a → am_mul Q e o i l b → Within Q e o a b) ∧
      ∀ p d u, CountPrime Q e o p → Smaller Q e o k p → Within Q e o p n →
        am_mul Q e o p p d → F p u →
        ∀ g v y, am_mul Q e o i i g → am_mul Q e o g l v →
          am_mul Q e o d u y → Within Q e o v y := by
  have hq := rc_succ (count_one w) two
  have hk := count_mul w hq hi qi
  have nk := aq_live w qi (roc_live w (count_one w) two) ni
  obtain ⟨g,hg,ii⟩ := cd_mul w hi hi
  obtain ⟨v,_,gl⟩ := cd_mul w hg hl
  have data := bwy_square_data w hn hk nk nn cover ⟨g,hg,aq_comm w gl (cd_axis w hl)⟩
  obtain ⟨x,scan⟩ := bo_exists w data (rc_null am_refl) hn
  refine ⟨_,x,data,fun _ _ _ _ hit => hit.1,scan,?_,?_⟩
  · intro a b qx il
    have hb := count_mul w hi hl il
    obtain ⟨hx,xo|⟨z,s,hz,_,xz,ks⟩⟩ := bwy_square_scan w hk nk scan
    · have ao := (am_zero w qx).mpr (.inr xo)
      exact within_trans w ⟨e,count_one w,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
        (be_pos w hb (aq_live w il ni nl))
    obtain ⟨t,_,kx⟩ := cd_mul w hk hx
    have ia := bhc_assoc w (aq_comm w qi (cd_axis w hi)) qx kx
    exact be_order w hi ni (count_mul w hq hx qx) hb ia (bhc_assoc w ii il gl)
      (be_mono w hk ⟨z,hz,xz⟩ kx ks)
  intro p d u hp kp pn pp hit r s y ir rl dy
  obtain ⟨a,ha,ap⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨t,_,prod⟩ := cd_mul w ha hp.1
  have tu := hit.2.2 kp pn a t ap prod
  have vs := am_congr w gl rl (am_congr w ii ir am_refl am_refl) am_refl
  have td := be_mono w hp.1 ⟨e,count_one w,ap⟩ (aq_comm w prod (cd_axis w hp.1)) pp
  exact be_mono w hit.1 td
    (aq_comm w (am_move w tu am_refl am_refl vs) (cd_axis w hit.1))
    (aq_comm w dy (cd_axis w hit.1))

#print axioms bwy_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
