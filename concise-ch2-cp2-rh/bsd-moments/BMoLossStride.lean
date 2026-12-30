import BSzReturn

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
variable {F G W : X → X → Prop}

/-- The first contribution of the proper scan survives in the stopped row.
    The next proper scan is blank there, since it sees only earlier rows. -/
theorem bmo_loss_first (w : rw_marked Q e o f M D P)
    (path : BInStack Q e o (BAOnes Q e) s W) :
    ∃ d x, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      BSzKeep Q e o W W d x ∧ ¬ SameRow Q x o := by
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have prime : CountPrime Q e o p :=
    ⟨rc_succ (count_one w) two,ri_two_live w two,
      fun pe => am_one_live w (rc_injective w two zero pe),
      fun _ _ ha hb => factor_two w ha hb two⟩
  obtain ⟨hs,data⟩ := bin_layer w (ba_ones w) path
  obtain ⟨d,_,pow,_⟩ := rpow_total w (cd_axis w prime.1) hs
  have first := (bin_threshold w two prime (ba_ones w) am_refl path pow).1
  obtain ⟨hd,nd⟩ := tally_input w ((multiplicity_power w prime pow p).1 am_refl)
  obtain ⟨x,dx⟩ := data.1 d hd nd
  obtain ⟨v,a,ha,ad,scan⟩ := (bin_data w data).1 d hd nd
  have stop : BSzStop Q e o W d := ⟨v,⟨a,ha,ad,scan⟩,
    bin_before w first ⟨e,count_one w,am_one_live w,ad⟩ scan⟩
  exact ⟨d,x,hd,nd,.inl ⟨stop,dx⟩,fun xo =>
    am_one_live w (am_trans (am_rev (first.2 x dx)) xo)⟩

/-- If F is nonnegative with a nonblank entry at d, its divisor scan
    at every multiple of d is at least one. -/
theorem bmo_loss_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (di : F d i) (ni : ¬ SameRow Q i o)
    (nn : ¬ SameRow Q n o)
    (nx : BKStride Q e o (BAOnes Q e) d n x) (ny : BODiv Q e o F n y) :
    Within Q e o x y := by
  have hy := bsz_div_scan w pos ny
  rcases nx with ⟨a,ha,da,xe⟩|⟨_,xo⟩
  · have dvd : CountDvd Q e o d n := ⟨a,ha,da⟩
    have nz := fun yo => ni (bsz_scan_zero w data pos ny yo hd nd dvd (divisor_within w hd nn dvd) di)
    obtain ⟨b,hb,eb⟩ := be_pos w hy nz
    exact ⟨b,hb,(ag_rows w (am_rev xe) am_refl am_refl).mp eb⟩
  exact ⟨y,hy,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩

/-- For the first total u of DF at endpoint n, the stride comparison
    gives n ≤ d u + d, including when n is before d. -/
theorem bmo_loss_prefix (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (pos : ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → F n x → rc_count Q e o x)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (di : F d i) (ni : ¬ SameRow Q i o)
    (hn : rc_count Q e o n) (read : BOScan Q e o (BODiv Q e o F) o n u)
    (du : am_mul Q e o d u v) (vd : IntrinsicSum Q v d z) : Within Q e o n z := by
  have stride := bk_stride w (ba_ones w) hd nd
  obtain ⟨_,atN⟩ := bo_exists w (bo_sum_data w stride) (rc_null am_refl) hn
  obtain ⟨_,q,r,_,_,_,_,_,_,_,_,_,⟨_,_,⟨b,hb,_,rb⟩,t,dq,tr⟩,_,_,_,_,_,first,scan,_⟩ :=
    bk_interpolate w (ba_ones w) hd nd hn atN
  have le := bsz_scan_le w stride (bo_repeat_data w data)
    (fun _ _ _ _ => bmo_loss_stride w data pos hd nd di ni) scan read
  exact bds_harmonic_add w (be_mono w hd le
    (am_move w dq am_refl (am_rev (ba_triangle_scan w first)) am_refl) du) ⟨b,hb,rb⟩ tr vd

theorem bmo_loss_cancel (w : rw_marked Q e o f M D P)
    (ac : IntrinsicSum Q a c x) (bc : IntrinsicSum Q b c y)
    (le : Within Q e o x y) : Within Q e o a b := by
  obtain ⟨d,hd,xd⟩ := le
  obtain ⟨t,ad⟩ := (an_group w).reversible.toProbeSum.total a d
  have tb := (an_group w).cancel (an_swap w (bp_swap w ac xd ad)) (an_swap w bc) am_refl
  exact ⟨d,hd,(ag_rows w am_refl am_refl tb).mp ad⟩

#print axioms bmo_loss_first
#print axioms bmo_loss_stride
#print axioms bmo_loss_prefix
#print axioms bmo_loss_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
