import BQrReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f n u : X} {F G : X → X → Prop}

/-- Read the same divisor scan by inserting a blank at each missed spacing. -/
theorem bsm_div_scan (w : rw_marked Q e o f M D P)
    (read : BODiv Q e o F n u) :
    BOScan Q e o (BFsKeep Q o (fun d => CountDvd Q e o d n) F) o n u := by
  refine read (BOScan Q e o (BFsKeep Q o (fun d => CountDvd Q e o d n) F) o)
    (fun _ _ ao bo => bo_start ao bo) ?_
  intro a b x y ha old ab step
  refine bo_next ha old ab (.inl ⟨cd_zero w (rc_succ ha ab) am_refl,?_⟩)
  rcases step with ⟨hit,z,bz,xz⟩|⟨miss,xy⟩
  · exact ⟨z,.inl ⟨hit,bz⟩,xz⟩
  exact ⟨o,.inr ⟨miss,am_refl⟩,(rc_add_zero w am_refl).mpr xy⟩

/-- Filter the common rectangle by divisors of n, then exchange the scans.
    At each fixed spacing the coefficient multiplies the entire divisor scan. -/
theorem bsm_commute (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (coeff : BOData Q e o G) :
    BOAgree Q e o (BODiv Q e o (BDsPass Q e o F G))
      (BDsPass Q e o (BODiv Q e o F) G) := by
  intro n u v hn nn left right
  let cells := fun m => BFsKeep Q o (fun d => CountDvd Q e o d n) (BLTerm Q e o F G m)
  have test : BFsTest Q e o (fun d => CountDvd Q e o d n) :=
    ⟨fun _ hd _ => cd_decide w hd hn,fun _ _ _ _ ab =>
      ⟨fun h => cd_move w h ab am_refl,fun h => cd_move w h (am_rev ab) am_refl⟩⟩
  have rows : ∀ m, rc_count Q e o m → ¬ SameRow Q m o → BOData Q e o (cells m) :=
    fun _ hm nm => bfs_keep w (bl_rows w data coeff hm nm) test
  have cols : ∀ d, rc_count Q e o d → ¬ SameRow Q d o →
      BOData Q e o (fun m x => cells m d x) := by
    intro d hd nd
    exact bfs_keep (C := fun _ => CountDvd Q e o d n) w (bl_cols w data coeff hd nd)
      ⟨fun _ _ _ => cd_decide w hd hn,fun _ _ _ _ _ => Iff.rfl⟩
  have down : BOScan Q e o
      (fun d x => BOScan Q e o (fun m y => cells m d y) o n x) o n u := by
    refine bqr_scan w ?_ (bsm_div_scan w left)
    intro d x hd nd dn dx
    obtain ⟨y,line⟩ := bo_exists w (cols d hd nd) (rc_null am_refl) hn
    refine ba_fold_move w line ?_
    rcases dx with ⟨hit,read⟩|⟨miss,xo⟩
    · refine bds_pad w data coeff hd nd dn read (bqr_scan w ?_ line)
      intro m t _ _ _ cell
      exact (Or.resolve_right cell (fun h => h.1 hit)).2
    refine am_trans (bk_zero w ?_ line) (am_rev xo)
    intro m t _ _ cell
    exact (Or.resolve_left cell (fun h => miss h.1)).2
  obtain ⟨z,across⟩ := bo_exists w (bk_scan_data (R':=cells) w rows cols hn)
    (rc_null am_refl) hn
  refine am_trans (am_rev (bk_swap (R':=cells) w rows cols hn hn across down))
    (bo_forward w (bl_cols w (bo_repeat_data w data) coeff hn nn) ?_ across right)
  rintro m i j hm nm line ⟨a,b,ma,mb,ab⟩
  have stride := bk_stride w data hm nm
  have ra := am_star_axis w (whole_real w (coeff.2.1 m a hm nm ma))
  obtain ⟨y,div⟩ := (bo_repeat_data w stride).1 n hn nn
  refine am_congr w (bl_fold_scale w (rows m hm nm) ra ?_ (bsm_div_scan w div) line)
    ab am_refl (be_scan_stride w data hm nm n y b hn nn div mb)
  intro d s t hd nd ds dt
  rcases ds with ⟨hit,read⟩|⟨miss,so⟩
  · obtain ⟨c,l,mc,dl,cl⟩ := (Or.resolve_right dt (fun h => h.1 hit)).2
    exact am_move w cl (coeff.2.2 m m c a hm nm am_refl mc ma)
      (stride.2.2 d d l s hd nd am_refl dl read) am_refl
  have to' := (Or.resolve_left dt (fun h => miss h.1)).2
  exact am_move w (am_zero_right w ra) am_refl (am_rev so) (am_rev to')

#print axioms bsm_div_scan
#print axioms bsm_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
