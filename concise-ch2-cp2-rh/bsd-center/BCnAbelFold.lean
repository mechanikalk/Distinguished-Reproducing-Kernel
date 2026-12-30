import BCnAbelOnce

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f n d t : X}

theorem bcn_abel_data (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    BOData Q e o (BCnL Q e o n) :=
  bk_scan_data (R':=fun d => BOTotal Q e o (BKStride Q e o (BAOnes Q e) d)) w
    (fun _ hd nd => bo_sum_data w (bo_sum_data w (bk_stride w (ba_ones w) hd nd)))
    (fun _ hj _ => bk_at_data w (ba_ones w) hj) hn

/-- At fixed spacing d, the same factor G(d) passes through all three scans. -/
theorem bcn_abel_row (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (read : BOScan Q e o (BOTotal Q e o (BLTerm Q e o (BAOnes Q e) G d)) o n t) :
    BCnAbelMul Q e o G (BCnL Q e o n) d t := by
  obtain ⟨a,da⟩ := data.1 d hd nd
  obtain ⟨b,db⟩ := (bcn_abel_data w hn).1 d hd nd
  have ra := am_star_axis w (whole_real w (data.2.1 d a hd nd da))
  have row := bl_rows w (ba_ones w) data hd nd
  have stride := bk_stride w (ba_ones w) hd nd
  have scale : ∀ x i j, rc_count Q e o x → ¬ SameRow Q x o →
      BKStride Q e o (BAOnes Q e) d x i → BLTerm Q e o (BAOnes Q e) G d x j →
      am_mul Q e o a i j := by
    rintro x i j hx nx xi ⟨u,v,du,xv,uv⟩
    exact am_move w uv (data.2.2 d d u a hd nd am_refl du da)
      (stride.2.2 x x v i hx nx am_refl xv xi) am_refl
  refine ⟨a,b,da,db,?_⟩
  exact bl_fold_scale (F:=BOTotal Q e o (BKStride Q e o (BAOnes Q e) d)) w
    (bo_sum_data w (bo_sum_data w row)) ra
    (fun _ _ _ _ _ => bl_fold_scale (F:=BOScan Q e o (BKStride Q e o (BAOnes Q e) d) o) w
      (bo_sum_data w row) ra (fun _ _ _ _ _ => bl_fold_scale w row ra scale)) db read

/-- Use the common spacing range through n at every earlier endpoint.
    At each input only its divisors contribute to the inner sum. -/
theorem bcn_abel_fold (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n)
    (total : BOScan Q e o (BOTotal Q e o (BODiv Q e o G)) o n t) :
    BOScan Q e o (BCnAbelMul Q e o G (BCnL Q e o n)) o n t := by
  let T := BLTerm Q e o (BAOnes Q e) G
  let R := fun d => BOTotal Q e o (T d)
  have ones := ba_ones w
  have rows := fun d hd nd => bl_rows w ones data (m:=d) hd nd
  have cols := fun i hi ni => bl_cols w ones data (n:=i) hi ni
  have lines := fun d hd nd => bo_sum_data w (bo_sum_data w (rows d hd nd))
  have across : ∀ i, rc_count Q e o i → ¬ SameRow Q i o →
      BOData Q e o (fun d v => R d i v) := fun i hi _ =>
    bk_scan_data (R':=fun d => BOScan Q e o (T d) o) w
      (fun d hd nd => bo_sum_data w (rows d hd nd))
      (fun _ hj _ => bk_scan_data (R':=T) w rows cols hj) hi
  obtain ⟨u,left⟩ := bo_exists w (bk_scan_data (R':=R) w lines across hn) (rc_null am_refl) hn
  obtain ⟨v,right⟩ := bo_exists w (bk_scan_data (R':=fun i d => R d i) w across lines hn)
    (rc_null am_refl) hn
  have uv := bk_swap (R':=R) w lines across hn hn left right
  have sum := bk_scan_data (R':=fun i d => T d i) w cols rows hn
  have div := bo_repeat_data w data
  have vt : SameRow Q v t := by
    refine bo_prefix w am_refl ?_ right total am_refl
    intro i j a b hi ni bound ij scan atJ
    obtain ⟨x,mid⟩ := bo_exists w (bo_sum_data w sum) (rc_null am_refl) hi
    obtain ⟨y,atI⟩ := (bo_sum_data w (bo_sum_data w div)).1 i hi ni
    have ax := bk_fold (R':=T) w rows cols hn hi scan mid
    refine am_trans ax (am_trans (bk_total_prefix w div ?_ mid atI)
      ((bo_sum_data w (bo_sum_data w div)).2.2 i j y b hi ni ij atI atJ))
    intro k _ _ hk nk ki
    exact ba_fold_column w data hk nk (within_trans w ki bound)
  refine ba_fold_move w ?_ (am_trans uv vt)
  refine left (fun i x => BOScan Q e o (BCnAbelMul Q e o G (BCnL Q e o n)) o i x)
    (fun _ _ => bo_start) ?_
  intro i d x y hi prev id' step
  have hd := rc_succ hi id'
  obtain ⟨hit,z,read,xz⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  exact bo_next hi prev id' (.inl ⟨hit,z,bcn_abel_row w data hn hd (roc_live w hi id') read,xz⟩)

#print axioms bcn_abel_data
#print axioms bcn_abel_row
#print axioms bcn_abel_fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
