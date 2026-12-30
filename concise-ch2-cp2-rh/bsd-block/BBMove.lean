import BBMoveTerm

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

/-- For a scan through a common endpoint, moving its input back by
    one spacing moves the answer back by the same spacing. A quotient
    remains within the original range of the scan. -/
theorem bb_move_stride (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (ret : ∀ q s t, rc_count Q e o q → ¬ SameRow Q q o → Within Q e o q n →
      BOScan Q e o (fun m v => BLTerm Q e o F G m q v) o n s →
      I q t → SameRow Q s t) :
    ∀ x u y, rc_count Q e o x → ¬ SameRow Q x o → Within Q e o x n →
      BOScan Q e o (fun m v => BLTerm Q e o (BKStride Q e o F p) G m x v) o n u →
      BKStride Q e o I p x y → SameRow Q u y := by
  rintro x u y _ nx xn scan (⟨q,hq,pq,qy⟩|⟨miss,yo⟩)
  · have nq := fun qo => nx ((am_zero w pq).mpr (.inr qo))
    have qx := divisor_within w hq nx ⟨p,hp.1,aq_comm w pq (cd_axis w hq)⟩
    refine ret q u y hq nq (within_trans w qx xn) ?_ qy
    refine scan (BOScan Q e o (fun m v => BLTerm Q e o F G m q v) o)
      (fun _ _ => bo_start) ?_
    rintro i m j t hi prev im (⟨hit,v,⟨a,b,ma,mb,ab⟩,jv⟩|no)
    · have row := be_scan_hit w hp.1 hp.2.1 (rc_succ hi im) (roc_live w hi im) pq mb
      exact bo_next hi prev im (.inl ⟨hit,v,⟨a,b,ma,row,ab⟩,jv⟩)
    exact bo_next hi prev im (.inr no)
  refine am_trans (bk_zero w ?_ scan) (am_rev yo)
  rintro m v hm _ ⟨a,b,_,mb,ab⟩
  refine (am_zero w ab).mpr (.inr ?_)
  rcases mb with ⟨d,_,md,inner⟩|⟨_,bo⟩
  · rcases inner with ⟨c,hc,pc,_⟩|⟨_,bo⟩
    · obtain ⟨r,hr,mc⟩ := cd_mul w hm hc
      exact (miss ⟨r,hr,packet_commute w mc pc md⟩).elim
    exact bo
  exact bo

/-- Weight the four readings of a filter at every spacing and add.
    A return of the original reading identifies the first three sums
    with the index and its two earlier values in the prime column. -/
theorem bb_move (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o H) (coeff : BOData Q e o G)
    (ret : BLReturn Q e o F G) (hp : CountPrime Q e o p) (ha : Whole Q e o a)
    (rel : BEFilter Q e o p a F H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (first : BKStride Q e o (BLIndex Q) p n y)
    (second : BKStride Q e o (BKStride Q e o (BLIndex Q) p) p n z)
    (scan : BOScan Q e o (fun m v => BLTerm Q e o H G m n v) o n t) :
    BEEq Q e o p a n y z t := by
  have one := bk_stride w data hp.1 hp.2.1
  have two := bk_stride w one hp.1 hp.2.1
  have ra := am_star_axis w (whole_real w ha)
  have target := bl_cols w out coeff hn nn
  obtain ⟨x,start⟩ := bo_exists w (bl_cols w data coeff hn nn) (rc_null am_refl) hn
  obtain ⟨i,j,k,si,sj,sk,eq⟩ :=
    be_scan (F:=fun m v => BLTerm Q e o F G m n v) w
      (bl_cols w one coeff hn nn) (bl_cols w two coeff hn nn) target (cd_axis w hp.1) ra
      (fun _ _ _ _ _ hm nm => bb_move_term w data out coeff hp ra rel hn nn hm nm) start
  have once := bb_move_stride (F:=F) (G:=G) (I:=BLIndex Q) (n:=n) w hp
    (fun _ _ _ hq nq qn l qt => am_trans (bl_total_pad w data coeff ret hq nq qn l) qt)
  have twice := bb_move_stride (F:=BKStride Q e o F p) (G:=G)
    (I:=BKStride Q e o (BLIndex Q) p) (n:=n) w hp once
  exact be_scan_move w eq (ret n x hn nn start)
    (once n i y hn nn (bo_inside w) si first) (twice n j z hn nn (bo_inside w) sj second)
    (bk_same w target sk scan)

#print axioms bb_move_stride
#print axioms bb_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
