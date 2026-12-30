import BEBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop} {F G : X → X → Prop}
variable {e o f n p q m x y : X}

/-- At n = p q a term with successive spacings p and m reads
    the term at q with spacing m, including the missing entries. -/
theorem be_scan_hit (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (pq : am_mul Q e o p q n)
    (term : BKStride Q e o (BKStride Q e o F p) m n x) :
    BKStride Q e o F m q x := by
  rcases term with ⟨d,_,md,inner⟩|⟨miss,xo⟩
  · rcases inner with ⟨c,hc,pc,cx⟩|⟨no,xo⟩
    · obtain ⟨r,_,mc⟩ := cd_mul w hm hc
      have rq := (am_cancel w np (packet_commute w mc pc md) pq).mpr am_refl
      exact .inl ⟨c,hc,am_move w mc am_refl am_refl rq,cx⟩
    refine .inr ⟨?_,xo⟩
    rintro ⟨c,hc,mc⟩
    obtain ⟨r,_,pc⟩ := cd_mul w hp hc
    have rd := (am_cancel w nm (packet_commute w pc mc pq) md).mpr am_refl
    exact no ⟨c,hc,am_move w pc am_refl am_refl rd⟩
  refine .inr ⟨?_,xo⟩
  rintro ⟨c,hc,mc⟩
  obtain ⟨r,hr,pc⟩ := cd_mul w hp hc
  exact miss ⟨r,hr,packet_commute w pc mc pq⟩

/-- Interchange a fixed spacing and one divisor pass. Read by
    cofactors so both sums use the same range, even at a quotient. -/
theorem be_scan_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o) :
    BOAgree Q e o (BODiv Q e o (BKStride Q e o F p)) (BKStride Q e o (BODiv Q e o F) p) := by
  intro n x y hn nn left right
  have first := bk_stride w data hp np
  obtain ⟨t,scan⟩ := bo_exists w (bk_column w first hn nn) (rc_null am_refl) hn
  refine am_trans (bk_div w first hn nn hn (bo_inside w) left scan) ?_
  rcases right with ⟨q,hq,pq,read⟩|⟨miss,yo⟩
  · have nq := fun qo => nn ((am_zero w pq).mpr (.inr qo))
    have qn := divisor_within w hq nn ⟨p,hp,aq_comm w pq (cd_axis w hq)⟩
    have cols := bk_column w data hq nq
    obtain ⟨v,line⟩ := bo_exists w cols (rc_null am_refl) hn
    refine am_trans (bo_forward w cols ?_ scan line) (am_rev (bk_div w data hq nq hn qn read line))
    intro m i j hm nm l r
    exact cols.2.2 m m i j hm nm am_refl (be_scan_hit w hp np hm nm pq l) r
  refine am_trans (bk_zero w ?_ scan) (am_rev yo)
  rintro m i hm _ (⟨d,_,md,inner⟩|⟨_,io⟩)
  · rcases inner with ⟨c,hc,pc,_⟩|⟨_,io⟩
    · obtain ⟨r,hr,mc⟩ := cd_mul w hm hc
      exact (miss ⟨r,hr,packet_commute w mc pc md⟩).elim
    exact io
  exact io

theorem be_scan_outer (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (agree : BOAgree Q e o F G) :
    BOAgree Q e o (BKStride Q e o F p) (BKStride Q e o G p) := by
  rintro n x y hn nn (⟨q,hq,pq,qx⟩|⟨miss,xo⟩) right
  · have nq := fun qo => nn ((am_zero w pq).mpr (.inr qo))
    obtain ⟨z,qz⟩ := out.1 q hq nq
    exact am_trans (agree q x z hq nq qx qz) ((bk_stride w out hp np).2.2 n n z y hn nn
      am_refl (.inl ⟨q,hq,pq,qz⟩) right)
  exact (bk_stride w out hp np).2.2 n n x y hn nn am_refl (.inr ⟨miss,xo⟩) right

#print axioms be_scan_hit
#print axioms be_scan_stride
#print axioms be_scan_outer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
