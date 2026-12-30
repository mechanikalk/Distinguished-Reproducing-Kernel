import BAReturn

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

/-- A single weight multiplies all four entries of a comparison. -/
theorem bb_move_scale (w : rw_marked Q e o f M D P)
    (eq : BEEq Q e o p a x y z t) (bx : am_mul Q e o b x i)
    (by' : am_mul Q e o b y j) (bz : am_mul Q e o b z k)
    (bt : am_mul Q e o b t l) : BEEq Q e o p a i j k l := by
  obtain ⟨c,d,s,pz,ay,xc,td⟩ := eq
  have rb := ad_axis w bx
  obtain ⟨u,bc,_⟩ := am_total w rb c
  obtain ⟨v,bd,_⟩ := am_total w rb d
  obtain ⟨r,bs,_⟩ := am_total w rb s
  exact ⟨u,v,r,packet_commute w bz pz bc,packet_commute w by' ay bd,
    ag_distrib w xc bx bc bs,ag_distrib w td bt bd bs⟩

/-- At each spacing m the comparison holds at the quotient. If m
    misses n, the four readings are all blank. In either case the
    weight is the same row on all four entries. -/
theorem bb_move_term (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o H) (coeff : BOData Q e o G)
    (hp : CountPrime Q e o p) (ra : Aligned Q e a) (rel : BEFilter Q e o p a F H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (l : BLTerm Q e o F G m n x)
    (first : BLTerm Q e o (BKStride Q e o F p) G m n y)
    (second : BLTerm Q e o (BKStride Q e o (BKStride Q e o F p) p) G m n z)
    (r : BLTerm Q e o H G m n t) : BEEq Q e o p a x y z t := by
  obtain ⟨b,i,mb,mi,bi⟩ := l
  obtain ⟨c,j,mc,mj,cj⟩ := first
  obtain ⟨d,k,md,mk,dk⟩ := second
  obtain ⟨g,h,mg,mh,gh⟩ := r
  refine bb_move_scale w ?_ bi
    (am_move w cj (coeff.2.2 m m c b hm nm am_refl mc mb) am_refl am_refl)
    (am_move w dk (coeff.2.2 m m d b hm nm am_refl md mb) am_refl am_refl)
    (am_move w gh (coeff.2.2 m m g b hm nm am_refl mg mb) am_refl am_refl)
  have one := bk_stride w data hp.1 hp.2.1
  have two := bk_stride w one hp.1 hp.2.1
  have left := bk_stride w one hm nm
  have mid := bk_stride w two hm nm
  have right := bk_stride w out hm nm
  rcases mi with ⟨q,hq,mq,qi⟩|⟨miss,io⟩
  · have nq := fun qo => nn ((am_zero w mq).mpr (.inr qo))
    obtain ⟨u,qu⟩ := one.1 q hq nq
    obtain ⟨v,qv⟩ := two.1 q hq nq
    obtain ⟨s,qs⟩ := out.1 q hq nq
    exact be_scan_move w (rel q i u v s hq nq qi qu qv qs) am_refl
      (left.2.2 n n u j hn nn am_refl (.inl ⟨q,hq,mq,qu⟩) mj)
      (mid.2.2 n n v k hn nn am_refl (.inl ⟨q,hq,mq,qv⟩) mk)
      (right.2.2 n n s h hn nn am_refl (.inl ⟨q,hq,mq,qs⟩) mh)
  have jo := left.2.2 n n j o hn nn am_refl mj (.inr ⟨miss,am_refl⟩)
  have ko := mid.2.2 n n k o hn nn am_refl mk (.inr ⟨miss,am_refl⟩)
  have ho := right.2.2 n n h o hn nn am_refl mh (.inr ⟨miss,am_refl⟩)
  exact ⟨o,o,o,am_move w (am_zero_right w (cd_axis w hp.1)) am_refl (am_rev ko) am_refl,
    am_move w (am_zero_right w ra) am_refl (am_rev jo) am_refl,
    (rc_add_zero w am_refl).mpr io,(rc_add_zero w am_refl).mpr ho⟩

#print axioms bb_move_scale
#print axioms bb_move_term
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
