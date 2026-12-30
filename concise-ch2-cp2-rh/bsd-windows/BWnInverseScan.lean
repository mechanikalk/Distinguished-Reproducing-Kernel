import BCvReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Removing one p-spaced copy and then spacing by d removes the
    copy at dp from the d-spaced first scan. Both scans stop at n. -/
theorem bwn_inverse_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (rel : BSpDiff Q e o p F G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dp : am_mul Q e o d p r)
    (left : BOScan Q e o (BKStride Q e o F d) o n x) (mid : BOScan Q e o (BKStride Q e o F r) o n y)
    (right : BOScan Q e o (BKStride Q e o G d) o n z) : IntrinsicSum Q z y x := by
  have aux := bk_stride w data (count_mul w hd hp.1 dp) (aq_live w dp nd hp.2.1)
  have dst := bk_stride w out hd nd
  refine bsp_diff_scan (F:=BKStride Q e o F d) w aux dst ?_ left mid right
  intro i a b c hi ni first second last
  rcases first with ⟨q,hq,dq,qa⟩|⟨miss,ao⟩
  · have nq := fun qo => ni ((am_zero w dq).mpr (.inr qo))
    obtain ⟨u,qu⟩ := (bk_stride w data hp.1 hp.2.1).1 q hq nq
    obtain ⟨v,qv⟩ := out.1 q hq nq
    have iu : BKStride Q e o F r i u := by
      rcases qu with ⟨j,hj,pj,ju⟩|⟨no,uo⟩
      · exact .inl ⟨j,hj,am_compose w dp pj dq,ju⟩
      exact .inr ⟨fun hit => no (bhc_unscale w nd hp.1 dp dq hit),uo⟩
    have ub := aux.2.2 i i u b hi ni am_refl iu second
    have vc := dst.2.2 i i v c hi ni am_refl (.inl ⟨q,hq,dq,qv⟩) last
    exact (ag_rows w vc ub am_refl).mp (rel q a u v hq nq qa qu qv)
  have no : ¬ CountDvd Q e o r i := fun hit => miss (cd_trans w ⟨p,hp.1,dp⟩ hit)
  have bo := aux.2.2 i i b o hi ni am_refl second (.inr ⟨no,am_refl⟩)
  have co := dst.2.2 i i c o hi ni am_refl last (.inr ⟨miss,am_refl⟩)
  exact (rc_add_zero w bo).mpr (am_trans co (am_rev ao))

/-- Agreement on positive indices survives a common spacing and
    the first scan, including the empty endpoint. -/
theorem bwn_inverse_agree (w : rw_marked Q e o f M D P)
    (out : BOData Q e o G) (eq : BOAgree Q e o F G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (left : BOScan Q e o (BKStride Q e o F d) o n x)
    (right : BOScan Q e o (BKStride Q e o G d) o n y) : SameRow Q x y := by
  have dst := bk_stride w out hd nd
  exact bo_forward w dst (be_scan_outer w out hd nd eq) left right

/-- The first scan at each spacing is itself a row indexed by spacings. -/
theorem bwn_inverse_scans (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hn : rc_count Q e o n) :
    BOData Q e o (fun d x => BOScan Q e o (BKStride Q e o F d) o n x) :=
  bk_scan_data (R':=BKStride Q e o F) w
    (fun _ => bk_stride w data) (fun _ => bk_column w data) hn

/-- If every positive spacing through n divides t, only spacing one
    contributes to each of the first n entries of the filtered pass. -/
theorem bwn_inverse_end (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (cover : BACovers Q e o n t)
    (hit : BOScan Q e o F o n v) :
    ∃ u, BOScan Q e o (BKStride Q e o
      (BDsPass Q e o (BSpRough Q e o t (BAOnes Q e)) F) e) o n u ∧ SameRow Q u v := by
  have he := count_one w
  have ne := am_one_live w
  have rough := bsp_rough_data w (ba_ones w) ht nt
  have out := bds_data w rough data
  obtain ⟨u,read⟩ := (bo_sum_data w (bk_stride w out he ne)).1 n hn nn
  refine ⟨u,read,am_rev (bo_prefix w am_refl ?_ hit
    (bds_stride w out he ne hn am_one_left read) am_refl)⟩
  intro i j a b hi ni lim ij ia jb
  obtain ⟨c,ic⟩ := (bds_data w data rough).1 i hi ni
  obtain ⟨z,iz⟩ := out.1 i hi ni
  refine am_trans (bk_div_spot w he ne (be_pos w hi ni) ?_ ic)
    (am_trans (bds_flip w data rough i c z hi ni ic iz) (out.2.2 i j z b hi ni ij iz jb))
  intro m x hm nm mx
  constructor
  · intro em
    exact (bl_cols w data rough hi ni).2.2 e m a x he ne em
      ⟨e,a,bsp_rough_one w ht nt (show BAOnes Q e e e from am_refl),
        .inl ⟨i,hi,am_one_left,ia⟩,am_one_left⟩ mx
  intro diff
  obtain ⟨p,hp,pm⟩ := count_prime_factor w hm nm (fun me => diff (am_rev me))
  obtain ⟨r,s,mr,ms,rs⟩ := mx
  rcases mr with ⟨_,ro⟩|⟨keep,_⟩
  · exact (am_zero w rs).mpr (.inl ro)
  rcases ms with ⟨d,hd,md,_⟩|⟨_,so⟩
  · have mi := divisor_within w hm ni ⟨d,hd,md⟩
    exact (keep p hp pm (cd_trans w pm (cover m hm nm (within_trans w mi lim)))).elim
  exact (am_zero w rs).mpr (.inr so)

#print axioms bwn_inverse_stride
#print axioms bwn_inverse_agree
#print axioms bwn_inverse_scans
#print axioms bwn_inverse_end
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
