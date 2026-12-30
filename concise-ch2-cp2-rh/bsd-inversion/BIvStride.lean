import BCrReturn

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
    copy at dp from the d-spaced total. Both scans stop at n. -/
theorem biv_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (hp : CountPrime Q e o p) (rel : BSpDiff Q e o p F G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (dp : am_mul Q e o d p r)
    (left : BKAt Q e o F n d x) (mid : BKAt Q e o F n r y)
    (right : BKAt Q e o G n d z) : IntrinsicSum Q z y x := by
  have aux := bk_stride w data (count_mul w hd hp.1 dp) (aq_live w dp nd hp.2.1)
  have dst := bk_stride w out hd nd
  refine bsp_diff_scan (F:=BOScan Q e o (BKStride Q e o F d) o) w
    (bo_sum_data w aux) (bo_sum_data w dst)
    (fun _ _ _ _ _ _ => bsp_diff_scan (F:=BKStride Q e o F d) w aux dst ?_) left mid right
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
    both running sums, including the empty endpoint. -/
theorem biv_agree (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G) (eq : BOAgree Q e o F G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (left : BKAt Q e o F n d x) (right : BKAt Q e o G n d y) : SameRow Q x y := by
  have dst := bk_stride w out hd nd
  exact bo_forward w (bo_sum_data w dst)
    ((bo_sum_iff w (bk_stride w data hd nd) dst).mpr (be_scan_outer w out hd nd eq)) left right

#print axioms biv_stride
#print axioms biv_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
