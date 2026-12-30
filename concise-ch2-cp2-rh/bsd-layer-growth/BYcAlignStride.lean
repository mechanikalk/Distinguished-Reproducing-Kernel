import BYbReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f j l n p x y : X}

/-- The quotient at a hit d = p a has to be multiplied by p to
    recover the quotient at a. The zero extension only supplies
    the data required by the ordinary stride identity. -/
theorem byc_align_stride (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hl : rc_count Q e o l) (hj : rc_count Q e o j) (pj : am_mul Q e o p j n)
    (low : BOScan Q e o (BSpSlice Q e o F l) o j x)
    (high : BOScan Q e o (BSpSlice Q e o (BKStride Q e o F p) l) o n y) :
    am_mul Q e o p y x := by
  let U := fun d u => BSpSlice Q e o F l d u ∨ (¬ CountDvd Q e o d l ∧ SameRow Q u o)
  have src : BOData Q e o U := by
    refine ⟨?_,?_,?_⟩
    · intro d hd nd
      rcases cd_decide w hd hl with ⟨q,hq,dq⟩|miss
      · obtain ⟨a,da⟩ := data.1 d hd nd
        obtain ⟨u,qa,_⟩ := am_total w (cd_axis w hq) a
        exact ⟨u,.inl ⟨q,a,hq,dq,da,qa⟩⟩
      exact ⟨o,.inr ⟨miss,am_refl⟩⟩
    · rintro d u hd nd (⟨q,a,hq,_,da,qa⟩|⟨_,uo⟩)
      · exact whole_mul w (.inl hq) (data.2.1 d a hd nd da) qa
      exact .inl (rc_null uo)
    rintro d b u v hd nd db (⟨q,a,hq,dq,da,qa⟩|⟨no,uo⟩)
      (⟨r,c,hr,br,bc,rc⟩|⟨miss,vo⟩)
    · have dr := am_move w br (am_rev db) am_refl am_refl
      exact am_congr w qa rc ((am_cancel w nd dq dr).mpr am_refl)
        (data.2.2 d b a c hd nd db da bc)
    · exact (miss ⟨q,hq,am_move w dq db am_refl am_refl⟩).elim
    · exact (no ⟨r,hr,am_move w br (am_rev db) am_refl am_refl⟩).elim
    exact am_trans uo (am_rev vo)
  have spaced := bk_stride w src hp np
  obtain ⟨b,py,scaled⟩ := bmd_slice_scan w hp high
  obtain ⟨c,read⟩ := bo_exists w spaced (rc_null am_refl) (count_mul w hp hj pj)
  have bc : SameRow Q b c := by
    refine bo_prefix w am_refl ?_ scaled read am_refl
    rintro d r u v hd nd _ dr ⟨s,⟨q,a,hq,dq,da,qa⟩,ps⟩ rv
    refine spaced.2.2 d r u v hd nd dr ?_ rv
    rcases da with ⟨t,ht,pt,ta⟩|⟨miss,ao⟩
    · obtain ⟨k,hk,pq⟩ := cd_mul w hp hq
      have tk := bhc_assoc w (aq_comm w pt (cd_axis w ht)) pq dq
      exact .inl ⟨t,ht,pt,.inl ⟨k,a,hk,tk,ta,am_compose w pq qa ps⟩⟩
    exact .inr ⟨miss,(am_zero w ps).mpr (.inr ((am_zero w qa).mpr (.inr ao)))⟩
  have cx := bo_prefix w am_refl
    (fun a d u v ha na _ ad au dv => src.2.2 a d u v ha na ad au (.inl dv))
    (bds_stride w src hp np hj pj read) low am_refl
  exact am_move w py am_refl am_refl (am_trans bc cx)

#print axioms byc_align_stride
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
